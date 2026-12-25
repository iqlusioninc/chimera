//! Signs transactions and talks to validators over their HTTP API.
use crate::{
    config::{self, Network},
    run::{Account, ChainStatus, Status},
};
use anyhow::{Context as _, Result, bail, ensure};
use chimera_merge::tx::{Asset, Op, Request, Transfer};
use commonware_codec::Encode;
use commonware_cryptography::{
    Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_formatting::hex;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    str::FromStr,
    time::{Duration, Instant},
};

/// An asset on the command line.
#[derive(Clone, Copy, Debug)]
pub struct AssetArg(pub Asset);

impl FromStr for AssetArg {
    type Err = &'static str;
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "A" | "a" => Ok(Self(Asset::A)),
            "B" | "b" => Ok(Self(Asset::B)),
            _ => Err("expected A or B"),
        }
    }
}

fn name(asset: Asset) -> &'static str {
    match asset {
        Asset::A => "A",
        Asset::B => "B",
    }
}

/// Access to a network through its directory.
pub struct Client {
    dir: PathBuf,
    network: Network,
    agent: ureq::Agent,
    /// Example users by name.
    pub users: BTreeMap<String, PrivateKey>,
}

impl Client {
    /// Reads the network and all user keys.
    pub fn open(dir: &Path) -> Result<Self> {
        let config = ureq::Agent::config_builder()
            .timeout_global(Some(Duration::from_secs(2)))
            .proxy(None) // Validators are reached directly.
            .build();
        let mut users = BTreeMap::new();
        for entry in std::fs::read_dir(dir.join("users"))? {
            let path = entry?.path();
            if let Some(user) = path.file_stem().and_then(|s| s.to_str()) {
                users.insert(user.to_string(), config::load_key(&path)?);
            }
        }
        let network = Network::load(dir)?;
        Ok(Self { dir: dir.to_path_buf(), network, agent: config.into(), users })
    }

    /// Asks one validator for its status.
    pub fn status(&self, index: usize) -> Result<Status> {
        let url = format!("http://{}/status", self.network.validators[index].api);
        Ok(self.agent.get(url).call()?.body_mut().read_json()?)
    }

    /// Every reachable validator's status.
    pub fn statuses(&self) -> Vec<(usize, Status)> {
        (0..self.network.validators.len())
            .filter_map(|i| self.status(i).ok().map(|status| (i, status)))
            .collect()
    }

    /// What reachable validators of a chain report.
    pub fn views(&self, asset: Asset) -> Vec<ChainStatus> {
        let statuses = self.statuses().into_iter();
        statuses.filter_map(|(_, mut status)| status.chains.remove(name(asset))).collect()
    }

    /// A user's account in the most advanced view of a chain.
    pub fn account(&self, asset: Asset, user: &str) -> Result<Account> {
        let key = hex(&self.public(user)?.encode());
        let views = self.views(asset);
        let best = views.iter().max_by_key(|v| v.height).context("no validator answered")?;
        Ok(best.accounts.get(&key).cloned().unwrap_or_default())
    }

    fn key(&self, user: &str) -> Result<&PrivateKey> {
        let missing = || format!("no key at {}", config::user_key(&self.dir, user).display());
        self.users.get(user).with_context(missing)
    }

    fn public(&self, user: &str) -> Result<PublicKey> {
        Ok(self.key(user)?.public_key())
    }

    /// Sends to every validator of `chain`, since any of them may be down.
    fn post(&self, chain: Asset, path: &str, body: &impl Encode) -> Result<()> {
        let body = hex(&body.encode());
        let mut last = None;
        let mut accepted = false;
        for member in self.network.validators.iter().filter(|v| v.chains.contains(name(chain))) {
            match self.agent.post(format!("http://{}{path}", member.api)).send(&body) {
                Ok(_) => accepted = true,
                Err(error) => last = Some(error),
            }
        }
        ensure!(accepted, "no validator of chain {} accepted: {last:?}", name(chain));
        Ok(())
    }

    /// Pays from one user to another.
    pub fn transfer(&self, asset: Asset, amount: u64, from: &str, to: &str) -> Result<()> {
        let nonce = self.account(asset, from)?.nonce;
        let transfer = Transfer::sign(self.key(from)?, asset, &self.public(to)?, amount, nonce);
        self.post(asset, "/transfer", &transfer)
    }

    fn op(&self, text: &str) -> Result<(Op, Vec<String>)> {
        let words: Vec<&str> = text.split_whitespace().collect();
        let asset = |word: &str| word.parse::<AssetArg>().map(|a| a.0).map_err(anyhow::Error::msg);
        match words[..] {
            ["move", a, amount, from, to] => {
                let (payer, payee) = (self.public(from)?, self.public(to)?);
                let amount = amount.parse()?;
                let op = Op::Move { asset: asset(a)?, from: payer, to: payee, amount };
                Ok((op, vec![from.into(), to.into()]))
            }
            ["require", a, at_least, user] => {
                let at_least = at_least.parse()?;
                let op = Op::Require { asset: asset(a)?, account: self.public(user)?, at_least };
                Ok((op, vec![user.into()]))
            }
            _ => bail!("cannot parse step {text:?}"),
        }
    }

    /// Requests a merged block from both chains. Returns the request's id.
    pub fn merge<T: AsRef<str>>(&self, ops: &[T]) -> Result<String> {
        let mut steps = Vec::new();
        let mut signers = Vec::new();
        for text in ops {
            let (op, users) = self.op(text.as_ref())?;
            steps.push(op);
            for user in users {
                signers.push(self.key(&user)?);
            }
        }
        let request = Request::sign(steps, rand::random(), &signers);
        ensure!(request.verify(), "the program must touch both chains");
        // Either chain may be down. The other one then aborts the merge.
        let results = [Asset::A, Asset::B].map(|chain| self.post(chain, "/merge", &request));
        if results.iter().all(Result::is_err) {
            results.into_iter().collect::<Result<Vec<_>>>()?;
        }
        Ok(hex(&request.id()))
    }

    /// Waits until every reachable validator applied a merge, and describes the result.
    pub fn outcome(&self, request: &str, limit: Duration) -> Result<String> {
        let mut results = Vec::new();
        wait(limit, || {
            let views = [self.views(Asset::A), self.views(Asset::B)].concat();
            results = views.iter().map(|v| v.merges.get(request).copied()).collect();
            !results.is_empty() && results.iter().all(Option::is_some)
        })
        .with_context(|| format!("merge {request} is not settled everywhere: {results:?}"))?;
        let executed = results.iter().filter(|r| **r == Some(true)).count();
        match executed {
            0 => Ok("The merge had no effect: a step failed or it was aborted.".into()),
            n if n == results.len() => Ok("The merge took effect on both chains.".into()),
            _ => bail!("validators disagree about merge {request}: {results:?}"),
        }
    }

    /// Prints every validator's view.
    pub fn print_status(&self) -> Result<()> {
        let names: BTreeMap<String, &String> =
            self.users.iter().map(|(user, key)| (hex(&key.public_key().encode()), user)).collect();
        for index in 0..self.network.validators.len() {
            let Ok(status) = self.status(index) else {
                println!("validator {index}: not reachable");
                continue;
            };
            let merging = if status.merging { ", merging" } else { "" };
            println!("validator {index}: running{merging}");
            for (chain, view) in &status.chains {
                let accounts: Vec<String> = view
                    .accounts
                    .iter()
                    .map(|(key, account)| {
                        let user = names.get(key).map_or(&key[..8], |user| user.as_str());
                        let locked = if account.locked { " (locked)" } else { "" };
                        format!("{user} {}{locked}", account.balance)
                    })
                    .collect();
                let (height, merged) = (view.height, view.merged_height);
                println!("  chain {chain}: height {height}, merged blocks {merged}");
                println!("    {}", accounts.join(", "));
            }
        }
        Ok(())
    }
}

/// Polls until `done`, or fails after `limit`.
pub fn wait(limit: Duration, mut done: impl FnMut() -> bool) -> Result<()> {
    let end = Instant::now() + limit;
    while !done() {
        ensure!(Instant::now() < end, "timed out after {limit:?}");
        std::thread::sleep(Duration::from_millis(100));
    }
    Ok(())
}
