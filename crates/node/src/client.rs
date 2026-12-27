//! Signs transactions and talks to validators over their HTTP API.
use crate::{
    config::{self, Network},
    run::{Account, ChainStatus, EvmResult, Market, Status},
};
use anyhow::{Context as _, Result, bail, ensure};
use chimera_lane::keys::PrivateKey;
use chimera_merge::{
    evm::{Address, Data, MARKET, address},
    market::PRICE_SCALE,
    state::KEEP_SPENT,
    tx::{Asset, Fee, MAX_EXPIRY, Op, Request, Transfer, User as _, UserId},
};
use commonware_codec::Encode;
use commonware_formatting::{from_hex, hex};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    str::FromStr,
    time::{Duration, Instant, SystemTime},
};

/// How long to wait for a program that runs on one chain. If it fails, nobody reports that.
const LOCAL_LIMIT: Duration = Duration::from_secs(20);
/// Largest `expires_in`. Chains allow an hour more, in case their clocks are behind.
const MAX_EXPIRES_IN: u64 = MAX_EXPIRY / 1000 - 3600;
// Else a validator might forget that the program ran before we ask.
const _: () = assert!(LOCAL_LIMIT.as_millis() < KEEP_SPENT as u128);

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

/// Who pays for a program, whether it succeeds or not, and how long it may wait.
#[derive(clap::Args, Clone, Debug)]
pub struct FeeArgs {
    /// User who pays both chains, each in its own asset.
    #[arg(long)]
    pub payer: String,
    /// Amount of asset A for each balance, reserve or loan that the program uses on chain A. Higher
    /// bids go first. Defaults to the least that the chain accepts, and a quarter more while that rises
    /// because many merges wait.
    #[arg(long)]
    pub bid_a: Option<u64>,
    /// The same for chain B.
    #[arg(long)]
    pub bid_b: Option<u64>,
    /// Seconds after which no chain starts the program any more, at most 23 hours.
    #[arg(long, default_value_t = 600, value_parser = clap::value_parser!(u64).range(1..=MAX_EXPIRES_IN))]
    pub expires_in: u64,
}

impl FeeArgs {
    /// Pays the least that is possible.
    pub fn least(payer: &str) -> Self {
        Self { payer: payer.into(), bid_a: None, bid_b: None, expires_in: 600 }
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

    fn public(&self, user: &str) -> Result<UserId> {
        if user.starts_with("0x") {
            return config::user(user);
        }
        Ok(self.key(user)?.id())
    }

    /// Sends to every validator of `chain`, since any of them may be down.
    fn post(&self, chain: Asset, path: &str, body: &impl Encode) -> Result<()> {
        let body = hex(&body.encode());
        let mut last = None;
        let mut accepted = false;
        for member in self.members(chain) {
            match self.agent.post(format!("http://{}{path}", member.api)).send(&body) {
                Ok(_) => accepted = true,
                Err(error) => last = Some(error),
            }
        }
        ensure!(accepted, "no validator of chain {} accepted: {last:?}", name(chain));
        Ok(())
    }

    /// Pays from one user to another. Without a `fee`, pays the chain the least that is possible.
    pub fn transfer(
        &self,
        asset: Asset,
        amount: u64,
        fee: Option<u64>,
        from: &str,
        to: &str,
    ) -> Result<()> {
        let least = self.network.markets.get(name(asset)).map_or(0, |m| m.min_fee);
        let fee = fee.unwrap_or(least);
        let nonce = self.account(asset, from)?.nonce;
        let (key, to) = (self.key(from)?, self.public(to)?);
        let known = self.known([asset]).contains(&hex(&key.id().encode()));
        let transfer = Transfer::sign_known(key, asset, &to, amount, fee, nonce, known);
        self.post(asset, "/transfer", &transfer)
    }

    /// Users whose public keys every reachable validator of all these chains has seen, by id. Leaving
    /// out a key that one chain does not know would waste the fee on the other.
    fn known(&self, chains: impl IntoIterator<Item = Asset>) -> BTreeSet<String> {
        let views = chains.into_iter().map(|chain| {
            let views = self.views(chain);
            let known = |id: &String| {
                !views.is_empty()
                    && views.iter().all(|v| v.accounts.get(id).is_some_and(|a| a.key_known))
            };
            let ids = self.users.values().map(|key| hex(&key.id().encode()));
            ids.filter(known).collect::<BTreeSet<_>>()
        });
        views.reduce(|a, b| &a & &b).unwrap_or_default()
    }

    fn op(&self, text: &str) -> Result<Op> {
        let words: Vec<&str> = text.split_whitespace().collect();
        let asset = |word: &str| word.parse::<AssetArg>().map(|a| a.0).map_err(anyhow::Error::msg);
        // "B" is asset B on its own chain, and "B@A" is asset B on chain A.
        let place = |word: &str| match word.split_once('@') {
            Some((what, chain)) => Ok::<_, anyhow::Error>((asset(what)?, asset(chain)?)),
            None => Ok((asset(word)?, asset(word)?)),
        };
        Ok(match words[..] {
            ["move", what, amount, from, to] => {
                let ((asset, chain), from, to) =
                    (place(what)?, self.public(from)?, self.public(to)?);
                Op::Move { chain, asset, from, to, amount: amount.parse()? }
            }
            ["require", what, at_least, user] => {
                let ((asset, chain), account) = (place(what)?, self.public(user)?);
                Op::Require { chain, asset, account, at_least: at_least.parse()? }
            }
            ["cross", what, amount, "to", to, user] => {
                let (from, payee) = (self.public(user)?, self.public(user)?);
                Op::Cross {
                    asset: asset(what)?,
                    to: asset(to)?,
                    from,
                    payee,
                    amount: amount.parse()?,
                }
            }
            ["swap", what, amount, "for", at_least, user] => {
                let ((pays, chain), account) = (place(what)?, self.public(user)?);
                let (amount, at_least) = (amount.parse()?, at_least.parse()?);
                Op::Swap { chain, account, pays, amount, at_least }
            }
            ["flash", chain, amount, user] => {
                let account = self.public(user)?;
                Op::Flash { chain: asset(chain)?, account, amount: amount.parse()? }
            }
            ["borrow", chain, amount, "for", collateral, user] => {
                let (amount, collateral) = (amount.parse()?, collateral.parse()?);
                Op::Borrow { chain: asset(chain)?, account: self.public(user)?, amount, collateral }
            }
            ["repay", chain, amount, "for", collateral, user] => {
                let (amount, collateral) = (amount.parse()?, collateral.parse()?);
                Op::Repay { chain: asset(chain)?, account: self.public(user)?, amount, collateral }
            }
            ["liquidate", chain, repay, "for", seize, borrower, user] => {
                let (borrower, account) = (self.public(borrower)?, self.public(user)?);
                let (repay, seize) = (repay.parse()?, seize.parse()?);
                Op::Liquidate { chain: asset(chain)?, borrower, account, repay, seize }
            }
            ["price", chain, price, user] => {
                let price: f64 = price.parse()?;
                ensure!((0.0..=1e9).contains(&price), "the price is out of range");
                let price = (price * PRICE_SCALE as f64).round() as u64;
                Op::SetPrice { chain: asset(chain)?, oracle: self.public(user)?, price }
            }
            ["withdraw", chain, amount, user] => {
                let treasurer = self.public(user)?;
                Op::Withdraw { chain: asset(chain)?, treasurer, amount: amount.parse()? }
            }
            ["evm", chain, to, value, gas, data, user] => Op::Evm {
                chain: asset(chain)?,
                from: self.public(user)?,
                to: if to == "new" { None } else { Some(self.address(to)?) },
                value: value.parse()?,
                gas: gas.parse()?,
                data: Data(from_hex(data).context("the input is not hex")?.into()),
            },
            _ => bail!("cannot parse step {text:?}"),
        })
    }

    /// The address in an EVM of a user, of the "market" contract, or in hex.
    pub fn address(&self, text: &str) -> Result<Address> {
        if text == "market" {
            return Ok(MARKET);
        }
        if let Ok(user) = self.public(text) {
            return Ok(address(&user));
        }
        let bytes = from_hex(text).with_context(|| format!("no user or address {text:?}"))?;
        bytes.try_into().ok().context("an address has 20 bytes")
    }

    /// What a transaction would do now, as one validator says. Takes a step like [`Self::merge`].
    pub fn view(&self, step: &str) -> Result<EvmResult> {
        let op = self.op(step)?;
        let Op::Evm { chain, .. } = &op else { bail!("not a transaction for an EVM: {step:?}") };
        let (path, body) = (format!("/evm/{}/view", name(*chain)), hex(&op.encode()));
        let mut last = None;
        for member in self.members(*chain) {
            match self.agent.post(format!("http://{}{path}", member.api)).send(&body) {
                Ok(mut reply) => return Ok(reply.body_mut().read_json()?),
                Err(error) => last = Some(error),
            }
        }
        bail!("no validator of chain {} answered: {last:?}", name(*chain))
    }

    /// What the transaction in a program did, if a validator knows.
    pub fn receipt(&self, chain: Asset, program: &Request) -> Option<EvmResult> {
        let path = format!("/evm/{}/receipt/{}", name(chain), hex(&program.id()));
        self.members(chain).find_map(|member| {
            let mut reply = self.agent.get(format!("http://{}{path}", member.api)).call().ok()?;
            reply.body_mut().read_json::<Option<EvmResult>>().ok()?
        })
    }

    fn members(&self, chain: Asset) -> impl Iterator<Item = &config::Member> {
        self.network.validators.iter().filter(move |v| v.chains.contains(name(chain)))
    }

    /// Requests a merged block from both chains, or asks one chain to run a program that does not
    /// need the other. The payer needs a balance on each chain that takes part.
    pub fn merge<T: AsRef<str>>(&self, ops: &[T], fee: &FeeArgs) -> Result<Request> {
        let steps = ops.iter().map(|text| self.op(text.as_ref())).collect::<Result<_>>()?;
        // Signs only for those who have to agree.
        let least = |chain| self.network.markets.get(name(chain)).map_or(0, |m| m.min_bid);
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?.as_millis();
        let expires = (now as u64).saturating_add(fee.expires_in.saturating_mul(1000));
        let payer = self.public(&fee.payer)?;
        let keys: Vec<_> = self.users.values().collect();
        let unsigned = Request { ops: steps, nonce: 0, fee: None, expires, signatures: Vec::new() };
        let chains: BTreeSet<_> = unsigned.footprint().into_iter().map(|(c, _)| c).collect();
        let bid = |chain| {
            // Only merges pay more when many wait.
            let views = if chains.len() > 1 { self.views(chain) } else { Vec::new() };
            let now = views.iter().map(|view| view.current_bid).max().unwrap_or(0);
            let least = least(chain);
            if now > least { now.saturating_add(now.div_ceil(4)) } else { least }
        };
        let fee = Fee {
            payer,
            bid_a: fee.bid_a.unwrap_or_else(|| bid(Asset::A)),
            bid_b: fee.bid_b.unwrap_or_else(|| bid(Asset::B)),
        };
        let known = self.known(chains.iter().copied());
        let known = |user: &UserId| known.contains(&hex(&user.encode()));
        let (ops, nonce) = (unsigned.ops, rand::random());
        let request = Request::sign_known(ops, nonce, Some(fee), expires, &keys, known);
        if let Some(chain) = request.local() {
            self.post(chain, "/merge", &request)?;
            return Ok(request);
        }
        ensure!(
            request.merges(),
            "only a single chain's program can set a price, withdraw fees or use an EVM"
        );
        // Either chain may be down. The merge then waits for it.
        let results = [Asset::A, Asset::B].map(|chain| self.post(chain, "/merge", &request));
        if results.iter().all(Result::is_err) {
            results.into_iter().collect::<Result<Vec<_>>>()?;
        }
        Ok(request)
    }

    /// Whether a validator says that one of its chains joined or ran a request.
    fn done(&self, index: usize, id: &str) -> Result<bool> {
        let url = format!("http://{}/done/{id}", self.network.validators[index].api);
        Ok(self.agent.get(url).call()?.body_mut().read_json()?)
    }

    /// Waits until every reachable validator applied a request, and describes the result.
    pub fn outcome(&self, request: &Request, limit: Duration) -> Result<String> {
        let id = hex(&request.id());
        if let Some(chain) = request.local() {
            // Validators drop programs that fail, and do not record them.
            let members: Vec<usize> = (0..self.network.validators.len())
                .filter(|i| self.network.validators[*i].chains.contains(name(chain)))
                .collect();
            let ran = wait(limit.min(LOCAL_LIMIT), || {
                let answers: Vec<_> =
                    members.iter().filter_map(|i| self.done(*i, &id).ok()).collect();
                !answers.is_empty() && answers.iter().all(|done| *done)
            });
            if ran.is_ok() && request.evm().is_some() {
                let receipt = self.receipt(chain, request).context("the receipt is missing")?;
                let created = receipt.created.map(|a| format!(" It created {a}."));
                return Ok(format!(
                    "The transaction {} on chain {} and used {} gas.{}",
                    if receipt.ran { "took effect" } else { "failed" },
                    name(chain),
                    receipt.gas,
                    created.unwrap_or_default()
                ));
            }
            return Ok(match ran {
                Ok(()) => format!("The program took effect on chain {}.", name(chain)),
                Err(_) => {
                    "The program did not run. A step failed, it expired, or it bids or pays too little.".into()
                }
            });
        }
        // A chain without an open join that is past the time never joins it again, so no merged block
        // can run it, even if the partner is down.
        let missed = |view: &ChainStatus| {
            request.expired(view.time) && !view.joining && !view.merges.contains_key(&id)
        };
        let (mut results, mut expired) = (Vec::new(), false);
        wait(limit, || {
            let views = [self.views(Asset::A), self.views(Asset::B)];
            expired = views.iter().any(|v| !v.is_empty() && v.iter().all(missed));
            let views = views.concat();
            results = views.iter().map(|v| v.merges.get(&id).copied()).collect();
            expired || !results.is_empty() && results.iter().all(Option::is_some)
        })
        .with_context(|| {
            if results.iter().all(Option::is_none) {
                return format!("merge {id} is still waiting. It can run until it expires");
            }
            format!("merge {id} is not settled everywhere: {results:?}")
        })?;
        if expired {
            return Ok("The merge expired before both chains joined it.".into());
        }
        let executed = results.iter().filter(|r| **r == Some(true)).count();
        match executed {
            0 => Ok("The merge had no effect: a step failed, or one chain refused it.".into()),
            n if n == results.len() => Ok("The merge took effect on both chains.".into()),
            _ => bail!("validators disagree about merge {id}: {results:?}"),
        }
    }

    /// Prints one validator's view, or everyone's.
    pub fn print_status(&self, only: Option<usize>) -> Result<()> {
        let names: BTreeMap<String, &String> =
            self.users.iter().map(|(user, key)| (hex(&key.id().encode()), user)).collect();
        let all = 0..self.network.validators.len();
        for index in all.filter(|index| only.is_none_or(|one| one == *index)) {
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
                        let mut text = format!("{user} {}", account.balance);
                        let partner = if chain == "A" { "B" } else { "A" };
                        for (amount, what) in [
                            (account.bridged, partner),
                            (account.collateral, "pledged"),
                            (account.debt, "owed"),
                        ] {
                            if amount > 0 {
                                text += &format!(" + {amount} {what}");
                            }
                        }
                        text + locked
                    })
                    .collect();
                let (height, merged, bid) = (view.height, view.merged_height, view.current_bid);
                println!(
                    "  chain {chain}: height {height}, merged blocks {merged}, minimum bid {bid}"
                );
                println!("    {}", accounts.join(", "));
                let Market { reserves: [a, b], cash, price, abroad, fees } = view.market;
                let price = price as f64 / PRICE_SCALE as f64;
                println!(
                    "    pool {a} A and {b} B, lends {cash} at price {price}, {abroad} abroad, {fees} in fees"
                );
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
