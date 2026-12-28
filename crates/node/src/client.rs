//! Signs transactions and talks to validators over their HTTP API.
use crate::{
    config::{self, Network},
    run::{Account, ChainStatus, EvmResult, Market, Status},
};
use anyhow::{Context as _, Result, bail, ensure};
use chimera_lane::keys::PrivateKey;
use chimera_merge::{
    calls::{Contract, List},
    evm::{Address, Data, MARKET, address},
    market::{ALL, PRICE_SCALE, Slot},
    state::KEEP_SPENT,
    tx::{Asset, Fee, MAX_EXPIRY, Op, Request, TRANSIT, Transfer, User as _, UserId},
};
use commonware_codec::Encode;
use commonware_formatting::{from_hex, hex};
use revm::primitives::keccak256;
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
    /// What "call" steps use besides the caller's own ether. Repeat it for each contract, and for each number that the
    /// chains know by name:
    ///
    /// "B 0x... ether 0 0x2a" is a contract with its ether and two words of its storage. Contracts that lend only
    /// their code need neither. "B market allowance alice 0x..." is the built-in market, with an allowance of its
    /// token. The others are "B native alice", "B bridged alice", "B reserve A", "B cash", "B price", "B abroad",
    /// "B collateral alice" and "B debt alice". If something is missing, the result says what.
    #[arg(long)]
    pub uses: Vec<String>,
}

impl FeeArgs {
    /// Pays the least that is possible.
    pub fn least(payer: &str) -> Self {
        Self { payer: payer.into(), bid_a: None, bid_b: None, expires_in: 600, uses: vec![] }
    }
}

/// The chains that a program touches.
fn chains(request: &Request) -> BTreeSet<Asset> {
    request.footprint().into_iter().map(|(chain, _)| chain).collect()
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
        if user == "transit" {
            return Ok(TRANSIT);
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
        // All that a program put into the transit account.
        let some = |word: &str| if word == "ALL" { Ok(ALL) } else { word.parse::<u64>() };
        // "B" is asset B on its own chain, and "B@A" is asset B on chain A.
        let place = |word: &str| match word.split_once('@') {
            Some((what, chain)) => Ok::<_, anyhow::Error>((asset(what)?, asset(chain)?)),
            None => Ok((asset(word)?, asset(word)?)),
        };
        Ok(match words[..] {
            ["move", what, amount, from, to] => {
                let ((asset, chain), from, to) =
                    (place(what)?, self.public(from)?, self.public(to)?);
                Op::Move { chain, asset, from, to, amount: some(amount)? }
            }
            ["require", what, at_least, user] => {
                let ((asset, chain), account) = (place(what)?, self.public(user)?);
                Op::Require { chain, asset, account, at_least: at_least.parse()? }
            }
            ["cross", what, amount, "to", to, from]
            | ["cross", what, amount, "to", to, from, _] => {
                let from = self.public(from)?;
                let payee = words.get(6).map_or(Ok(from), |payee| self.public(payee))?;
                Op::Cross {
                    asset: asset(what)?,
                    to: asset(to)?,
                    from,
                    payee,
                    amount: some(amount)?,
                }
            }
            ["swap", what, amount, "for", at_least, user] => {
                let ((pays, chain), account) = (place(what)?, self.public(user)?);
                let (amount, at_least) = (some(amount)?, at_least.parse()?);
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
            ["call", chain, to, value, gas, data, user] => Op::Call {
                chain: asset(chain)?,
                from: self.public(user)?,
                to: self.address(to)?,
                value: value.parse()?,
                gas: gas.parse()?,
                data: Data(from_hex(data).context("the input is not hex")?.into()),
            },
            _ => bail!("cannot parse step {text:?}"),
        })
    }

    /// Adds what this says to the list of a program, see [`FeeArgs::uses`].
    fn add_use(&self, list: &mut List, text: &str) -> Result<()> {
        let words: Vec<&str> = text.split_whitespace().collect();
        let asset = |word: &str| word.parse::<AssetArg>().map(|a| a.0).map_err(anyhow::Error::msg);
        let [chain, rest @ ..] = &words[..] else { bail!("nothing to use") };
        let chain = asset(chain)?;
        let slot = match rest {
            ["native", user] => Slot::Native(self.public(user)?),
            ["bridged", user] => Slot::Bridged(self.public(user)?),
            ["collateral", user] => Slot::Collateral(self.public(user)?),
            ["debt", user] => Slot::Debt(self.public(user)?),
            ["reserve", of] => Slot::Reserve(asset(of)?),
            ["cash"] => Slot::Cash,
            ["price"] => Slot::Price,
            ["abroad"] => Slot::Abroad,
            [contract, rest @ ..] => {
                let address = self.address(contract)?;
                let code = self.code(chain, &address)?;
                ensure!(
                    !code.is_empty(),
                    "there is no contract {contract} on chain {}",
                    name(chain)
                );
                let (hash, size) = (keccak256(&code).0, code.len() as u32);
                let (words, allowances) = (vec![], vec![]);
                let mut contract =
                    Contract { chain, address, hash, size, ether: false, words, allowances };
                let mut rest = rest.iter();
                while let Some(word) = rest.next() {
                    match *word {
                        "ether" => contract.ether = true,
                        "allowance" => {
                            let mut next =
                                || self.address(rest.next().context("whose allowance?")?);
                            contract.allowances.push((next()?, next()?));
                        }
                        word => contract.words.push(place(word)?),
                    }
                }
                contract.words.sort();
                contract.words.dedup();
                contract.allowances.sort();
                contract.allowances.dedup();
                list.contracts.push(contract);
                return Ok(());
            }
            [] => bail!("cannot parse {text:?}"),
        };
        list.slots.push((chain, slot));
        Ok(())
    }

    /// A contract's code.
    fn code(&self, chain: Asset, address: &Address) -> Result<Vec<u8>> {
        let path = format!("/evm/{}/code/{}", name(chain), hex(address));
        let code = self.members(chain).find_map(|member| {
            let mut reply = self.agent.get(format!("http://{}{path}", member.api)).call().ok()?;
            reply.body_mut().read_to_string().ok()
        });
        let code = code.with_context(|| format!("chain {} has no EVM, or is down", name(chain)))?;
        from_hex(&code).context("a validator sent no code")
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

    /// Writes a program that nobody signed yet. Those whose keys are not here have to agree on chain.
    pub fn program<T: AsRef<str>>(&self, ops: &[T], fee: &FeeArgs) -> Result<Request> {
        let steps = ops.iter().map(|text| self.op(text.as_ref())).collect::<Result<_>>()?;
        let least = |chain| self.network.markets.get(name(chain)).map_or(0, |m| m.min_bid);
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?.as_millis();
        let expires = (now as u64).saturating_add(fee.expires_in.saturating_mul(1000));
        let payer = self.public(&fee.payer)?;
        let (nonce, asked, signatures) = (rand::random(), Vec::new(), Vec::new());
        let mut list = List::default();
        fee.uses.iter().try_for_each(|text| self.add_use(&mut list, text))?;
        list.contracts.sort_by_key(|contract| (contract.chain, contract.address));
        list.slots.sort();
        list.slots.dedup();
        let mut request =
            Request { ops: steps, nonce, fee: None, expires, asked, list, signatures };
        let chains = chains(&request);
        let bid = |chain| {
            // Only merges pay more when many wait.
            let views = if chains.len() > 1 { self.views(chain) } else { Vec::new() };
            let now = views.iter().map(|view| view.current_bid).max().unwrap_or(0);
            let least = least(chain);
            if now > least { now.saturating_add(now.div_ceil(4)) } else { least }
        };
        request.fee = Some(Fee {
            payer,
            bid_a: fee.bid_a.unwrap_or_else(|| bid(Asset::A)),
            bid_b: fee.bid_b.unwrap_or_else(|| bid(Asset::B)),
        });
        let mut asked = request.owners();
        asked.retain(|user| !self.users.values().any(|key| key.id() == *user));
        request.asked = asked;
        Ok(request)
    }

    /// Requests a merged block from both chains, or asks one chain to run a program that does not
    /// need the other. The payer needs a balance on each chain that takes part.
    pub fn merge<T: AsRef<str>>(&self, ops: &[T], fee: &FeeArgs) -> Result<Request> {
        let request = self.program(ops, fee)?;
        ensure!(
            request.asked.is_empty(),
            "there is no key for everyone who has to agree, see `chimera-node program --help`"
        );
        self.submit(request)
    }

    /// Signs a program for everyone who does not agree on chain, and sends it.
    pub fn submit(&self, request: Request) -> Result<Request> {
        let known = self.known(chains(&request));
        let known = |user: &UserId| known.contains(&hex(&user.encode()));
        let keys: Vec<_> = self.users.values().collect();
        let request = request.sign_rest(&keys, known).context("a key is missing")?;
        if let Some(chain) = request.local() {
            self.post(chain, "/merge", &request)?;
            return Ok(request);
        }
        ensure!(
            request.merges(),
            "a merge cannot set a price, withdraw fees or use \"evm\", and the calls or their list may be too large"
        );
        // Either chain may be down. The merge then waits for it. But only the chain where someone agrees knows
        // if they did, and it does not keep the program until then.
        let results = [Asset::A, Asset::B].map(|chain| self.post(chain, "/merge", &request));
        let refused = |result: &Result<()>| result.is_err();
        if results.iter().all(refused) || !request.asked.is_empty() && results.iter().any(refused) {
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
        let (mut results, mut expired, mut failure) = (Vec::new(), false, None);
        wait(limit, || {
            let views = [self.views(Asset::A), self.views(Asset::B)];
            expired = views.iter().any(|v| !v.is_empty() && v.iter().all(missed));
            let views = views.concat();
            results = views.iter().map(|v| v.merges.get(&id).copied()).collect();
            failure = views.iter().find_map(|v| v.failures.get(&id).cloned());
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
            0 => Ok(match failure {
                Some(failure) => format!("The merge had no effect: {failure}."),
                None => "The merge had no effect: one chain refused it.".into(),
            }),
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

/// A word of storage: a number, or up to 32 bytes in hex.
fn place(text: &str) -> Result<[u8; 32]> {
    let digits = match text.strip_prefix("0x") {
        Some(digits) => format!("{digits:0>64}"),
        None => {
            format!("{:064x}", text.parse::<u64>().with_context(|| format!("no word {text:?}"))?)
        }
    };
    let bytes = from_hex(&digits).with_context(|| format!("no word {text:?}"))?;
    bytes.try_into().ok().context("a word has 32 bytes")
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
