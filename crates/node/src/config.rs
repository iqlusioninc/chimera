//! Network files: one public description, and a private key per validator and user.
use crate::client::AssetArg;
use anyhow::{Context as _, Result, bail, ensure};
use chimera_lane::keys::{PrivateKey, PublicKey};
use chimera_lane::{Chain, Graph};
use chimera_merge::{
    evm::Rules,
    market::{Contracts, genesis},
    tx::{Asset, User as _, UserId},
    validator::Setup,
};
use clap::Args;
use commonware_codec::{DecodeExt, Encode as _};
use commonware_cryptography::Signer as _;
use commonware_formatting::{from_hex, hex};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs,
    io::Write as _,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    os::unix::fs::OpenOptionsExt as _,
    path::{Path, PathBuf},
    time::Duration,
};

/// Size and location of a new network.
#[derive(Args, Clone, Debug)]
pub struct Shape {
    /// Validators that belong only to chain A.
    #[arg(long, default_value_t = 1)]
    pub only_a: usize,
    /// Validators that belong to both chains.
    #[arg(long, default_value_t = 6)]
    pub shared: usize,
    /// Validators that belong only to chain B.
    #[arg(long, default_value_t = 1)]
    pub only_b: usize,
    /// Allow chains that share fewer validators than about two thirds, and merge as long as at most this
    /// many of the shared ones are faulty. Merges then need more of them to vote, and can get stuck.
    /// See docs/low-overlap.md.
    #[arg(long, value_name = "COUNT")]
    pub faulty_shared: Option<usize>,
    /// First port. Each validator uses one for peers and one for its API.
    #[arg(long, default_value_t = 9400)]
    pub port: u16,
    /// Chains that keep their state in an EVM, such as "B" or "A,B". Gas is free there, because the
    /// example users have too little. Set `evm` in network.json to charge for it.
    #[arg(long, value_delimiter = ',')]
    pub evm: Vec<AssetArg>,
    /// Address of an Ethereum wallet, such as "0x12…". Chains with an EVM then accept what wallets sign,
    /// give this one 10^18 units, which it shows as 1, and charge 1 for each unit of gas. Such signatures
    /// are not safe from quantum computers, unlike all others here. Can be repeated.
    #[arg(long, value_name = "ADDRESS", requires = "evm")]
    pub wallet: Vec<String>,
}

/// A validator, as everyone sees it.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Member {
    /// Public key in hex.
    pub key: String,
    /// "A", "B", or "AB".
    pub chains: String,
    /// Where peers connect.
    pub address: SocketAddr,
    /// Where the HTTP API listens. It has no access control, so keep it private.
    pub api: SocketAddr,
}

/// What a chain starts with besides its users' balances of its own asset.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Market {
    /// Balances of the partner's asset, by user id.
    pub bridged: BTreeMap<String, u64>,
    /// What the swap pool has of assets A and B.
    pub reserves: [u64; 2],
    /// What the lending market can lend, in the partner's asset.
    pub cash: u64,
    /// Price of the lending market's collateral, in millionths.
    pub price: u64,
    /// Id of the user who may change the price.
    pub oracle: Option<String>,
    /// Id of the user who may withdraw the fees that the chain collects.
    pub treasurer: Option<String>,
    /// Least that a program has to bid for each balance, reserve or loan it uses, in the chain's
    /// own asset. Merges have to bid more while many wait.
    pub min_bid: u64,
    /// Least fee for a payment, in the chain's own asset.
    pub min_fee: u64,
    /// What a payer owes on top for each user whose public key the chain has not seen, in the chain's
    /// own asset. The chain keeps the key forever.
    pub key_fee: u64,
    /// What a merge pays for each unit of gas that its calls of contracts ask for, in the chain's own asset. Both
    /// chains run all of them, so this also matters to chains without an EVM.
    #[serde(default)]
    pub merge_gas_price: u64,
    /// Only chains that have this have an EVM.
    pub evm: Option<EvmRules>,
}

/// How a chain runs its EVM.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvmRules {
    /// Price of a unit of gas in the chain's own asset.
    pub gas_price: u64,
    /// Tells the chain from all others. Has to be new for each chain and network, or else others can
    /// repeat a wallet's transactions there.
    pub chain_id: u64,
    /// Whether the chain accepts transactions that Ethereum wallets signed. Those signatures are not safe
    /// from quantum computers.
    #[serde(default)]
    pub wallets: bool,
}

/// Reads a user's id, or the address of an Ethereum wallet.
pub fn user(text: &str) -> Result<UserId> {
    match text.strip_prefix("0x") {
        Some(address) => {
            let address = from_hex(address).and_then(|bytes| bytes.try_into().ok());
            Ok(UserId::wallet(address.context("an address has 0x and 40 hex digits")?))
        }
        None => parse(text),
    }
}

/// Contents of `network.json`. Must be the same for every validator.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Network {
    /// Validators of both chains.
    pub validators: Vec<Member>,
    /// Initial balances by chain and user id, which is a hash of the user's public key, or by the address
    /// of an Ethereum wallet.
    pub accounts: BTreeMap<String, BTreeMap<String, u64>>,
    /// Swap pools and lending markets by chain.
    #[serde(default)]
    pub markets: BTreeMap<String, Market>,
    /// If set, merges need votes of more shared validators, and survive if this many are faulty. Chains
    /// that share fewer than about two thirds of their validators need this.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub faulty_shared: Option<usize>,
    /// Pace of each chain.
    pub block_time_ms: u64,
    /// First round length of a merged block.
    pub merge_timeout_ms: u64,
    /// Wait for the partner before aborting a merge.
    pub patience_ms: u64,
    /// How long after a join chain B lets chain A decide about a merge that the shared validators leave
    /// open. Should be much longer than `patience_ms`. Only matters with `faulty_shared`.
    #[serde(default = "give_up_ms")]
    pub give_up_ms: u64,
    /// Base chain blocks from one state commitment to the next. Validators that miss more than
    /// twice as many skip them with a state sync.
    pub checkpoint_blocks: u64,
}

fn give_up_ms() -> u64 {
    60_000
}

pub fn parse<T: DecodeExt<()>>(text: &str) -> Result<T> {
    let bytes = from_hex(text.trim()).context("not hex")?;
    T::decode(bytes::Bytes::from(bytes)).map_err(|error| anyhow::anyhow!("malformed: {error}"))
}

pub fn index(chain: &str) -> Result<usize> {
    match chain {
        "A" => Ok(Chain::A.index()),
        "B" => Ok(Chain::B.index()),
        other => bail!("unknown chain {other}"),
    }
}

impl Network {
    /// Reads `network.json`.
    pub fn load(dir: &Path) -> Result<Self> {
        let path = dir.join("network.json");
        let text = fs::read(&path).with_context(|| format!("cannot read {}", path.display()))?;
        serde_json::from_slice(&text).with_context(|| format!("invalid {}", path.display()))
    }

    /// Says how to reach the chains with a wallet.
    pub fn print_wallets(&self) {
        for (chain, market) in &self.markets {
            let Some(rules) = market.evm.as_ref().filter(|rules| rules.wallets) else { continue };
            let Some(member) = self.validators.iter().find(|v| v.chains.contains(chain)) else {
                continue;
            };
            let (api, id) = (member.api, rules.chain_id);
            println!("Chain {chain} for wallets: http://{api}/rpc/{chain} with chain id {id}");
        }
    }

    /// Converts the file into protocol settings.
    pub fn setup(&self) -> Result<Setup> {
        let validators: Vec<PublicKey> =
            self.validators.iter().map(|v| parse(&v.key)).collect::<Result<_>>()?;
        let mut distinct = validators.clone();
        distinct.sort();
        distinct.dedup();
        ensure!(distinct.len() == validators.len(), "a validator key is repeated");
        let members = |chain: &str| {
            let of = |v: &Member| v.chains.contains(chain);
            (0..self.validators.len()).filter(|&i| of(&self.validators[i])).collect::<Vec<_>>()
        };
        let graph = graph(members("A"), members("B"), self.faulty_shared)?;
        let mut accounts = [BTreeMap::new(), BTreeMap::new()];
        for (chain, balances) in &self.accounts {
            for (key, amount) in balances {
                accounts[index(chain)?].insert(user(key)?, *amount);
            }
        }
        let mut contracts = [Contracts::default(), Contracts::default()];
        for (chain, market) in &self.markets {
            let bridged = market.bridged.iter().map(|(key, amount)| Ok((user(key)?, *amount)));
            contracts[index(chain)?] = Contracts {
                bridged: bridged.collect::<Result<_>>()?,
                reserves: market.reserves,
                cash: market.cash,
                price: market.price,
                oracle: market.oracle.as_deref().map(parse).transpose()?,
                treasurer: market.treasurer.as_deref().map(parse).transpose()?,
                min_bid: market.min_bid,
                min_fee: market.min_fee,
                key_fee: market.key_fee,
                merge_gas_price: market.merge_gas_price,
                evm: market.evm.as_ref().map(|rules| Rules {
                    gas_price: rules.gas_price,
                    chain_id: rules.chain_id,
                    wallets: rules.wallets,
                }),
            };
        }
        ensure!(
            genesis(&accounts, &contracts).is_some(),
            "too much of an asset, or two users with one address"
        );
        if let [Some(a), Some(b)] = contracts.each_ref().map(|c| c.evm) {
            ensure!(a.chain_id != b.chain_id, "both chains have the same chain_id");
        }
        ensure!(self.block_time_ms <= 500, "block_time_ms must be at most 500");
        ensure!(self.merge_timeout_ms > 0, "merge_timeout_ms must be positive");
        ensure!(self.checkpoint_blocks > 0, "checkpoint_blocks must be positive");
        Ok(Setup {
            validators,
            graph,
            accounts,
            contracts,
            block_time: Duration::from_millis(self.block_time_ms),
            merge_timeout: Duration::from_millis(self.merge_timeout_ms),
            patience: Duration::from_millis(self.patience_ms),
            give_up: Duration::from_millis(self.give_up_ms),
            l1: None,
            checkpoint: self.checkpoint_blocks,
            max_open: u64::MAX,
        })
    }
}

fn graph(
    a: impl IntoIterator<Item = usize>,
    b: impl IntoIterator<Item = usize>,
    faulty_shared: Option<usize>,
) -> Result<Graph> {
    match faulty_shared {
        Some(faulty) => Graph::with_few_shared(a, b, faulty).context("unusable validator sets"),
        None => Graph::new(a, b).context("unusable validator sets, unless you set faulty_shared"),
    }
}

/// Directory with a validator's key and storage.
pub fn validator_dir(dir: &Path, index: usize) -> PathBuf {
    dir.join(format!("validator-{index}"))
}

/// Reads a private key file.
pub fn load_key(path: &Path) -> Result<PrivateKey> {
    let text = fs::read_to_string(path).with_context(|| format!("no key at {}", path.display()))?;
    parse(&text).with_context(|| format!("invalid key at {}", path.display()))
}

/// Path of a user's key.
pub fn user_key(dir: &Path, name: &str) -> PathBuf {
    dir.join("users").join(format!("{name}.key"))
}

fn new_key(path: &Path) -> Result<PrivateKey> {
    let seed: [u8; 32] = rand::random();
    let key = PrivateKey::decode(bytes::Bytes::copy_from_slice(&seed)).expect("any seed is a key");
    let mut file = fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)?;
    writeln!(file, "{}", hex(&key.encode()))?;
    Ok(key)
}

/// Creates a network directory with fresh keys, example users, a lending market on chain A and a swap
/// pool on chain B.
pub fn init(dir: &Path, shape: &Shape) -> Result<()> {
    let count = shape.only_a + shape.shared + shape.only_b;
    let last = usize::from(shape.port) + 2 * count;
    ensure!(last <= usize::from(u16::MAX), "ports run past 65535");
    let split = shape.only_a + shape.shared;
    graph(0..split, shape.only_a..count, shape.faulty_shared)?;
    if let Some(parent) = dir.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::create_dir(dir).with_context(|| format!("cannot create {}", dir.display()))?;
    fs::create_dir(dir.join("users"))?;

    let local = |port: usize| SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), port as u16);
    let mut validators = Vec::new();
    for i in 0..count {
        let home = validator_dir(dir, i);
        fs::create_dir(&home)?;
        let chains = [(i < split, "A"), (i >= shape.only_a, "B")];
        validators.push(Member {
            key: hex(&new_key(&home.join("key"))?.public_key().encode()),
            chains: chains.iter().filter(|(member, _)| *member).map(|(_, name)| *name).collect(),
            address: local(usize::from(shape.port) + 2 * i),
            api: local(usize::from(shape.port) + 2 * i + 1),
        });
    }
    let mut accounts = BTreeMap::from([("A", BTreeMap::new()), ("B", BTreeMap::new())]);
    let users = [
        ("pool", 1000, 0),
        ("maker", 0, 1000),
        ("carol", 0, 0),
        ("dave", 100, 100),
        ("borrower", 10_100, 0),
        ("searcher", 100, 100),
        ("oracle", 100, 0),
        // Needs something to pay for the first withdrawal and its key.
        ("treasurer", 12, 12),
    ];
    let (mut oracle, mut treasurer) = (None, None);
    for (name, a, b) in users {
        let key = hex(&new_key(&user_key(dir, name))?.id().encode());
        for (chain, amount) in [("A", a), ("B", b)] {
            accounts.entry(chain).or_default().insert(key.clone(), amount);
        }
        match name {
            "oracle" => oracle = Some(key),
            "treasurer" => treasurer = Some(key),
            _ => {}
        }
    }
    let common = Market { treasurer, min_bid: 1, min_fee: 1, key_fee: 10, ..Market::default() };
    let lending = Market { cash: 100_000, price: 1_100_000, oracle, ..common.clone() };
    let pool = Market { reserves: [10_000_000, 8_440_000], ..common };
    for wallet in &shape.wallet {
        user(wallet)?;
        for chain in &shape.evm {
            let chain = ["A", "B"][chain.0 as usize];
            accounts.entry(chain).or_default().insert(wallet.clone(), 1_000_000_000_000_000_000);
        }
    }
    let wallets = !shape.wallet.is_empty();
    let id = 1_000_000_000 + u64::from(rand::random::<u32>()) * 2;
    let evm = |asset| {
        let has = shape.evm.iter().any(|a| a.0 == asset);
        let gas_price = u64::from(wallets);
        has.then_some(EvmRules { gas_price, chain_id: id + asset as u64, wallets })
    };
    // As much as for other gas. Users of the other chain could not afford that with their few units.
    let set = |market: Market, asset| {
        let evm = evm(asset);
        let merge_gas_price = evm.as_ref().map_or(0, |rules| rules.gas_price);
        Market { evm, merge_gas_price, ..market }
    };
    let (lending, pool) = (set(lending, Asset::A), set(pool, Asset::B));
    let network = Network {
        validators,
        accounts: accounts.into_iter().map(|(chain, list)| (chain.into(), list)).collect(),
        faulty_shared: shape.faulty_shared,
        markets: [("A", lending), ("B", pool)].map(|(chain, m)| (chain.into(), m)).into(),
        block_time_ms: 200,
        merge_timeout_ms: 500,
        patience_ms: 5000,
        give_up_ms: give_up_ms(),
        checkpoint_blocks: 256,
    };
    fs::write(dir.join("network.json"), serde_json::to_vec_pretty(&network)?)?;
    Ok(())
}
