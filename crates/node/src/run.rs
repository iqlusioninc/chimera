//! One validator process.
use crate::{
    config::{self, Network, parse},
    rpc,
};
use anyhow::{Context as _, Result, bail, ensure};
use axum::{
    Json, Router,
    extract::{DefaultBodyLimit, Path as UrlPath, State},
    http::StatusCode,
    routing::{get, post},
};
use chimera_lane::Chain;
use chimera_lane::keys::{Name, PublicKey, name};
use chimera_merge::{
    evm::Receipt,
    market::Slot,
    simulate::Need,
    tx::{Asset, Op, Request, Transfer, UserId},
    validator::{CHANNELS, MAX_MESSAGE_SIZE, Validator},
};
use commonware_codec::Encode as _;
use commonware_cryptography::{ChaCha20Poly1305, Sha3_256, Signer as _};
use commonware_cryptography_ml_kem::MlKem768;
use commonware_formatting::hex;
use commonware_p2p::{Address, AddressableManager as _, authenticated::lookup};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Quota, Runner as _, Supervisor as _, buffer::paged::CacheRef, tokio as runtime,
};
use commonware_stream::{
    Entry as _,
    cups::{self, Cups},
    sake::{self, Identity, Sake},
};
use commonware_utils::{NZU16, NZU32, NZUsize, TryCollect as _, ordered::Map};
use futures::future::select_all;
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    net::{IpAddr, SocketAddr},
    path::Path,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

/// A validator's answer to `GET /status`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Status {
    /// Whether the validator is taking part in a merge, and so connects to the partner chain.
    pub merging: bool,
    /// The chains it validates, "A" and "B".
    pub chains: BTreeMap<String, ChainStatus>,
}

/// One chain's finalized state.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainStatus {
    /// Blocks applied.
    pub height: u64,
    /// Time of the last block, in milliseconds since 1970.
    pub time: u64,
    /// Least bid for a merge now. Rises while many wait, but never below the network's `min_bid`.
    pub current_bid: u64,
    /// Whether the chain has joined a merge that is not decided.
    pub joining: bool,
    /// Merged blocks applied.
    pub merged_height: u64,
    /// Height of the last state sync, or zero. The validator never saw some of the blocks before.
    pub synced_height: u64,
    /// Accounts by user id.
    pub accounts: BTreeMap<String, Account>,
    /// The chain's swap pool and lending market.
    pub market: Market,
    /// Whether each settled merge request took effect, by request id. Can lack those before the
    /// last state sync.
    pub merges: BTreeMap<String, bool>,
    /// Why those that both chains joined had no effect.
    pub failures: BTreeMap<String, String>,
}

/// A swap pool and a lending market.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Market {
    /// What the swap pool has of assets A and B.
    pub reserves: [u64; 2],
    /// What can be borrowed, in the partner's asset.
    pub cash: u64,
    /// Price of the collateral, in millionths.
    pub price: u64,
    /// Units of the chain's own asset that are on the partner chain.
    pub abroad: u64,
    /// What users paid for programs so far, in the chain's own asset.
    pub fees: u64,
}

/// What a transaction of an EVM did, or would do.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EvmResult {
    /// Whether it succeeded.
    pub ran: bool,
    /// Gas that it used.
    pub gas: u64,
    /// The contract that it created, in hex.
    pub created: Option<String>,
    /// What it returned, in hex. Validators do not keep this for transactions in blocks.
    pub output: String,
}

impl EvmResult {
    fn new(receipt: &Receipt, output: &[u8]) -> Self {
        let created = receipt.created.map(|address| hex(&address));
        Self { ran: receipt.ran, gas: receipt.gas, created, output: hex(output) }
    }
}

/// One account.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Account {
    /// Balance of the chain's own asset.
    pub balance: u64,
    /// Balance of the partner's asset.
    pub bridged: u64,
    /// Own asset pledged to the lending market.
    pub collateral: u64,
    /// What it owes the lending market.
    pub debt: u64,
    /// Nonce of the next payment.
    pub nonce: u64,
    /// Whether a merge has locked it.
    pub locked: bool,
    /// Whether the chain has seen the user's public key, so that it can be left out.
    pub key_known: bool,
}

fn status(validator: &Validator) -> Status {
    let mut chains = BTreeMap::new();
    for chain in Chain::ALL {
        let Some(base) = &validator.bases[chain.index()] else { continue };
        let state = base.finalized();
        let account = |key: &UserId| Account {
            balance: state.balance(key),
            bridged: state.get(&Slot::Bridged(*key)),
            collateral: state.get(&Slot::Collateral(*key)),
            debt: state.get(&Slot::Debt(*key)),
            nonce: state.nonce(key),
            locked: state.locks.iter().any(|slot| slot.user() == Some(key)),
            key_known: state.keys().contains(key),
        };
        let market = Market {
            reserves: [Asset::A, Asset::B].map(|asset| state.get(&Slot::Reserve(asset))),
            cash: state.get(&Slot::Cash),
            price: state.get(&Slot::Price),
            abroad: state.get(&Slot::Abroad),
            fees: state.get(&Slot::Fees),
        };
        let users = state.users();
        let history = validator.merger.history(chain);
        // Report only merges whose effect is already in the accounts.
        let applied = history.resolutions.range(..=state.lane_height);
        let outcomes: Vec<_> = applied.flat_map(|(_, r)| &r.outcomes).collect();
        let failures =
            outcomes.iter().filter_map(|(id, o)| Some((hex(id), o.failure?.to_string())));
        let status = ChainStatus {
            height: state.height,
            time: state.time,
            current_bid: state.current_bid(),
            joining: !state.idle(chain.into()),
            merged_height: state.lane_height,
            synced_height: base.synced(),
            accounts: users.into_iter().map(|k| (hex(&k.encode()), account(k))).collect(),
            market,
            failures: failures.collect(),
            merges: outcomes.iter().map(|(id, outcome)| (hex(id), outcome.ran)).collect(),
        };
        chains.insert(["A", "B"][chain.index()].to_string(), status);
    }
    Status { merging: validator.merger.connected(), chains }
}

type Reply = (StatusCode, &'static str);

async fn transfer(State(validator): State<Arc<Validator>>, body: String) -> Reply {
    match parse::<Transfer>(&body) {
        Ok(transfer) => {
            let Some(base) = &validator.bases[transfer.asset as usize] else {
                return (StatusCode::NOT_FOUND, "not a validator of this chain");
            };
            if !transfer.verify_with(base.finalized().keys()) {
                return (StatusCode::BAD_REQUEST, "bad signature or unknown key");
            }
            validator.transfer(transfer);
            (StatusCode::ACCEPTED, "queued")
        }
        Err(_) => (StatusCode::BAD_REQUEST, "malformed"),
    }
}

/// Whether one of this validator's chains accepts that everyone agreed. If some do so on chain, all of them
/// have to accept it, because the others cannot tell.
fn signed(validator: &Validator, request: &Request) -> bool {
    let accepts = |chain: Chain| {
        let state = validator.bases[chain.index()].as_ref()?.finalized();
        Some(match request.local() {
            Some(chain) => request.verify_local(chain, state.keys()),
            None => state.accepts(chain.into(), request),
        })
    };
    let mut answers = Chain::ALL.into_iter().filter_map(accepts);
    if request.asked.is_empty() { answers.any(|yes| yes) } else { answers.all(|yes| yes) }
}

async fn merge(State(validator): State<Arc<Validator>>, body: String) -> Reply {
    match parse::<Request>(&body) {
        Ok(request) if signed(&validator, &request) => {
            validator.request(&request);
            (StatusCode::ACCEPTED, "queued")
        }
        Ok(_) => {
            (StatusCode::BAD_REQUEST, "not everyone who has to agree did, or with unknown keys")
        }
        Err(_) => (StatusCode::BAD_REQUEST, "malformed"),
    }
}

/// A chain of this validator that has an EVM.
fn evm(validator: &Validator, chain: &str) -> Result<Arc<chimera_merge::state::State>, StatusCode> {
    let index = config::index(chain).map_err(|_| StatusCode::BAD_REQUEST)?;
    let state = validator.bases[index].as_ref().map(|base| base.finalized());
    state.filter(|state| state.evm.is_some()).ok_or(StatusCode::NOT_FOUND)
}

/// What a program's transaction did, once it is in a finalized block.
async fn receipt(
    State(validator): State<Arc<Validator>>,
    UrlPath((chain, program)): UrlPath<(String, String)>,
) -> Result<Json<Option<EvmResult>>, StatusCode> {
    let program = parse(&program).map_err(|_| StatusCode::BAD_REQUEST)?;
    let state = evm(&validator, &chain)?;
    let receipt = state.evm.as_ref().and_then(|evm| evm.receipt(&program));
    Ok(Json(receipt.map(|receipt| EvmResult::new(receipt, &[]))))
}

/// What a transaction would do after the last finalized block. It is an [`Op::Evm`] in hex.
async fn view(
    State(validator): State<Arc<Validator>>,
    UrlPath(chain): UrlPath<String>,
    body: String,
) -> Result<Json<EvmResult>, StatusCode> {
    let op: Op = parse(&body).map_err(|_| StatusCode::BAD_REQUEST)?;
    let call = Request {
        ops: vec![op],
        nonce: 0,
        fee: None,
        expires: 0,
        asked: vec![],
        list: Default::default(),
        fills: vec![],
        signatures: vec![],
    }
    .evm();
    let state = evm(&validator, &chain)?;
    let run = || {
        let (receipt, output) = state.evm.as_ref()?.view(&call?, state.height, state.time)?;
        Some(EvmResult::new(&receipt, &output))
    };
    // It can take as long as a whole block.
    let result = tokio::task::block_in_place(run);
    result.map(Json).ok_or(StatusCode::BAD_REQUEST)
}

/// The code of a contract in hex, empty if there is none.
async fn code(
    State(validator): State<Arc<Validator>>,
    UrlPath((chain, address)): UrlPath<(String, String)>,
) -> Result<String, StatusCode> {
    let address = parse(&address).map_err(|_| StatusCode::BAD_REQUEST)?;
    let state = evm(&validator, &chain)?;
    let code = state.evm.as_ref().and_then(|evm| evm.code(&address));
    Ok(code.map(|code| hex(code)).unwrap_or_default())
}

/// What a program would find on a chain after the last finalized block. Takes a [`Need`] and returns a
/// [`Found`](chimera_merge::simulate::Found), both in hex.
async fn find(
    State(validator): State<Arc<Validator>>,
    UrlPath(chain): UrlPath<String>,
    body: String,
) -> Result<String, StatusCode> {
    let need: Need = parse(&body).map_err(|_| StatusCode::BAD_REQUEST)?;
    let index = config::index(&chain).map_err(|_| StatusCode::BAD_REQUEST)?;
    let base = validator.bases[index].as_ref().ok_or(StatusCode::NOT_FOUND)?;
    Ok(hex(&base.finalized().find(&need).encode()))
}

/// Whether a request ran or failed, in a finalized block of any of this validator's
/// chains. They forget it some time after it expired.
async fn done(
    State(validator): State<Arc<Validator>>,
    UrlPath(request): UrlPath<String>,
) -> Result<Json<bool>, StatusCode> {
    let request = parse(&request).map_err(|_| StatusCode::BAD_REQUEST)?;
    let mut bases = validator.bases.iter().flatten();
    Ok(Json(bases.any(|base| base.finalized().done(&request))))
}

fn is_local(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(ip) => ip.is_loopback() || ip.is_private(),
        IpAddr::V6(ip) => ip.is_loopback() || ip.is_unique_local(),
    }
}

/// Runs validator `index` until one of its tasks fails.
pub fn run(dir: &Path, index: usize, listen: Option<SocketAddr>) -> Result<()> {
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| "warn,chimera_lane=info,chimera_merge=info".into()),
        )
        .with_writer(std::io::stderr)
        .init();
    let network = Network::load(dir)?;
    let setup = network.setup()?;
    let member = network.validators.get(index).context("no such validator")?.clone();
    let home = config::validator_dir(dir, index);
    let signer = config::load_key(&home.join("key"))?;
    ensure!(signer.public_key() == setup.validators[index], "key does not match network.json");
    // Two processes with one key would contradict each other and look malicious.
    let lock = std::fs::File::create(home.join("lock"))?;
    lock.try_lock().context("this validator is already running")?;

    let runtime = runtime::Config::new()
        .with_worker_threads(NZUsize!(2))
        .with_storage_directory(home.join("data"));
    runtime::Runner::new(runtime).start(|context| async move {
        let upgrader = Cups::<_, ChaCha20Poly1305>::new(Sake::new(
            Identity::new(name(&signer.public_key())).with::<Sha3_256>(signer.clone(), MlKem768),
            Duration::from_secs(5),
            Duration::from_secs(10),
            Sequential,
        ));
        // Names are hashes of the keys, so there is just one generation of them.
        let entry: cups::Entry<sake::Named<PublicKey, MlKem768, Sha3_256>> =
            upgrader.named(MlKem768, 0, cups::Version::V1);
        let local = network.validators.iter().all(|v| is_local(v.address.ip()));
        let preset = if local { lookup::Config::local } else { lookup::Config::recommended };
        let mut p2p = preset(
            upgrader,
            b"chimera-node-p2p",
            listen.unwrap_or(member.address),
            NZUsize!(setup.validators.len()),
            MAX_MESSAGE_SIZE,
            NZUsize!(4096),
        );
        // Track only the newest set, so that narrowing it closes connections to the partner.
        p2p.tracked_peer_sets = NZUsize!(1);
        let (mut p2p, oracle) = lookup::Network::new(context.child("network"), p2p);

        let peers = |keep: &dyn Fn(usize) -> bool| -> Map<Name, (Address, PublicKey)> {
            let all = setup.validators.iter().zip(&network.validators).enumerate();
            all.filter(|(j, _)| keep(*j))
                .map(|(_, (key, v))| (name(key), (Address::from(v.address), key.clone())))
                .try_collect()
                .expect("keys are distinct")
        };
        let own = peers(&|j| setup.neighbors(index, j));
        let everyone = peers(&|_| true);
        let ids = AtomicU64::new(0);
        let tracker = oracle.clone();
        let connect = Box::new(move |merging: bool| {
            tracing::info!(merging, "changing peers");
            let peers = if merging { everyone.clone() } else { own.clone() };
            let _ = tracker.clone().track(ids.fetch_add(1, Ordering::Relaxed), entry.peers(peers));
        });

        let quota = Quota::per_second(NZU32!(10_000));
        let channels = (0..CHANNELS).map(|channel| p2p.register(channel, quota)).collect();
        let mut validator = Validator::start(
            context.child("validator"),
            &setup,
            signer,
            "chimera",
            channels,
            oracle,
            connect,
            CacheRef::new(NZU16!(4096), NZUsize!(1024)),
        );
        let mut tasks = std::mem::take(&mut validator.handles);
        tasks.push(p2p.start());

        let app = Router::new()
            .route("/status", get(async |State(v): State<Arc<Validator>>| Json(status(&v))))
            .route("/transfer", post(transfer))
            .route("/find/{chain}", post(find))
            .route("/merge", post(merge))
            .route("/done/{request}", get(done))
            .route("/evm/{chain}/receipt/{program}", get(receipt))
            .route("/evm/{chain}/code/{address}", get(code))
            .route("/evm/{chain}/view", post(view))
            .route("/rpc/{chain}", post(rpc::serve).options(rpc::preflight))
            .layer(DefaultBodyLimit::max(2 * 1024 * 1024))
            .with_state(Arc::new(validator));
        let listener = tokio::net::TcpListener::bind(member.api)
            .await
            .with_context(|| format!("cannot serve the API on {}", member.api))?;
        tracing::info!(index, peers = %member.address, api = %member.api, "running");
        let api = std::pin::pin!(async { axum::serve(listener, app).await });
        match futures::future::select(api, select_all(tasks)).await {
            futures::future::Either::Left((result, _)) => {
                result?;
                bail!("the API stopped")
            }
            // Stopping is safer than running on without a part of the protocol.
            futures::future::Either::Right(((result, _, _), _)) => {
                bail!("a validator task stopped: {result:?}")
            }
        }
    })
}
