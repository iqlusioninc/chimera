//! A base chain: accounts ordered by the chain's own Simplex consensus.
//!
//! Simplex agrees on block digests. [`Actor`] moves the blocks behind them between validators,
//! makes them durable before voting for them, executes them, and turns finalized joins into
//! claims for the lane.
use crate::{
    merger::{MAX_PAYLOAD, Merger},
    state::State,
    sync::{Ask, Manifest, Snapshot, Sync},
    tx::{Asset, Block, Claim, Header, MAX_ITEMS, MAX_VALIDATORS, Request, Scheme, Transfer},
};
use bytes::{BufMut, Bytes};
use chimera_lane::{Chain, Key, Mailbox as Lane};
use commonware_actor::{
    Feedback,
    mailbox::{self, Policy},
};
use commonware_codec::{
    Buf, Decode as _, Encode, EncodeSize, Error, RangeCfg, Read, ReadExt, Write,
};
use commonware_consensus::{
    Automaton, CertifiableAutomaton, Relay, Reporter,
    simplex::{
        Plan,
        types::{Activity, Context, Finalization},
    },
    types::Round,
};
use commonware_cryptography::{Hasher as _, Sha256, ed25519::PublicKey, sha256::Digest};
use commonware_macros::select;
use commonware_p2p::{Receiver, Recipients, Sender};
use commonware_runtime::{
    Clock, Handle, Metrics, ReadOptions, Spawner, Storage, buffer::paged::CacheRef,
};
use commonware_storage::journal::{
    Error as JournalError,
    contiguous::{Contiguous as _, variable},
};
use commonware_utils::channel::oneshot;
use futures::{StreamExt as _, pin_mut};
use std::{
    collections::{BTreeMap, HashMap, HashSet, VecDeque},
    num::{NonZeroU64, NonZeroUsize},
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, SystemTime},
};
use tracing::{debug, error, info};

/// Largest base chain network message, in bytes.
pub const MAX_MESSAGE: usize = 2 * MAX_PAYLOAD;
/// Target size of a block's transactions. Keeps two claims within one merged block.
const MAX_BODY: usize = MAX_PAYLOAD / 4;
/// Ancestors sent along with a requested block, to speed up catching up.
const FETCH_BLOCKS: usize = 64;
/// Blocks kept that arrived before consensus mentioned them.
const EARLY_BLOCKS: usize = 256;
/// Payments, and requests, that can wait for a block.
const MAX_POOL: usize = 4096;
/// How often to ask again for missing blocks, and to look for lane progress.
const RETRY: Duration = Duration::from_millis(200);
/// How often to send waiting transactions again, since peers may have been offline.
const REGOSSIP: Duration = Duration::from_secs(3);
/// How long a validator may make no progress, or wait for a state sync to replace the blocks it
/// misses, before it tries the other way as well.
const STUCK: Duration = Duration::from_secs(5);
/// States kept for others. A download takes a while, and a new state should not cut it off.
const SNAPSHOTS: usize = 2;

/// Digest of a chain's empty first block.
pub fn genesis(chain: Chain) -> Digest {
    Sha256::hash(&[b"chimera-merge-genesis", &[chain.index() as u8]])
}

/// What validators of one chain send each other besides consensus messages.
#[allow(clippy::large_enum_variant)] // Short-lived.
enum Packet {
    /// Blocks, each followed by its parent.
    Blocks(Vec<Block>),
    /// Asks for a block.
    Want(Digest),
    Transfer(Transfer),
    Request(Request),
    /// Asks for the newest state after this height.
    WantState(u64),
    /// Offers a state.
    State(Manifest),
    /// Asks for a chunk of the state with this commitment.
    WantChunk(Digest, u64),
    Chunk(Digest, u64, Bytes),
}

impl Write for Packet {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Blocks(blocks) => {
                0u8.write(buf);
                blocks.write(buf);
            }
            Self::Want(digest) => {
                1u8.write(buf);
                digest.write(buf);
            }
            Self::Transfer(transfer) => {
                2u8.write(buf);
                transfer.write(buf);
            }
            Self::Request(request) => {
                3u8.write(buf);
                request.write(buf);
            }
            Self::WantState(height) => {
                4u8.write(buf);
                height.write(buf);
            }
            Self::State(manifest) => {
                5u8.write(buf);
                manifest.write(buf);
            }
            Self::WantChunk(state, index) => {
                6u8.write(buf);
                state.write(buf);
                index.write(buf);
            }
            Self::Chunk(state, index, chunk) => {
                7u8.write(buf);
                state.write(buf);
                index.write(buf);
                chunk.write(buf);
            }
        }
    }
}

impl EncodeSize for Packet {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Blocks(blocks) => blocks.encode_size(),
            Self::Want(digest) => digest.encode_size(),
            Self::Transfer(transfer) => transfer.encode_size(),
            Self::Request(request) => request.encode_size(),
            Self::WantState(height) => height.encode_size(),
            Self::State(manifest) => manifest.encode_size(),
            Self::WantChunk(state, index) => state.encode_size() + index.encode_size(),
            Self::Chunk(state, index, chunk) => {
                state.encode_size() + index.encode_size() + chunk.encode_size()
            }
        }
    }
}

impl Read for Packet {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Blocks(Vec::read_cfg(buf, &(RangeCfg::from(1..=FETCH_BLOCKS), ()))?)),
            1 => Ok(Self::Want(Digest::read(buf)?)),
            2 => Ok(Self::Transfer(Transfer::read(buf)?)),
            3 => Ok(Self::Request(Request::read(buf)?)),
            4 => Ok(Self::WantState(u64::read(buf)?)),
            5 => Ok(Self::State(Manifest::read(buf)?)),
            6 => Ok(Self::WantChunk(Digest::read(buf)?, u64::read(buf)?)),
            7 => {
                let limit = RangeCfg::from(..=MAX_MESSAGE);
                let (state, index) = (Digest::read(buf)?, u64::read(buf)?);
                Ok(Self::Chunk(state, index, Bytes::read_cfg(buf, &limit)?))
            }
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

/// An entry of the chain's log.
#[allow(clippy::large_enum_variant)] // Short-lived.
enum Record {
    /// A block this validator may have voted for, or needs to execute.
    Block(Block),
    /// The chain finalized a block. It and its ancestors are earlier in the log.
    Finalized(Finalization<Scheme, Digest>),
    /// A state that this validator continued from, without the blocks before it.
    Snapshot(Snapshot),
}

impl Write for Record {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Block(block) => {
                0u8.write(buf);
                block.write(buf);
            }
            Self::Finalized(finalization) => {
                1u8.write(buf);
                finalization.write(buf);
            }
            Self::Snapshot(snapshot) => {
                2u8.write(buf);
                snapshot.write(buf);
            }
        }
    }
}

impl EncodeSize for Record {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Block(block) => block.encode_size(),
            Self::Finalized(finalization) => finalization.encode_size(),
            Self::Snapshot(snapshot) => snapshot.encode_size(),
        }
    }
}

impl Read for Record {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Block(Block::read(buf)?)),
            1 => Ok(Self::Finalized(Finalization::read_cfg(buf, &MAX_VALIDATORS)?)),
            2 => Ok(Self::Snapshot(Snapshot::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

#[allow(clippy::large_enum_variant)] // Short-lived.
enum Message {
    Propose { parent: Digest, response: oneshot::Sender<Digest> },
    Verify { parent: Digest, block: Digest, response: oneshot::Sender<bool> },
    Broadcast(Digest),
    Finalized(Finalization<Scheme, Digest>),
    Transfer(Transfer),
    Request(Request),
}

impl Policy for Message {
    type Overflow = VecDeque<Self>;

    fn handle(overflow: &mut Self::Overflow, message: Self) {
        overflow.push_back(message);
    }
}

/// Connects a chain's consensus and its users to its [`Actor`].
#[derive(Clone)]
pub struct Base {
    sender: mailbox::Sender<Message>,
    finalized: Arc<Mutex<State>>,
    synced: Arc<AtomicU64>,
}

impl Base {
    /// Accounts after the last finalized block that this validator has executed.
    pub fn finalized(&self) -> State {
        self.finalized.lock().expect("no panics while held").clone()
    }

    /// Height of the last state sync. Zero if this validator has executed every block itself.
    pub fn synced(&self) -> u64 {
        self.synced.load(Ordering::Relaxed)
    }

    /// Queues a payment and passes it on to the chain's validators.
    pub fn transfer(&self, transfer: Transfer) {
        let _ = self.sender.enqueue(Message::Transfer(transfer));
    }

    /// Queues a merge request and passes it on to the chain's validators.
    pub fn request(&self, request: Request) {
        let _ = self.sender.enqueue(Message::Request(request));
    }
}

impl Automaton for Base {
    type Context = Context<Digest, PublicKey>;
    type Digest = Digest;

    async fn propose(&mut self, context: Self::Context) -> oneshot::Receiver<Digest> {
        let (response, receiver) = oneshot::channel();
        let _ = self.sender.enqueue(Message::Propose { parent: context.parent.1, response });
        receiver
    }

    async fn verify(&mut self, context: Self::Context, block: Digest) -> oneshot::Receiver<bool> {
        let (response, receiver) = oneshot::channel();
        let _ = self.sender.enqueue(Message::Verify { parent: context.parent.1, block, response });
        receiver
    }
}

impl CertifiableAutomaton for Base {}

impl Relay for Base {
    type Digest = Digest;
    type Name = PublicKey;
    type Plan = Plan<PublicKey>;

    fn broadcast(&mut self, digest: Digest, _: Self::Plan) -> Feedback {
        self.sender.enqueue(Message::Broadcast(digest))
    }
}

impl Reporter for Base {
    type Activity = Activity<Scheme, Digest>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        match activity {
            Activity::Finalization(f) => self.sender.enqueue(Message::Finalized(f)),
            _ => Feedback::Ok,
        }
    }
}

/// How an [`Actor`] runs.
pub struct Config {
    /// The chain.
    pub chain: Chain,
    /// Initial balances.
    pub balances: BTreeMap<PublicKey, u64>,
    /// Shortest time between this validator starting a proposal and offering it. Paces the chain.
    pub block_time: Duration,
    /// Blocks from one state commitment to the next.
    pub checkpoint: u64,
    /// Storage partition, unique per chain and validator.
    pub partition: String,
    /// Page cache for the log.
    pub page_cache: CacheRef,
    /// Messages that may queue before spilling over.
    pub mailbox_size: NonZeroUsize,
}

/// Why a block's accounts are not known.
#[derive(Debug, PartialEq, Eq)]
enum Unknown {
    /// This block has not arrived.
    Missing(Digest),
    /// The block depends on merged blocks this validator has not seen decided.
    Lane,
    /// The block, or one below it, breaks the rules.
    Invalid,
}

struct Proposal {
    parent: Digest,
    ready: SystemTime,
    response: oneshot::Sender<Digest>,
}

struct Check {
    parent: Digest,
    block: Digest,
    response: oneshot::Sender<bool>,
}

/// The chain's blocks and accounts, without input or output.
struct Ledger {
    asset: Asset,
    chain: Chain,
    merger: Merger,
    blocks: HashMap<Digest, Block>,
    /// Blocks no one asked for yet, oldest first.
    early: VecDeque<(Digest, Block)>,
    states: HashMap<Digest, State>,
    /// Last finalized block whose ancestors are all here.
    finalized: Digest,
    /// Round in which it was finalized.
    round: Option<Round>,
    /// Newest certificate whose blocks are not all here.
    ahead: Option<Finalization<Scheme, Digest>>,
    /// Last finalized block that was executed.
    executed: Digest,
    /// Where the blocks here start: the first block, or the one whose state was synced last.
    floor: (Digest, u64),
    /// Largest height known to be finalized.
    seen: u64,
    checkpoint: u64,
    /// Proofs for finalized states that were not executed yet, by height.
    proofs: BTreeMap<u64, (Vec<Header>, Finalization<Scheme, Digest>)>,
    /// Newest finalized states, by height.
    snapshots: BTreeMap<u64, Snapshot>,
    /// Payments by payer, nonce and digest. One that cannot succeed must not block a corrected
    /// one with the same nonce.
    transfers: BTreeMap<(PublicKey, u64, Digest), Transfer>,
    requests: BTreeMap<Digest, Request>,
    /// Entries to append to the log.
    records: Vec<Record>,
}

impl Ledger {
    fn new(
        chain: Chain,
        balances: BTreeMap<PublicKey, u64>,
        merger: Merger,
        checkpoint: u64,
    ) -> Self {
        let genesis = genesis(chain);
        Self {
            asset: chain.into(),
            chain,
            merger,
            blocks: HashMap::new(),
            early: VecDeque::new(),
            states: HashMap::from([(genesis, State::new(balances))]),
            finalized: genesis,
            round: None,
            ahead: None,
            executed: genesis,
            floor: (genesis, 0),
            seen: 0,
            checkpoint,
            proofs: BTreeMap::new(),
            snapshots: BTreeMap::new(),
            transfers: BTreeMap::new(),
            requests: BTreeMap::new(),
            records: Vec::new(),
        }
    }

    /// Finds a block that is needed, promoting it if it arrived early.
    fn block(&mut self, digest: Digest) -> Result<&Block, Unknown> {
        if !self.blocks.contains_key(&digest) {
            let i = self.early.iter().position(|(d, _)| *d == digest);
            let (_, block) =
                i.and_then(|i| self.early.remove(i)).ok_or(Unknown::Missing(digest))?;
            self.records.push(Record::Block(block.clone()));
            self.blocks.insert(digest, block);
        }
        Ok(&self.blocks[&digest])
    }

    /// Stores a block that arrived from a peer. Only keeps a few that nobody asked for.
    fn arrived(&mut self, block: Block, wanted: bool) {
        let digest = block.digest();
        if self.blocks.contains_key(&digest) || self.early.iter().any(|(d, _)| *d == digest) {
            return;
        }
        if wanted {
            self.records.push(Record::Block(block.clone()));
            self.blocks.insert(digest, block);
        } else {
            if self.early.len() == EARLY_BLOCKS {
                self.early.pop_front();
            }
            self.early.push_back((digest, block));
        }
    }

    /// The parent of a block, unless the blocks here do not reach down to it.
    fn below(&mut self, digest: Digest) -> Result<Digest, Unknown> {
        let (floor, height) = self.floor;
        if digest == floor {
            return Err(Unknown::Invalid);
        }
        let block = self.block(digest)?;
        // Forks off below the last finalized block.
        if block.height <= height { Err(Unknown::Invalid) } else { Ok(block.parent) }
    }

    /// Accounts after a block, executing whatever lies between it and a known state.
    fn state(&mut self, digest: Digest) -> Result<&State, Unknown> {
        let (mut path, mut cursor) = (Vec::new(), digest);
        while !self.states.contains_key(&cursor) {
            path.push(cursor);
            cursor = self.below(cursor)?;
        }
        for digest in path.into_iter().rev() {
            let block = &self.blocks[&digest];
            let state = self.states[&block.parent].clone();
            let state = self.merger.with_history(self.chain, |history| {
                if block.lane_height > history.height {
                    return Err(Unknown::Lane);
                }
                state.execute(self.asset, history, block).ok_or(Unknown::Invalid)
            })?;
            if (block.height, block.state) != (state.height, state.commitment(self.checkpoint)) {
                return Err(Unknown::Invalid);
            }
            self.states.insert(digest, state);
        }
        Ok(&self.states[&digest])
    }

    fn build(&mut self, parent: Digest) -> Result<Digest, Unknown> {
        let mut state = self.state(parent)?.clone();
        let (asset, transfers, requests) = (self.asset, &self.transfers, &self.requests);
        let block = self.merger.with_history(self.chain, |history| {
            let lane_height = history.height;
            if !state.settle(asset, history, lane_height) {
                return Err(Unknown::Lane);
            }
            // Decide on the size first, because applying a transaction changes `state`.
            let mut size = 0;
            let mut fits = |bytes: usize| {
                let fits = size + bytes <= MAX_BODY;
                size += if fits { bytes } else { 0 };
                fits
            };
            let transfers: Vec<_> = transfers
                .values()
                .filter(|t| fits(t.encode_size()) && state.transfer(asset, t))
                .take(MAX_ITEMS)
                .cloned()
                .collect();
            // A join is its request plus at most one balance per signature.
            let joins = requests
                .iter()
                .filter(|(id, r)| !history.settled(id, lane_height) && fits(2 * r.encode_size()))
                .filter_map(|(_, r)| state.join(asset, r))
                .take(MAX_ITEMS)
                .collect();
            state.height += 1;
            let (height, state) = (state.height, state.commitment(self.checkpoint));
            Ok(Block { chain: asset, parent, height, lane_height, transfers, joins, state })
        })?;
        let digest = block.digest();
        self.arrived(block, true);
        Ok(digest)
    }

    /// Whether the block may be voted for. An error means it is too early to tell.
    fn check(&mut self, parent: Digest, block: Digest) -> Result<bool, Unknown> {
        if self.block(block)?.parent != parent {
            return Ok(false);
        }
        match self.state(block) {
            Ok(_) => Ok(true),
            Err(Unknown::Invalid) => Ok(false),
            Err(unknown) => Err(unknown),
        }
    }

    /// Advances to the newest certificate once its blocks are here. Returns claims for the joins
    /// it finalized.
    fn finalize(&mut self) -> Result<Vec<Claim>, Unknown> {
        let Some(finalization) = self.ahead.clone() else { return Ok(Vec::new()) };
        let tip = finalization.proposal.payload;
        self.seen = self.seen.max(self.block(tip)?.height);
        let (mut path, mut cursor) = (Vec::new(), tip);
        while cursor != self.finalized {
            path.push(cursor);
            cursor = match self.below(cursor) {
                Err(Unknown::Invalid) => {
                    self.ahead = None;
                    return Err(Unknown::Invalid); // Conflicts with a finalized block.
                }
                below => below?,
            };
        }
        self.ahead = None;
        if path.is_empty() {
            return Ok(Vec::new());
        }
        self.finalized = tip;
        self.round = Some(finalization.round());
        self.records.push(Record::Finalized(finalization.clone()));
        path.reverse();
        let mut claims = Vec::new();
        for (i, digest) in path.iter().enumerate() {
            let block = &self.blocks[digest];
            if block.state.is_some() && path.len() - i <= MAX_ITEMS {
                let headers = path[i..].iter().map(|d| self.blocks[d].header()).collect();
                self.proofs.insert(block.height, (headers, finalization.clone()));
                while self.proofs.len() > SNAPSHOTS {
                    self.proofs.pop_first();
                }
            }
            for join in &self.blocks[digest].joins {
                let request = join.request.id();
                let done = self.merger.with_history(self.chain, |h| h.settled(&request, u64::MAX));
                // A longer gap means this validator was offline. Others made the claim.
                if !done && path.len() - i <= MAX_ITEMS {
                    let block = self.blocks[digest].clone();
                    let headers = path[i + 1..].iter().map(|d| self.blocks[d].header()).collect();
                    let finalization = finalization.clone();
                    claims.push(Claim { request, block, headers, finalization });
                }
            }
        }
        Ok(claims)
    }

    /// Executes up to the last finalized block, and forgets what it makes obsolete.
    fn execute(&mut self) -> Result<Option<State>, Unknown> {
        if self.executed == self.finalized {
            return Ok(None);
        }
        let tip = self.finalized;
        let state = self.state(tip)?.clone();
        self.executed = tip;
        for (height, (headers, finalization)) in std::mem::take(&mut self.proofs) {
            let state = self.states.get(&headers[0].digest());
            if let Some(snapshot) = state.and_then(|s| Snapshot::new(s, headers, finalization)) {
                self.keep(height, snapshot);
            }
        }
        self.states.retain(|digest, s| *digest == tip || s.height > state.height);
        self.transfers.retain(|(from, nonce, _), _| *nonce >= state.nonce(from));
        self.merger.with_history(self.chain, |history| {
            self.requests.retain(|id, _| !history.settled(id, state.lane_height));
        });
        Ok(Some(state))
    }

    fn keep(&mut self, height: u64, snapshot: Snapshot) {
        self.snapshots.insert(height, snapshot);
        while self.snapshots.len() > SNAPSHOTS {
            self.snapshots.pop_first();
        }
    }

    /// Height of the last block that was executed.
    fn height(&self) -> u64 {
        self.states[&self.executed].height
    }

    /// Whether to replace the missing blocks by a state sync. A newer state then surely exists.
    fn far_behind(&self) -> bool {
        self.seen > self.height().saturating_add(2 * self.checkpoint)
    }

    /// Continues from a proven state, unless this validator is as far already. Returns what the
    /// lane needs to do the same.
    fn restore(&mut self, snapshot: Snapshot) -> Option<(Key, Bytes)> {
        let state = snapshot.state()?;
        if state.height <= self.height() {
            return None;
        }
        let digest = snapshot.manifest.block().digest();
        let round = snapshot.manifest.finalization.round();
        self.floor = (digest, state.height);
        self.seen = self.seen.max(state.height);
        // A finalized block above this one may be known, but not be executed.
        let known = self.blocks.get(&self.finalized).is_some_and(|b| b.height >= state.height);
        if !known {
            self.finalized = digest;
            self.round = self.round.max(Some(round));
        }
        self.ahead.take_if(|ahead| Some(ahead.round()) <= self.round);
        self.executed = digest;
        let next = Key { height: state.lane_height + 1, parent: state.lane_tip };
        let settled = state.settled.encode();
        self.requests.retain(|id, _| !state.settled.contains(id));
        self.transfers.retain(|(from, nonce, _), _| *nonce >= state.nonce(from));
        self.proofs.clear();
        self.keep(state.height, snapshot.clone());
        self.states = HashMap::from([(digest, state)]);
        self.records.push(Record::Snapshot(snapshot));
        Some((next, settled))
    }

    fn add_transfer(&mut self, transfer: Transfer) -> bool {
        let id = Sha256::hash(&[transfer.encode().as_ref()]);
        let key = (transfer.from.clone(), transfer.nonce, id);
        let old = self.states.get(&self.executed).is_some_and(|s| transfer.nonce < s.nonce(&key.0));
        let new = !old
            && transfer.asset == self.asset
            && !self.transfers.contains_key(&key)
            && self.transfers.len() < MAX_POOL
            && transfer.verify();
        if new {
            self.transfers.insert(key, transfer);
        }
        new
    }

    fn add_request(&mut self, request: Request) -> bool {
        let id = request.id();
        let new = !self.requests.contains_key(&id)
            && self.requests.len() < MAX_POOL
            && !self.merger.with_history(self.chain, |h| h.settled(&id, u64::MAX))
            && request.verify();
        if new {
            self.requests.insert(id, request);
        }
        new
    }
}

/// Runs a [`Base`] chain's blocks and accounts on one validator.
pub struct Actor<E> {
    context: E,
    config: Config,
    merger: Merger,
    lane: Lane,
    mailbox: mailbox::Receiver<Message>,
    finalized: Arc<Mutex<State>>,
    synced: Arc<AtomicU64>,
}

impl<E: Clock + Spawner + Metrics + Storage> Actor<E> {
    /// Creates an actor and the handle that feeds it.
    pub fn new(context: E, config: Config, merger: Merger, lane: Lane) -> (Self, Base) {
        let (sender, mailbox) = mailbox::new(context.child("mailbox"), config.mailbox_size);
        let state = State::new(config.balances.clone());
        let finalized = Arc::new(Mutex::new(state));
        let synced = Arc::new(AtomicU64::new(0));
        let base = Base { sender, finalized: finalized.clone(), synced: synced.clone() };
        (Self { context, config, merger, lane, mailbox, finalized, synced }, base)
    }

    /// Replays the log and starts serving consensus.
    pub fn start(
        self,
        network: (impl Sender<Name = PublicKey>, impl Receiver<Name = PublicKey>),
    ) -> Handle<()> {
        let Self { context, config, merger, lane, mailbox, finalized, synced } = self;
        context.spawn(move |context| async move {
            let log = context.child("log");
            let actor = Self { context: log, config, merger, lane, mailbox, finalized, synced };
            if let Err(error) = actor.run(context, network).await {
                error!(%error, "chain stopped");
            }
        })
    }

    async fn run(
        mut self,
        context: E,
        (mut sender, mut receiver): (
            impl Sender<Name = PublicKey>,
            impl Receiver<Name = PublicKey>,
        ),
    ) -> Result<(), JournalError> {
        const BUFFER: NonZeroUsize = NonZeroUsize::new(1 << 16).unwrap();
        let mut journal = variable::Journal::<_, Record>::init(
            self.context,
            variable::Config {
                partition: self.config.partition,
                items_per_section: const { NonZeroU64::new(4096).unwrap() },
                compression: None,
                codec_config: (),
                page_cache: self.config.page_cache,
                write_buffer: BUFFER,
                replay_buffer: BUFFER,
            },
        )
        .await?;
        let mut ledger = Ledger::new(
            self.config.chain,
            self.config.balances,
            self.merger,
            self.config.checkpoint,
        );
        {
            let stream = journal.replay(0..journal.size(), BUFFER, ReadOptions::default()).await?;
            pin_mut!(stream);
            while let Some(batch) = stream.next().await {
                for record in batch?.items {
                    match record {
                        Record::Block(block) => {
                            ledger.blocks.insert(block.digest(), block);
                        }
                        Record::Finalized(finalization) => {
                            ledger.ahead = Some(finalization);
                            // Claims the lane may not have seen before the restart.
                            for claim in ledger.finalize().expect("blocks are logged first") {
                                let _ = self.lane.submit(claim.encode());
                            }
                        }
                        Record::Snapshot(snapshot) => {
                            // The lane may not have heard of it before the restart.
                            if let Some((next, settled)) = ledger.restore(snapshot) {
                                let _ = self.lane.skip(ledger.chain, next, settled);
                            }
                        }
                    }
                }
            }
        }
        ledger.records.clear();

        let mut proposals: Vec<Proposal> = Vec::new();
        let mut checks: Vec<Check> = Vec::new();
        let mut wanted: HashSet<Digest> = HashSet::new();
        let mut sync = Sync::new(ledger.asset);
        let mut skip = None;
        // Since when this validator has been far behind, and since when it made no progress.
        let mut behind: Option<SystemTime> = None;
        let mut stuck: Option<(SystemTime, u64)> = None;
        let mut retry = context.current() + RETRY;
        let mut regossip = context.current() + REGOSSIP;
        loop {
            // Make whatever progress the last event allowed.
            let now = context.current();
            if now >= retry {
                retry = now + RETRY;
                wanted.clear(); // Ask again.
            }
            behind = ledger.far_behind().then(|| behind.unwrap_or(now));
            // Do not fetch blocks that a state sync is about to replace.
            let replaced = behind.is_some_and(|since| now < since + STUCK);
            let mut missing = HashSet::new();
            let mut waiting = false;
            let mut note = |unknown: Unknown| {
                waiting = true;
                match unknown {
                    Unknown::Missing(_) if replaced => {}
                    Unknown::Missing(digest) => {
                        missing.insert(digest);
                    }
                    Unknown::Lane => {}
                    Unknown::Invalid => error!("finalized block is invalid"),
                }
            };
            let claims = ledger.finalize().unwrap_or_else(|unknown| {
                note(unknown);
                Vec::new()
            });
            match ledger.execute() {
                Ok(Some(state)) => {
                    self.synced.store(ledger.floor.1, Ordering::Relaxed);
                    *self.finalized.lock().expect("no panics while held") = state;
                }
                Ok(None) => {}
                Err(unknown) => note(unknown),
            }
            let mut checked = Vec::new();
            for check in std::mem::take(&mut checks).into_iter().filter(|c| !c.response.is_closed())
            {
                match ledger.check(check.parent, check.block) {
                    Ok(valid) => checked.push((check.response, valid)),
                    Err(unknown) => {
                        note(unknown);
                        checks.push(check);
                    }
                }
            }
            let mut built = Vec::new();
            for proposal in std::mem::take(&mut proposals) {
                if proposal.response.is_closed() {
                    continue;
                }
                if proposal.ready > now {
                    proposals.push(proposal);
                    continue;
                }
                match ledger.build(proposal.parent) {
                    Ok(digest) => built.push((proposal.response, digest)),
                    Err(Unknown::Invalid) => {}
                    Err(unknown) => {
                        note(unknown);
                        proposals.push(proposal);
                    }
                }
            }

            let height = ledger.height();
            stuck = match stuck {
                _ if ledger.executed == ledger.finalized && ledger.ahead.is_none() => None,
                Some((since, at)) if at == height => Some((since, at)),
                _ => Some((now, height)),
            };
            let asks = if behind.is_some() || stuck.is_some_and(|(since, _)| now >= since + STUCK) {
                waiting = true;
                sync.step(height, now)
            } else {
                sync.stop();
                Vec::new()
            };

            // A vote promises that this validator can produce the block later.
            let records = std::mem::take(&mut ledger.records);
            if !records.is_empty() {
                for record in &records {
                    (journal, _) = journal.append(record).await?;
                }
                journal = journal.commit().await?;
            }
            // Only now, so that a restart finds the state that the lane continues from.
            if let Some((next, settled)) = skip.take() {
                let _ = self.lane.skip(ledger.chain, next, settled);
            }
            for ask in asks {
                let (to, packet) = match ask {
                    Ask::Offers(height) => (Recipients::All, Packet::WantState(height)),
                    Ask::Chunk(peer, state, index) => {
                        (Recipients::One(peer), Packet::WantChunk(state, index))
                    }
                };
                let _ = sender.send(to, packet.encode(), true);
            }
            for claim in claims {
                let request = claim.request;
                info!(chain = ?ledger.chain, ?request, "joined a merge");
                let _ = self.lane.submit(claim.encode());
            }
            for (response, valid) in checked {
                let _ = response.send(valid);
            }
            for (response, digest) in built {
                let _ = response.send(digest);
            }
            for digest in missing.difference(&wanted) {
                let _ = sender.send(Recipients::All, Packet::Want(*digest).encode(), true);
            }
            wanted = missing;

            let ready = proposals.iter().map(|p| p.ready).filter(|ready| *ready > now);
            let wake = ready.chain(waiting.then_some(retry)).fold(regossip, SystemTime::min);
            select! {
                _ = context.sleep_until(wake) => {
                    if context.current() >= regossip {
                        regossip = context.current() + REGOSSIP;
                        let transfers = ledger.transfers.values().take(64).cloned();
                        let requests = ledger.requests.values().take(64).cloned();
                        for packet in transfers.map(Packet::Transfer)
                            .chain(requests.map(Packet::Request))
                        {
                            let _ = sender.send(Recipients::All, packet.encode(), false);
                        }
                    }
                },
                message = self.mailbox.recv() => {
                    let Some(message) = message else { return Ok(()) };
                    match message {
                        Message::Propose { parent, response } => {
                            let ready = context.current() + self.config.block_time;
                            proposals.push(Proposal { parent, ready, response });
                        }
                        Message::Verify { parent, block, response } => {
                            checks.push(Check { parent, block, response });
                        }
                        Message::Broadcast(digest) => {
                            if let Some(block) = ledger.blocks.get(&digest) {
                                let packet = Packet::Blocks(vec![block.clone()]);
                                let _ = sender.send(Recipients::All, packet.encode(), true);
                            }
                        }
                        Message::Finalized(finalization) => {
                            let newest = ledger.ahead.as_ref().map(|f| f.round()).max(ledger.round);
                            if Some(finalization.round()) > newest {
                                ledger.ahead = Some(finalization);
                            }
                        }
                        Message::Transfer(transfer) => {
                            if ledger.add_transfer(transfer.clone()) {
                                let packet = Packet::Transfer(transfer).encode();
                                let _ = sender.send(Recipients::All, packet, false);
                            }
                        }
                        Message::Request(request) => {
                            if ledger.add_request(request.clone()) {
                                let packet = Packet::Request(request).encode();
                                let _ = sender.send(Recipients::All, packet, false);
                            }
                        }
                    }
                },
                packet = receiver.recv() => {
                    let Ok((peer, bytes)) = packet else { return Ok(()) };
                    match Packet::decode_cfg(bytes, &()) {
                        Ok(Packet::Blocks(blocks)) => {
                            // A reply holds the wanted block and then its ancestors.
                            let mut next = None;
                            for block in blocks {
                                let digest = block.digest();
                                let expected = wanted.contains(&digest) || next == Some(digest);
                                next = expected.then_some(block.parent);
                                ledger.arrived(block, expected);
                            }
                        }
                        Ok(Packet::Want(digest)) => {
                            let blocks = ledger.ancestry(digest);
                            if !blocks.is_empty() {
                                let packet = Packet::Blocks(blocks).encode();
                                let _ = sender.send(Recipients::One(peer), packet, true);
                            }
                        }
                        Ok(Packet::Transfer(transfer)) => {
                            ledger.add_transfer(transfer);
                        }
                        Ok(Packet::Request(request)) => {
                            ledger.add_request(request);
                        }
                        Ok(Packet::WantState(height)) => {
                            if let Some((newest, snapshot)) = ledger.snapshots.last_key_value()
                                && *newest > height
                            {
                                let packet = Packet::State(snapshot.manifest.clone()).encode();
                                let _ = sender.send(Recipients::One(peer), packet, true);
                            }
                        }
                        Ok(Packet::State(manifest)) => {
                            sync.offer(&peer, manifest, |f| ledger.merger.certified(ledger.chain, f));
                        }
                        Ok(Packet::WantChunk(state, index)) => {
                            let mut snapshots = ledger.snapshots.values();
                            let snapshot =
                                snapshots.find(|s| s.manifest.block().state == Some(state));
                            if let Some(chunk) = snapshot.and_then(|s| s.chunk(index)) {
                                let packet = Packet::Chunk(state, index, chunk).encode();
                                let _ = sender.send(Recipients::One(peer), packet, true);
                            }
                        }
                        Ok(Packet::Chunk(state, index, chunk)) => {
                            let done = sync.chunk(state, index, chunk, context.current());
                            if let Some(snapshot) = done {
                                let height = snapshot.manifest.block().height;
                                info!(chain = ?ledger.chain, height, "synced the state");
                                skip = ledger.restore(snapshot);
                            }
                        }
                        Err(error) => debug!(?peer, %error, "undecodable packet"),
                    }
                },
            }
        }
    }
}

impl Ledger {
    /// A block and its closest ancestors, as many as fit in one message.
    fn ancestry(&self, mut digest: Digest) -> Vec<Block> {
        let (mut blocks, mut size) = (Vec::new(), 16);
        while let Some(block) = self.blocks.get(&digest) {
            size += block.encode_size();
            if blocks.len() == FETCH_BLOCKS || size > MAX_MESSAGE {
                break;
            }
            digest = block.parent;
            blocks.push(block.clone());
        }
        blocks
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::merger::{
        Host,
        tests::{certify, claim, request, schemes},
    };
    use crate::tx::Merge;
    use chimera_lane::{Application as _, Decided, block_digest};
    use commonware_cryptography::{Signer as _, ed25519::PrivateKey};

    const CHECKPOINT: u64 = 4;

    fn ledger() -> Ledger {
        let host = Host {
            now: Box::new(|| SystemTime::UNIX_EPOCH),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        let merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
        let balances = BTreeMap::from([(PrivateKey::from_seed(1).public_key(), 5)]);
        Ledger::new(Chain::A, balances, merger, CHECKPOINT)
    }

    /// Extends the chain by `n` finalized blocks.
    fn extend(ledger: &mut Ledger, n: u64) {
        for _ in 0..n {
            let block = ledger.build(ledger.finalized).unwrap();
            let certificate = certify(&ledger.blocks[&block], &schemes(Asset::A)[..3]);
            ledger.ahead = Some(certificate);
            ledger.finalize().unwrap();
            ledger.execute().unwrap();
        }
    }

    #[test]
    fn blocks_commit_to_the_state_at_checkpoints() {
        let mut ledger = ledger();
        for height in 1..=2 * CHECKPOINT {
            let parent = ledger.finalized;
            let digest = ledger.build(parent).unwrap();
            let good = ledger.blocks[&digest].clone();
            assert_eq!(good.height, height);
            assert_eq!(good.state.is_some(), height % CHECKPOINT == 0);
            let wrong = Some(Sha256::hash(&[b"other state"]));
            let missing = good.state.map_or(wrong, |_| None);
            for bad in [
                Block { state: wrong, ..good.clone() },
                Block { state: missing, ..good.clone() },
                Block { height: height + 1, ..good.clone() },
                Block { height: height - 1, ..good.clone() },
            ] {
                let digest = bad.digest();
                ledger.arrived(bad, true);
                assert_eq!(ledger.check(parent, digest), Ok(false), "height {height}");
            }
            assert_eq!(ledger.check(parent, digest), Ok(true));
            extend(&mut ledger, 1);
        }
        assert_eq!(ledger.snapshots.keys().copied().collect::<Vec<_>>(), [4, 8]);
    }

    #[test]
    fn a_chain_continues_from_a_snapshot() {
        let (mut old, mut new) = (ledger(), ledger());
        // A merged block that aborts a request.
        let request = request(0);
        let abort = |key: Key| {
            let payload = Merge::Abort(claim(Asset::A, &request)).encode();
            let digest = block_digest(&key, &payload);
            Decided { chain: Chain::A, key, digest, payload, partner_bound: true }
        };
        let first = Key { height: 1, parent: Sha256::hash(&[b"lane"]) };
        old.merger.decided(abort(first));
        extend(&mut old, 9);
        let fork = new.build(genesis(Chain::A)).unwrap();
        let snapshot = old.snapshots[&8].clone();
        let (next, settled) = new.restore(snapshot.clone()).unwrap();
        assert_eq!((next.height, new.height(), new.floor.1), (2, 8, 8));
        new.merger.restore(Chain::A, &next, settled);
        // Both know that the request is settled, so doing it again has no effect.
        for ledger in [&mut old, &mut new] {
            ledger.merger.decided(abort(next));
            let history = ledger.merger.history(Chain::A);
            assert!(history.height == 2 && !history.resolutions.contains_key(&2));
            assert!(history.settled(&request.id(), 1));
        }
        assert!(new.restore(snapshot).is_none(), "not ahead of it any more");
        assert_eq!(new.check(genesis(Chain::A), fork), Ok(false), "forks off below");
        // It executes what the others built on top, and can serve the state itself.
        let tip = old.blocks[&old.finalized].clone();
        new.arrived(tip.clone(), true);
        assert_eq!(new.check(tip.parent, tip.digest()), Ok(true));
        new.ahead = Some(certify(&tip, &schemes(Asset::A)[..3]));
        new.finalize().unwrap();
        assert_eq!(new.execute().unwrap(), old.states.get(&old.finalized).cloned());
        assert_eq!(new.snapshots[&8], old.snapshots[&8]);
    }
}
