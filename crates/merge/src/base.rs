//! A base chain: accounts ordered by the chain's own Simplex consensus.
//!
//! Simplex agrees on block digests. [`Actor`] moves the blocks behind them between validators,
//! makes them durable before voting for them, executes them, and turns finalized joins into
//! claims for the lane.
use crate::{
    calls::Budget,
    eth::{Past, Pool, Transaction},
    evm::{BLOCK_GAS, Evm},
    merger::{MAX_PAYLOAD, Merger, fits},
    rollup::Feed,
    state::{Refusal, State},
    sync::{Ask, Manifest, Snapshot, Sync},
    tx::{
        Asset, Block, Claim, Exit, Header, Item, MAX_ITEMS, MAX_VALIDATORS, Mark, Rank, Report,
        Request, Scheme, Transfer, UserId, lane_tip, record,
    },
};
use bytes::{BufMut, Bytes};
use chimera_lane::keys::Name;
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
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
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
    cmp::Reverse,
    collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque},
    num::{NonZeroU64, NonZeroUsize},
    ops::Bound,
    slice,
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
const MAX_BODY: usize = MAX_PAYLOAD / 3;
/// Part of that which payments and single-chain programs leave to waiting programs for both chains, if
/// a join is due. It is the same on both chains, so that they have room for the same programs.
pub(crate) const JOIN_BODY: usize = MAX_BODY / 4 * 3;
/// Ancestors sent along with a requested block, to speed up catching up.
const FETCH_BLOCKS: usize = 64;
/// Blocks kept that arrived before consensus mentioned them.
const EARLY_BLOCKS: usize = 256;
/// Payments, and requests, that can wait for a block.
const MAX_POOL: usize = 4096;
/// Most waiting payments of one account.
const MAX_QUEUE: usize = 64;
/// How far a block's time may be ahead of the local clock before a validator votes for it, in
/// milliseconds.
const MAX_AHEAD: u64 = 2000;
/// How often to ask again for missing blocks, and to look for lane progress.
const RETRY: Duration = Duration::from_millis(200);
/// How often to send waiting transactions again, since peers may have been offline.
const REGOSSIP: Duration = Duration::from_secs(3);
/// How long a validator may make no progress, or wait for a state sync to replace the blocks it
/// misses, before it tries the other way as well.
const STUCK: Duration = Duration::from_secs(5);
/// States kept for others. A download takes a while, and a new state should not cut it off.
const SNAPSHOTS: usize = 2;
/// Merged blocks whose effect is remembered after it is part of a saved state, for users who ask.
const RESULTS: u64 = 100;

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
    Ethereum(Transaction),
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
            Self::Ethereum(tx) => {
                8u8.write(buf);
                tx.write(buf);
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
            Self::Ethereum(tx) => tx.encode_size(),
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
            8 => Ok(Self::Ethereum(Transaction::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

record!(
    /// Where the chain continues after a restart, instead of its first block.
    Saved {
        /// Height of the last state sync, or zero.
        synced: u64 = (),
        /// The state.
        snapshot: Snapshot = (),
        /// Joins that were not settled yet. The blocks that prove them may be gone, and if every
        /// validator forgot them, their accounts would stay locked.
        claims: Vec<Claim> = (RangeCfg::from(..), ()),
        /// Merged blocks that the partner may not have applied, each after what it builds on.
        owed: Vec<(u64, (Digest, Bytes))> = (RangeCfg::from(..), ((), ((), RangeCfg::from(..)))),
    }
);

/// An entry of the chain's log.
#[allow(clippy::large_enum_variant)] // Short-lived.
enum Record {
    /// A block this validator may have voted for, or needs to execute.
    Block(Block),
    /// The chain finalized a block. It and its ancestors are earlier in the log, down to the
    /// first block or to the last saved state.
    Finalized(Finalization<Scheme, Digest>),
    /// A state that makes the blocks up to it unnecessary.
    Saved(Saved),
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
            Self::Saved(saved) => {
                2u8.write(buf);
                saved.write(buf);
            }
        }
    }
}

impl EncodeSize for Record {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Block(block) => block.encode_size(),
            Self::Finalized(finalization) => finalization.encode_size(),
            Self::Saved(saved) => saved.encode_size(),
        }
    }
}

impl Read for Record {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Block(Block::read(buf)?)),
            1 => Ok(Self::Finalized(Finalization::read_cfg(buf, &MAX_VALIDATORS)?)),
            2 => Ok(Self::Saved(Saved::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

#[allow(clippy::large_enum_variant)] // Short-lived.
enum Message {
    Propose {
        parent: Digest,
        response: oneshot::Sender<Digest>,
    },
    Verify {
        parent: Digest,
        block: Digest,
        response: oneshot::Sender<bool>,
    },
    Broadcast(Digest),
    Finalized(Finalization<Scheme, Digest>),
    Transfer(Transfer),
    Request(Request),
    /// Is in the pool already.
    Ethereum(Transaction),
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
    finalized: Arc<Mutex<Arc<State>>>,
    synced: Arc<AtomicU64>,
    pool: Arc<Mutex<Pool>>,
    past: Arc<Mutex<Past>>,
    feed: Arc<Mutex<Option<Feed>>>,
}

impl Base {
    /// The blocks that this validator saw finalized since the last call, for whoever brings them to an L1. The
    /// first call has to come before the first block, or else some are missing. So they are after a
    /// restart or a state sync.
    pub fn feed(&self) -> Feed {
        self.feed.lock().expect("no panics while held").replace(Feed::default()).unwrap_or_default()
    }

    /// Accounts after the last finalized block that this validator has executed.
    pub fn finalized(&self) -> Arc<State> {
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

    /// Queues a merge request, or a program for this chain alone, and passes it on to the chain's
    /// validators.
    pub fn request(&self, request: Request) {
        let _ = self.sender.enqueue(Message::Request(request));
    }

    /// Queues a transaction that a wallet signed, and passes it on to the chain's validators. Says why if it
    /// cannot run. That can take as long as running it.
    pub fn ethereum(&self, tx: Transaction) -> Result<Digest, &'static str> {
        let state = self.finalized();
        self.pool.lock().expect("no panics while held").add(&state, tx.clone())?;
        let (hash, nonce) = (tx.hash, tx.nonce);
        let from = tx.sender().expect("the pool checked it");
        let evm = state.evm.as_ref().expect("the pool checked it");
        if !evm.can_run(&tx.call(from), state.height, state.time) {
            self.pool.lock().expect("no panics while held").remove(from, nonce, &hash);
            return Err("intrinsic gas too low, or not allowed");
        }
        let _ = self.sender.enqueue(Message::Ethereum(tx));
        Ok(hash)
    }

    /// Reads the wallets' transactions that wait.
    pub fn with_pool<T>(&self, read: impl FnOnce(&Pool) -> T) -> T {
        read(&self.pool.lock().expect("no panics while held"))
    }

    /// Reads the recent blocks of a chain with an EVM.
    pub fn with_past<T>(&self, read: impl FnOnce(&Past) -> T) -> T {
        read(&self.past.lock().expect("no panics while held"))
    }
}

impl Automaton for Base {
    type Context = Context<Digest, Name>;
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
    type Name = Name;
    type Plan = Plan<Name>;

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
    /// The state before the first block.
    pub genesis: State,
    /// Shortest time between this validator starting a proposal and offering it. Paces the chain.
    pub block_time: Duration,
    /// Blocks from one state commitment to the next.
    pub checkpoint: u64,
    /// See [`Setup::max_open`](crate::validator::Setup::max_open).
    pub max_open: u64,
    /// Storage partition, unique per chain and validator.
    pub partition: String,
    /// Entries per file of the log. Old entries are removed in whole files.
    pub section: NonZeroU64,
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
    /// The block is from the future, going by the local clock.
    Early,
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

/// How a block of a rollup relates to what the L1 decided. For other chains, nothing is open.
#[derive(Default)]
struct Standing {
    /// The blocks below those that applied a merge which the L1 did not decide, or decided otherwise, newest first.
    open: Vec<Digest>,
    /// The one among them from which the rollup has to go on, because the L1 decided otherwise.
    undo: Option<Digest>,
    /// How many blocks there are after the last in `open`. None of them can be dropped yet.
    blocks: u64,
}

/// The chain's blocks and accounts, without input or output.
struct Ledger {
    asset: Asset,
    chain: Chain,
    /// Whether an L1 decides about merges. Then the chain may have to give up finalized blocks. That takes a block
    /// which builds on an earlier one than the last, as far as accounts go, and which settles the merge as the L1
    /// decided. For consensus, it still comes after the last one.
    rollup: bool,
    merger: Merger,
    blocks: HashMap<Digest, Block>,
    /// Blocks no one asked for yet, oldest first.
    early: VecDeque<(Digest, Block)>,
    states: HashMap<Digest, State>,
    /// The state after `executed`, for others.
    published: Arc<Mutex<Arc<State>>>,
    /// Last finalized block whose ancestors are all here.
    finalized: Digest,
    /// Round in which it was finalized.
    round: Option<Round>,
    /// Newest certificate whose blocks are not all here.
    ahead: Option<Finalization<Scheme, Digest>>,
    /// Last finalized block that was executed.
    executed: Digest,
    /// The first block, or the one whose state was saved last. It is finalized, and never given up.
    floor: (Digest, u64),
    /// The last merged block that it applied.
    floor_lane: (u64, Digest),
    /// Height of the last state sync, or zero.
    synced: u64,
    /// Largest height known to be finalized.
    seen: u64,
    checkpoint: u64,
    /// How many blocks may build on a merge that the L1 has not decided.
    max_open: u64,
    /// Proofs for finalized states that were not executed yet, by height.
    proofs: BTreeMap<u64, (Vec<Header>, Finalization<Scheme, Digest>)>,
    /// Newest finalized states, by height.
    snapshots: BTreeMap<u64, Snapshot>,
    /// Payments by payer, nonce and digest. One that cannot succeed must not block a corrected
    /// one with the same nonce.
    transfers: BTreeMap<(UserId, u64, Digest), Transfer>,
    requests: BTreeMap<Digest, Request>,
    /// Wallets' transactions, shared with [`Base`].
    pool: Arc<Mutex<Pool>>,
    /// Recent blocks, shared with [`Base`].
    past: Arc<Mutex<Past>>,
    /// Finalized blocks, if someone takes them.
    feed: Arc<Mutex<Option<Feed>>>,
    /// Blocks that the chain gave up, oldest first, until what users sent waits for a block again.
    undone: Vec<Block>,
    /// Claims for this chain's finalized joins, by request, until they are settled.
    claims: BTreeMap<u64, Claim>,
    /// Entries to append to the log.
    records: Vec<Record>,
    /// Where the log has each of `blocks`.
    positions: HashMap<Digest, u64>,
    /// Where the log has the last saved state.
    saved: Option<u64>,
    /// Bytes added to the log since then.
    grown: usize,
    /// Where the lane may start, to be passed on once the saved state is durable.
    lane: Option<(Key, Bytes)>,
    /// Where the lane has to continue, because the chain settled a merge without it.
    realign: Option<(Key, Bytes)>,
    /// Certificate for the last finalized block.
    certificate: Option<Finalization<Scheme, Digest>>,
    /// What the partner should hear about this chain.
    report: Option<Mark>,
    /// How far the chain was in the last one.
    reported: Option<(u64, bool)>,
}

impl Ledger {
    fn new(chain: Chain, start: State, merger: Merger, checkpoint: u64) -> Self {
        let genesis = genesis(chain);
        let published = Arc::new(Mutex::new(Arc::new(start.clone())));
        Self {
            published,
            rollup: start.rollup,
            floor_lane: (start.lane_height, start.lane_tip),
            asset: chain.into(),
            chain,
            merger,
            blocks: HashMap::new(),
            early: VecDeque::new(),
            states: HashMap::from([(genesis, start)]),
            finalized: genesis,
            round: None,
            ahead: None,
            executed: genesis,
            floor: (genesis, 0),
            synced: 0,
            seen: 0,
            checkpoint,
            max_open: u64::MAX,
            proofs: BTreeMap::new(),
            snapshots: BTreeMap::new(),
            transfers: BTreeMap::new(),
            requests: BTreeMap::new(),
            pool: Arc::default(),
            past: Arc::default(),
            feed: Arc::default(),
            undone: Vec::new(),
            claims: BTreeMap::new(),
            records: Vec::new(),
            positions: HashMap::new(),
            saved: None,
            grown: 0,
            lane: None,
            realign: None,
            certificate: None,
            report: None,
            reported: None,
        }
    }

    /// Notes that a record is at this position of the log.
    fn logged(&mut self, record: &Record, position: u64) {
        self.grown += record.encode_size();
        match record {
            Record::Block(block) => {
                let digest = block.digest();
                if self.blocks.contains_key(&digest) {
                    self.positions.insert(digest, position);
                }
            }
            Record::Finalized(_) => {}
            Record::Saved(_) => {
                self.saved = Some(position);
                self.grown = 0;
            }
        }
    }

    /// Takes in a record from the log after a restart.
    fn replay(&mut self, record: Record, position: u64) {
        if let Record::Block(block) = &record {
            self.blocks.insert(block.digest(), block.clone());
        }
        self.logged(&record, position);
        match record {
            Record::Block(_) => {}
            Record::Finalized(finalization) => {
                self.ahead = Some(finalization);
                // Blocks are logged first, so if some are missing, a saved state that replaces
                // them follows.
                let _ = self.finalize();
            }
            Record::Saved(saved) => {
                self.claims.extend(saved.claims.into_iter().map(|claim| (claim.seq, claim)));
                self.merger.owe(self.chain, saved.owed);
                if self.restore(saved.snapshot) {
                    self.synced = saved.synced;
                }
            }
        }
        self.records.clear();
    }

    /// The first position in the log that is still needed.
    fn needed(&self) -> u64 {
        let blocks = self.positions.values().copied().min().unwrap_or(u64::MAX);
        self.saved.map_or(0, |saved| saved.min(blocks))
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

    /// The number and digest of the last merged block that a block applied.
    fn lane_at(&mut self, digest: Digest) -> Result<(u64, Digest), Unknown> {
        if digest == self.floor.0 {
            return Ok(self.floor_lane);
        }
        self.block(digest).map(|block| (block.lane_height, block.lane_tip))
    }

    /// Compares a block and those below it with what the L1 decided. The L1 decides in order.
    fn standing(&mut self, mut digest: Digest) -> Result<Standing, Unknown> {
        let mut standing = Standing::default();
        let mut above = 0;
        while self.rollup && digest != self.floor.0 {
            above += 1;
            let parent = self.below(digest)?;
            let (height, tip) = self.lane_at(digest)?;
            if height > self.lane_at(parent)?.0 {
                match self.merger.l1_tip(height) {
                    // Each merged block commits to those before it.
                    Some(decided) if decided == tip => break,
                    Some(_) => standing.undo = Some(parent),
                    None => {}
                }
                standing.open.push(parent);
                standing.blocks = above;
            }
            digest = parent;
        }
        Ok(standing)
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
            if block.exit.as_ref().is_some_and(|exit| !self.merger.proves(self.chain, exit)) {
                return Err(Unknown::Invalid);
            }
            if let Some(Exit::Settled(merge)) = &block.exit {
                // The L1 may just not have told this validator yet.
                let decision = self.merger.decision(state.lane_height, state.lane_tip);
                if decision.ok_or(Unknown::Lane)? != merge.encode() {
                    return Err(Unknown::Invalid);
                }
            }
            let state = self.merger.with_history(self.chain, |history| {
                if !state.has_lane(history, block) {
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

    /// Known requests, best bid first.
    fn ranked(&self) -> Vec<(Rank, &Request)> {
        let mut requests: Vec<_> = self.requests.values().map(|r| (r.rank(), r)).collect();
        requests.sort_unstable_by_key(|(rank, _)| *rank);
        requests
    }

    /// Makes the next block after this one, or instead of it and some below, if the L1 decided otherwise.
    fn build(&mut self, last: Digest) -> Result<Digest, Unknown> {
        let parent = self.standing(last)?.undo.unwrap_or(last);
        let blocks = self.standing(parent)?.blocks;
        if blocks >= self.max_open {
            return Err(Unknown::Lane);
        }
        let joins = self.joins_after(blocks);
        let mut state = self.state(parent)?.clone();
        let (asset, transfers, requests) = (self.asset, &self.transfers, self.ranked());
        let time = self.merger.now().max(state.time);
        let waiting = self.pool.lock().expect("no panics while held").clone();
        let mut useless = Vec::new();
        let exit = self.merger.exit(self.chain, &state, time);
        let block = self.merger.with_partner(self.chain, |history, partner, lead| {
            // The chain may have settled a merge without the lane, which then has to catch up.
            let lane =
                exit.is_none() && !state.yielded && (state.height == 0 || history.follows(&state));
            let next = if state.rollup { state.lane_height + 1 } else { u64::MAX };
            let height = if lane { history.height.min(next) } else { state.lane_height };
            if !state.settle(asset, history, height)
                || exit.as_ref().is_some_and(|exit| !state.exit(asset, exit, time))
            {
                return Err(Unknown::Lane);
            }
            state.begin(asset, time);
            // Only programs that both chains join can run. So follow the partner if it joined already.
            // Else begin with those that only one chain joined before, the most often missed first.
            let idle = state.idle(asset) && exit.is_none() && joins;
            let missed = history.missed();
            let urgency = |request: &&Request| {
                let rank = request.rank();
                (Reverse(missed.get(&rank.2).map_or(0, |missed| missed.times)), rank)
            };
            let mut theirs: Vec<_> =
                partner.iter().flat_map(|join| &join.programs).map(|p| &p.request).collect();
            // Do not start what the partner cannot answer.
            let lead = lead || partner.is_some();
            let retries = missed.values().filter(|missed| lead && history.retry(missed, time));
            let mut ours: Vec<_> = retries.map(|missed| &*missed.request).collect();
            theirs.sort_by_cached_key(urgency);
            ours.sort_by_cached_key(urgency);
            // The partner may answer in the next period, so only start what bids enough for this one.
            // And only what the partner accepts, or else it costs the program one of its tries.
            let known = requests.iter().filter(|(rank, _)| !missed.contains_key(&rank.2));
            ours.extend(known.map(|(_, request)| *request).filter(|request| {
                lead && request.local().is_none()
                    && state.asks_for(asset, request)
                    && history.enough(asset.other(), request, time)
            }));
            // Keep room for them.
            let (mut reserved, mut count) = (0, 0);
            let mut budget = Budget::default();
            for request in if theirs.is_empty() { &ours } else { &theirs } {
                if !idle || count == MAX_ITEMS || reserved == JOIN_BODY {
                    break;
                }
                if state.ready(asset, request) && budget.add(request) {
                    reserved = JOIN_BODY.min(reserved + request.room());
                    count += 1;
                }
            }
            // Decide on the size first, because applying a transaction changes `state`.
            let mut size = 0;
            let mut fits = |bytes: usize, limit: usize| {
                let fits = size + bytes <= limit;
                size += if fits { bytes } else { 0 };
                fits
            };
            // The best fee first, but each payer's payments in order.
            let mut heads = BinaryHeap::new();
            let mut last = None;
            for (key, t) in transfers {
                if last.replace(key.0) != Some(key.0) {
                    heads.push((t.fee, Reverse(*key)));
                }
            }
            let mut chosen = Vec::new();
            while chosen.len() < MAX_ITEMS
                && let Some((_, Reverse(key))) = heads.pop()
            {
                let t = &transfers[&key];
                if state.expects(asset, t)
                    && fits(t.encode_size(), MAX_BODY - reserved)
                    && state.transfer(asset, t)
                {
                    chosen.push(t.clone());
                }
                let next = transfers.range((Bound::Excluded(key), Bound::Unbounded)).next();
                if let Some((after, t)) = next.filter(|(after, _)| after.0 == key.0) {
                    heads.push((t.fee, Reverse(*after)));
                }
            }
            let transfers = chosen;
            // Between two joins, programs for this chain alone go first. So no merge can keep an
            // oracle from changing its price for long.
            let mut calls = Vec::new();
            // Transactions that turn out to need something locked take time, but nobody pays for it.
            let mut tries = 2 * BLOCK_GAS;
            for (_, request) in requests.iter().filter(|(_, r)| r.local().is_some()) {
                let gas = request.evm().map_or(0, |call| call.gas);
                if calls.len() < MAX_ITEMS
                    && gas <= tries
                    && state.preview(asset, request).is_ok()
                    && fits(request.encode_size(), MAX_BODY - reserved)
                {
                    tries -= gas;
                    if state.call(asset, request) {
                        calls.push((*request).clone());
                    }
                }
            }
            // The best price first, but each wallet's transactions in order. Programs come first, because
            // a wallet's transactions may be free.
            let mut ethereum = Vec::new();
            if let Some(evm) = &state.evm {
                let asks = evm.rules.gas_price;
                let next = |from, nonce| {
                    let tx = waiting.get(from, nonce)?;
                    Some((tx.price(asks)?, Reverse((from, nonce))))
                };
                let wallets = waiting.wallets().into_iter();
                let mut heads: BinaryHeap<_> =
                    wallets.filter_map(|from| next(from, evm.nonce(&from))).collect();
                while ethereum.len() < MAX_ITEMS
                    && let Some((_, Reverse((from, nonce)))) = heads.pop()
                {
                    let tx = waiting.get(from, nonce).expect("it was there");
                    if tx.gas > tries || !fits(tx.encode_size(), MAX_BODY - reserved) {
                        continue;
                    }
                    tries -= tx.gas;
                    match state.ethereum(tx) {
                        Ok(()) => {
                            ethereum.push(Transaction::clone(tx));
                            heads.extend(next(from, nonce + 1));
                        }
                        Err(Refusal::Failed) => useless.push((from, nonce, tx.hash)),
                        Err(_) => {}
                    }
                }
            }
            let (mut programs, mut budget) = (Vec::new(), Budget::default());
            if idle {
                // The programs run and pay in the order of their bids, whatever order they are picked
                // in. So pick them first, and then start over.
                let before = (!missed.is_empty()).then(|| state.clone());
                for candidates in [theirs, ours] {
                    for request in candidates {
                        if programs.len() < MAX_ITEMS
                            && state.ready(asset, request)
                            && budget.has_room(request)
                            && fits(request.room(), MAX_BODY)
                            && budget.add(request)
                        {
                            programs.extend(state.admit(asset, request));
                        }
                    }
                    if !programs.is_empty() {
                        break;
                    }
                }
                if let Some(before) = before {
                    state = before;
                    programs.sort_by_cached_key(|program| program.request.rank());
                    let picked = std::mem::take(&mut programs);
                    programs.extend(picked.iter().filter_map(|p| state.admit(asset, &p.request)));
                }
            }
            let join = (!programs.is_empty()).then(|| state.lock(asset, programs));
            let (chain, height) = (asset, state.height);
            let (yielded, from_l1) = (state.yielded, state.from_l1);
            let (lane_height, lane_tip) = (state.lane_height, state.lane_tip);
            let state = state.commitment(self.checkpoint);
            Ok(Block {
                chain,
                parent,
                height,
                time,
                lane_height,
                lane_tip,
                yielded,
                from_l1,
                transfers,
                calls,
                ethereum,
                join,
                exit,
                state,
            })
        })?;
        if !useless.is_empty() {
            // Such as those with too little gas for their input. They would be tried again for free.
            let mut pool = self.pool.lock().expect("no panics while held");
            useless.iter().for_each(|(from, nonce, hash)| pool.remove(*from, *nonce, hash));
        }
        let digest = block.digest();
        self.arrived(block, true);
        Ok(digest)
    }

    /// Whether the chain still joins merges with this many blocks on one that the L1 has not decided. It stops well before
    /// it has to wait, since more merges are more to give up, and each takes a copy of the accounts.
    fn joins_after(&self, blocks: u64) -> bool {
        blocks < self.max_open.div_ceil(2)
    }

    /// Whether the block may be voted for after `last`. An error means it is too early to tell.
    fn check(&mut self, last: Digest, block: Digest) -> Result<bool, Unknown> {
        let now = self.merger.now();
        let known = self.block(block)?;
        let (parent, settles) = (known.parent, matches!(known.exit, Some(Exit::Settled(_))));
        let join = known.join.is_some();
        if parent != last && !settles {
            return Ok(false);
        }
        let time = known.time;
        match self.standing(last) {
            Err(Unknown::Invalid) => return Ok(false), // Forks off below the last saved state.
            Err(unknown) => return Err(unknown),
            Ok(standing) if standing.undo.is_some_and(|undo| undo != parent) => return Ok(false),
            Ok(_) => {}
        }
        // The time of a finalized block is not checked again. A quorum has done that.
        if time > now.saturating_add(MAX_AHEAD) {
            return Err(Unknown::Early);
        }
        // If it settles a merge, this waits until the L1 has told this validator about that one. Then it also knows
        // whether the last block has to go.
        let valid = self.state(block).map(|_| ()).and_then(|()| {
            let undo = self.standing(last)?.undo;
            if undo.unwrap_or(last) != parent || self.standing(block)?.undo.is_some() {
                return Ok(false);
            }
            // The leader may have heard from the L1 already.
            let blocks = self.standing(parent)?.blocks;
            let early = blocks >= self.max_open || join && !self.joins_after(blocks);
            if early { Err(Unknown::Lane) } else { Ok(true) }
        });
        match valid {
            Err(Unknown::Invalid) => Ok(false),
            valid => valid,
        }
    }

    /// Advances to the newest certificate once its blocks are here. Returns claims for the joins
    /// it finalized.
    fn finalize(&mut self) -> Result<Vec<Claim>, Unknown> {
        let Some(finalization) = self.ahead.clone() else { return Ok(Vec::new()) };
        let tip = finalization.proposal.payload;
        let height = self.block(tip)?.height;
        self.seen = self.seen.max(height);
        let undo = self.standing(self.finalized)?.undo;
        let (mut path, mut cursor) = (Vec::new(), tip);
        while cursor != self.finalized && Some(cursor) != undo {
            path.push(cursor);
            cursor = match self.below(cursor) {
                Err(Unknown::Invalid) if self.waits_for_l1(&path) => return Err(Unknown::Lane),
                Err(Unknown::Invalid) => {
                    self.ahead = None;
                    return Err(Unknown::Invalid); // Conflicts with a finalized block.
                }
                below => below?,
            };
        }
        self.ahead = None;
        if cursor != self.finalized && !path.is_empty() {
            self.undo(cursor);
        }
        self.seen = height;
        self.round = self.round.max(Some(finalization.round()));
        if path.is_empty() {
            return Ok(Vec::new());
        }
        self.finalized = tip;
        self.merger.progressed(self.chain);
        self.records.push(Record::Finalized(finalization.clone()));
        self.certificate = Some(finalization.clone());
        path.reverse();
        if let Some(feed) = self.feed.lock().expect("no panics while held").as_mut() {
            feed.blocks.extend(path.iter().map(|digest| self.blocks[digest].clone()));
            feed.finalization = Some(finalization.clone());
        }
        let mut claims = Vec::new();
        for (i, digest) in path.iter().enumerate() {
            let block = &self.blocks[digest];
            if block.state.is_some() && path.len() - i <= MAX_ITEMS {
                let headers = path[i..].iter().map(|d| self.blocks[d].header()).collect();
                self.proofs.insert(block.height, (headers, finalization.clone()));
                while self.proofs.len() > SNAPSHOTS {
                    // For a rollup, the oldest is the next that can be saved.
                    let second = self.proofs.keys().nth_back(1).filter(|_| self.rollup).copied();
                    let _ = match second {
                        Some(height) => self.proofs.remove(&height),
                        None => self.proofs.pop_first().map(|(_, proof)| proof),
                    };
                }
            }
            let Some(join) = &block.join else { continue };
            let seq = join.seq;
            // The lane may have closed joins that the chain did not, if it settles merges without it.
            let own = &self.states[&self.executed];
            let done = if own.give_up == 0 && !own.rollup {
                let chain = self.chain;
                self.merger.with_history(chain, |history| history.closed[chain.index()] >= seq)
            } else {
                own.closed[self.chain.index()] >= seq
            };
            // A longer gap means this validator was offline. Others made the claim.
            if !done && path.len() - i <= MAX_ITEMS {
                let block = block.clone();
                let headers = path[i + 1..].iter().map(|d| self.blocks[d].header()).collect();
                let claim = Claim { seq, block, headers, finalization: finalization.clone() };
                self.claims.insert(seq, claim.clone());
                claims.push(claim);
            }
        }
        Ok(claims)
    }

    /// Whether the chain can never give up this finalized block. A state from it has nothing below to go back to.
    fn lasts(&self, block: &Header) -> bool {
        !self.rollup || self.merger.l1_tip(block.lane_height) == Some(block.lane_tip)
    }

    /// Whether one of these blocks settles a merge that the L1 has not decided, as far as this validator knows.
    fn waits_for_l1(&self, path: &[Digest]) -> bool {
        let settles = |block: &&Block| matches!(block.exit, Some(Exit::Settled(_)));
        let mut blocks = path.iter().filter_map(|digest| self.blocks.get(digest)).filter(settles);
        blocks.any(|block| self.merger.l1_tip(block.lane_height).is_none())
    }

    /// Gives up the finalized blocks after this one.
    fn undo(&mut self, to: Digest) {
        let mut dropped = Vec::new();
        while self.finalized != to {
            let digest = self.finalized;
            let block = self.blocks[&digest].clone();
            self.finalized = block.parent;
            if self.executed == digest {
                // The state before each open merge is still here.
                self.executed = to;
            }
            self.states.remove(&digest);
            dropped.push(block);
        }
        let Some(first) = dropped.last() else { return };
        let (above, blocks) = (first.height - 1, dropped.len());
        info!(chain = ?self.chain, height = above, blocks, "gave up blocks, because the L1 decided otherwise");
        self.proofs.split_off(&(above + 1));
        self.claims.retain(|_, claim| !dropped.contains(&claim.block));
        self.past.lock().expect("no panics while held").undo(above);
        self.undone.extend(dropped.into_iter().rev());
    }

    /// Executes finalized blocks as far as possible, and forgets what that makes obsolete. Returns the new state, if
    /// there is one. Then there may be more to execute.
    fn execute(&mut self) -> Result<Option<Arc<State>>, Unknown> {
        if self.executed == self.finalized {
            return Ok(None);
        }
        let mut tip = self.finalized;
        if let Err(unknown) = self.state(tip).map(|_| ()) {
            // If the chain settled a merge itself, the lane only goes on once it knows about that. So start
            // with the blocks before those that need more from the lane.
            while !self.states.contains_key(&tip) {
                match self.blocks.get(&tip) {
                    Some(block) if tip != self.executed => tip = block.parent,
                    _ => return Err(unknown),
                }
            }
            if tip == self.executed {
                return Err(unknown);
            }
        }
        let state = Arc::new(self.states[&tip].clone());
        let open = self.standing(tip)?.open;
        // A wallet that sees its transaction in a block sends the next one right away. So the accounts must
        // not be older than the blocks that others see, or than the pool, which drops what ran.
        let mut past = self.past.lock().expect("no panics while held");
        *self.published.lock().expect("no panics while held") = state.clone();
        let mut requests = Vec::new();
        if state.evm.is_some() {
            let mut new = Vec::new();
            let mut cursor = tip;
            while cursor != self.executed
                && let (Some(block), Some(state)) =
                    (self.blocks.get(&cursor), self.states.get(&cursor))
            {
                new.push((block, state));
                cursor = block.parent;
            }
            // If someone else has to sign, too, whoever asks them sends it.
            let asked = new.iter().flat_map(|(_, state)| state.evm.iter().flat_map(Evm::requests));
            requests.extend(asked.filter(|request| request.signers().is_empty()));
            new.into_iter().rev().for_each(|(block, state)| past.add(block, state));
        }
        drop(past);
        self.pool.lock().expect("no panics while held").update(&state);
        self.note_exits(tip, &state);
        self.executed = tip;
        let mut waiting = HashSet::new();
        for (height, (headers, finalization)) in std::mem::take(&mut self.proofs) {
            let digest = headers[0].digest();
            if !self.states.contains_key(&digest) {
                // Not executed yet, or skipped.
                if height > state.height {
                    self.proofs.insert(height, (headers, finalization));
                }
                continue;
            }
            // Nobody may go on from a state that the chain can still give up.
            if !self.standing(digest)?.open.is_empty() {
                waiting.insert(digest);
                self.proofs.insert(height, (headers, finalization));
                continue;
            }
            let state = self.states.remove(&digest).expect("it is there");
            let snapshot = Snapshot::new(&state, headers, finalization);
            // Waiting for the log to grow by as much keeps large states from filling the disk
            // with copies faster than the blocks do.
            if let Some(snapshot) = snapshot {
                if self.grown >= snapshot.encode_size() {
                    self.save(digest, &state, snapshot.clone());
                }
                self.keep(height, snapshot);
            }
            self.states.insert(digest, state);
        }
        self.states.retain(|digest, s| {
            let kept = open.contains(digest) || waiting.contains(digest);
            *digest == tip || s.height > state.height || kept
        });
        self.claims.retain(|seq, _| *seq > state.closed[self.chain.index()]);
        self.transfers
            .retain(|(from, nonce, _), t| *nonce >= state.nonce(from) && state.affords(t));
        let now = self.merger.now();
        self.requests.retain(|_, request| pending(&state, self.asset, request, now));
        for request in requests {
            self.add_request(request);
        }
        self.queue_undone(&state);
        Ok(Some(state))
    }

    /// Lets what users sent in blocks that the chain gave up wait for the next one, as far as it still can run.
    fn queue_undone(&mut self, state: &State) {
        for block in std::mem::take(&mut self.undone) {
            for transfer in block.transfers {
                self.add_transfer(transfer);
            }
            let programs = block.join.into_iter().flat_map(|join| join.programs);
            for request in block.calls.into_iter().chain(programs.map(|program| program.request)) {
                self.add_request(request);
            }
            let mut pool = self.pool.lock().expect("no panics while held");
            for tx in block.ethereum {
                let _ = pool.add(state, tx);
            }
        }
    }

    /// Notes how the chain settled merges itself since the last executed block, and what the partner
    /// should hear about this state, which is after `tip`.
    fn note_exits(&mut self, tip: Digest, state: &State) {
        if state.give_up == 0 && !state.rollup {
            return;
        }
        let mut cursor = tip;
        while cursor != self.executed
            && let Some(block) = self.blocks.get(&cursor)
        {
            let before = self.states.get(&block.parent);
            if let (Some(exit), Some(before)) = (&block.exit, before) {
                let (chain, height) = (self.chain, before.lane_height);
                let (mut below, mut closed) = (before.lane_tip, before.closed);
                for (height, merge) in (height + 1..).zip(exit.merges()) {
                    let fits = fits(merge, &closed);
                    self.merger.exited(chain, height, below, merge, fits);
                    below = lane_tip(height, below, slice::from_ref(merge)).expect("above zero");
                    closed = closed.map(|closed| closed + u64::from(fits));
                }
                let how = match exit {
                    Exit::Yield => "gave up its say on a merge",
                    Exit::Abort(_) => "skipped a merge without the lane",
                    Exit::Follow { .. } => "followed its partner",
                    Exit::Settled(_) => "settled a merge as the L1 decided",
                };
                info!(?chain, height = height + 1, "{how}");
                if !exit.merges().is_empty() {
                    self.realign = Some(continuation(state));
                }
            }
            cursor = block.parent;
        }
        let stage = Some((state.lane_height, state.yielded));
        if !state.rollup
            && self.reported != stage
            && let Some(finalization) = &self.certificate
            && let Some(block) = self.blocks.get(&finalization.proposal.payload)
        {
            self.reported = stage;
            let (header, finalization) = (block.header(), finalization.clone());
            self.report = Some(Mark { header, finalization });
        }
    }

    /// Makes a finalized state the one to continue from after a restart, and drops the blocks
    /// that are not needed any more. Peers can still ask for those that they would not rather
    /// replace by a state sync.
    fn save(&mut self, digest: Digest, state: &State, snapshot: Snapshot) {
        self.floor = (digest, state.height);
        self.floor_lane = (state.lane_height, state.lane_tip);
        self.claims.retain(|seq, _| *seq > state.closed[self.chain.index()]);
        self.lane = Some(continuation(state));
        self.merger.forget(self.chain, state.lane_height.saturating_sub(RESULTS));
        let low = state.height.saturating_sub(self.checkpoint.saturating_mul(2));
        self.blocks.retain(|_, block| block.height > low);
        self.positions.retain(|digest, _| self.blocks.contains_key(digest));
        self.grown = 0;
        let claims = self.claims.values().cloned().collect();
        let owed = self.merger.owed(self.chain);
        self.records.push(Record::Saved(Saved { synced: self.synced, snapshot, claims, owed }));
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

    /// The same without blocks that the chain has to give up.
    fn kept_height(&mut self) -> u64 {
        let undo = self.standing(self.executed).ok().and_then(|standing| standing.undo);
        undo.and_then(|digest| self.states.get(&digest)).map_or(self.height(), |s| s.height)
    }

    /// Whether to replace the missing blocks by a state sync. A newer state then surely exists.
    fn far_behind(&self) -> bool {
        self.seen > self.height().saturating_add(self.checkpoint.saturating_mul(2))
    }

    /// Continues from a proven state, unless this validator is as far already. Returns whether it
    /// does.
    fn restore(&mut self, snapshot: Snapshot) -> bool {
        let own = self.kept_height();
        let Some(state) = snapshot.state().filter(|state| state.height > own) else {
            return false;
        };
        let digest = snapshot.manifest.block().digest();
        let round = snapshot.manifest.finalization.round();
        self.seen = self.seen.max(state.height);
        // A finalized block above this one may be known, but not be executed.
        let known = self.blocks.get(&self.finalized).is_some_and(|b| b.height >= state.height)
            && self.standing(self.finalized).is_ok_and(|standing| standing.undo.is_none());
        if !known {
            self.finalized = digest;
            // The certificate may be for a later block. That one is next, unless a newer is known.
            let newer = self.ahead.take().filter(|ahead| ahead.round() > round);
            self.ahead = newer.or_else(|| Some(snapshot.manifest.finalization.clone()));
        }
        self.executed = digest;
        self.certificate = None;
        let now = self.merger.now();
        self.requests.retain(|_, request| pending(&state, self.asset, request, now));
        self.transfers
            .retain(|(from, nonce, _), t| *nonce >= state.nonce(from) && state.affords(t));
        self.pool.lock().expect("no panics while held").update(&state);
        self.proofs.clear();
        self.keep(state.height, snapshot.clone());
        self.save(digest, &state, snapshot);
        self.states = HashMap::from([(digest, state)]);
        true
    }

    fn add_transfer(&mut self, transfer: Transfer) -> bool {
        let id = Sha256::hash(&[transfer.encode().as_ref()]);
        let key = (transfer.from, transfer.nonce, id);
        let Some(state) = self.states.get(&self.executed) else { return false };
        // Payments wait for free, so only those that can pay may.
        let payer = |nonce, end: u8| (transfer.from, nonce, Digest::from([end; 32]));
        let queue = self.transfers.range(payer(0, 0)..=payer(u64::MAX, u8::MAX));
        if transfer.asset != self.asset
            || transfer.nonce < state.nonce(&transfer.from)
            || !state.affords(&transfer)
            || self.transfers.contains_key(&key)
            || queue.count() >= MAX_QUEUE
        {
            return false;
        }
        // The lowest fee makes room for a higher one.
        let mut worst = None;
        if self.transfers.len() >= MAX_POOL {
            let lowest = self.transfers.iter().min_by_key(|(_, t)| t.fee).expect("not empty");
            if transfer.fee <= lowest.1.fee {
                return false;
            }
            worst = Some(*lowest.0);
        }
        if !transfer.verify_with(state.keys()) {
            return false;
        }
        if let Some(worst) = worst {
            self.transfers.remove(&worst);
        }
        self.transfers.insert(key, transfer);
        true
    }

    fn add_request(&mut self, request: Request) -> bool {
        let id = request.id();
        let Some(state) = self.states.get(&self.executed) else { return false };
        let signed = || match request.local() {
            Some(chain) => request.verify_local(chain, state.keys()),
            None => state.accepts(self.asset, &request),
        };
        if self.requests.contains_key(&id)
            || !pending(state, self.asset, &request, self.merger.now())
            || !signed()
        {
            return false;
        }
        if self.requests.len() >= MAX_POOL {
            // The worst bid makes room for a better one.
            let worst = self.requests.values().map(Request::rank).max().expect("not empty");
            if request.rank() > worst {
                return false;
            }
            self.requests.remove(&worst.2);
        }
        self.requests.insert(id, request);
        true
    }
}

/// Where the lane continues after this state, and what it has to know about it.
fn continuation(state: &State) -> (Key, Bytes) {
    let next = Key { height: state.lane_height + 1, parent: state.lane_tip };
    (next, <(u64, u64)>::from(state.closed).encode())
}

/// Whether to keep a request for a later block. Programs that a single chain would refuse have to be
/// sent again, and so do those that cannot pay. Otherwise they would pile up. The minimum bid may fall.
fn pending(state: &State, asset: Asset, request: &Request, now: u64) -> bool {
    // The next block has the time of the clock. The last one may be much older, if the chain is new or
    // was down.
    if request.early(now.max(state.time)) {
        return false;
    }
    match request.local() {
        Some(_) => match state.preview(asset, request) {
            Err(refusal) => {
                matches!(refusal, Refusal::Locked | Refusal::Early | Refusal::Full)
            }
            Ok(_) => true,
        },
        None => request.early(state.time) || state.may_wait(asset, request),
    }
}

/// Runs a [`Base`] chain's blocks and accounts on one validator.
pub struct Actor<E> {
    context: E,
    config: Config,
    merger: Merger,
    lane: Lane,
    mailbox: mailbox::Receiver<Message>,
    /// Shares what it knows with others.
    base: Shared,
}

struct Shared {
    finalized: Arc<Mutex<Arc<State>>>,
    synced: Arc<AtomicU64>,
    pool: Arc<Mutex<Pool>>,
    past: Arc<Mutex<Past>>,
    feed: Arc<Mutex<Option<Feed>>>,
}

impl<E: Clock + Spawner + Metrics + Storage> Actor<E> {
    /// Creates an actor and the handle that feeds it.
    pub fn new(context: E, config: Config, merger: Merger, lane: Lane) -> (Self, Base) {
        let (sender, mailbox) = mailbox::new(context.child("mailbox"), config.mailbox_size);
        let state = Arc::new(config.genesis.clone());
        let base = Base {
            sender,
            finalized: Arc::new(Mutex::new(state)),
            synced: Arc::default(),
            pool: Arc::default(),
            past: Arc::default(),
            feed: Arc::default(),
        };
        let shared = Shared {
            finalized: base.finalized.clone(),
            synced: base.synced.clone(),
            pool: base.pool.clone(),
            past: base.past.clone(),
            feed: base.feed.clone(),
        };
        (Self { context, config, merger, lane, mailbox, base: shared }, base)
    }

    /// Replays the log and starts serving consensus.
    pub fn start(
        self,
        network: (impl Sender<Name = Name>, impl Receiver<Name = Name>),
    ) -> Handle<()> {
        let Self { context, config, merger, lane, mailbox, base } = self;
        context.spawn(move |context| async move {
            let log = context.child("log");
            let actor = Self { context: log, config, merger, lane, mailbox, base };
            if let Err(error) = actor.run(context, network).await {
                error!(%error, "chain stopped");
            }
        })
    }

    async fn run(
        mut self,
        context: E,
        (mut sender, mut receiver): (impl Sender<Name = Name>, impl Receiver<Name = Name>),
    ) -> Result<(), JournalError> {
        const BUFFER: NonZeroUsize = NonZeroUsize::new(1 << 16).unwrap();
        let mut journal = variable::Journal::<_, Record>::init(
            self.context,
            variable::Config {
                partition: self.config.partition,
                items_per_section: self.config.section,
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
            self.config.genesis,
            self.merger,
            self.config.checkpoint,
        );
        ledger.max_open = self.config.max_open;
        ledger.published = self.base.finalized.clone();
        ledger.pool = self.base.pool.clone();
        ledger.past = self.base.past.clone();
        ledger.feed = self.base.feed.clone();
        {
            let mut position = journal.bounds().start;
            let stream = journal.replay(journal.bounds(), BUFFER, ReadOptions::default()).await?;
            pin_mut!(stream);
            while let Some(batch) = stream.next().await {
                for record in batch?.items {
                    ledger.replay(record, position);
                    position += 1;
                }
            }
        }
        // The lane may not have heard of these before the restart.
        if let Some((next, closed)) = ledger.lane.take() {
            let _ = self.lane.skip(ledger.chain, next, closed);
        }
        if let Some((next, closed)) = ledger.realign.take() {
            let _ = self.lane.realign(ledger.chain, next, closed);
        }
        for claim in ledger.claims.values() {
            let _ = self.lane.submit(claim.item());
        }

        let mut proposals: Vec<Proposal> = Vec::new();
        let mut checks: Vec<Check> = Vec::new();
        let mut wanted: HashSet<Digest> = HashSet::new();
        let mut sync = Sync::new(ledger.asset);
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
                    Unknown::Lane | Unknown::Early => {}
                    Unknown::Invalid => error!("finalized block is invalid"),
                }
            };
            let claims = ledger.finalize().unwrap_or_else(|unknown| {
                note(unknown);
                Vec::new()
            });
            loop {
                match ledger.execute() {
                    Ok(Some(_)) => self.base.synced.store(ledger.synced, Ordering::Relaxed),
                    Ok(None) => break,
                    Err(unknown) => {
                        note(unknown);
                        break;
                    }
                }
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
                sync.step(ledger.kept_height(), now)
            } else {
                sync.stop();
                Vec::new()
            };

            // A vote promises that this validator can produce the block later.
            let records = std::mem::take(&mut ledger.records);
            if !records.is_empty() {
                for record in &records {
                    let position;
                    (journal, position) = journal.append(record).await?;
                    ledger.logged(record, position);
                }
                journal = journal.commit().await?;
            }
            // Only now, so that a restart finds the state that the lane continues from.
            if let Some((next, closed)) = ledger.lane.take() {
                let _ = self.lane.skip(ledger.chain, next, closed);
                (journal, _) = journal.prune(ledger.needed()).await?;
            }
            if let Some((next, closed)) = ledger.realign.take() {
                let _ = self.lane.realign(ledger.chain, next, closed);
                // The lane did not take these if it was somewhere else.
                for claim in ledger.claims.values() {
                    let _ = self.lane.submit(claim.item());
                }
            }
            if let Some(mark) = ledger.report.take() {
                let (below, merges) = (mark.header.lane_tip, Vec::new());
                let report = Report { asks: false, mark, below, merges };
                let _ = self.lane.submit(Item::Report(report).encode());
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
                let programs = claim.join().map_or(0, |join| join.programs.len());
                info!(chain = ?ledger.chain, seq = claim.seq, programs, "joined a merge");
                let _ = self.lane.submit(claim.item());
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
                        let requests = ledger.ranked().into_iter().take(64).map(|(_, r)| r.clone());
                        let pool = ledger.pool.lock().expect("no panics while held").clone();
                        let ethereum = pool.iter().take(64).map(|(_, tx)| tx.clone());
                        for packet in transfers.map(Packet::Transfer)
                            .chain(requests.map(Packet::Request))
                            .chain(ethereum.map(Packet::Ethereum))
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
                        Message::Ethereum(tx) => {
                            let packet = Packet::Ethereum(tx).encode();
                            let _ = sender.send(Recipients::All, packet, false);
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
                        Ok(Packet::Ethereum(tx)) => {
                            if let Some(state) = ledger.states.get(&ledger.executed) {
                                let mut pool = ledger.pool.lock().expect("no panics while held");
                                let _ = pool.add(state, tx);
                            }
                        }
                        Ok(Packet::WantState(height)) => {
                            if let Some((newest, snapshot)) = ledger.snapshots.last_key_value()
                                && *newest > height
                            {
                                let packet = Packet::State(snapshot.manifest.clone()).encode();
                                let _ = sender.send(Recipients::One(peer), packet, true);
                            }
                        }
                        Ok(Packet::State(manifest)) if ledger.lasts(manifest.block()) => {
                            sync.offer(&peer, manifest, |f| ledger.merger.certified(ledger.chain, f));
                        }
                        Ok(Packet::State(_)) => debug!(?peer, "state of a block that may be given up"),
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
                                // Part of the record that `restore` makes.
                                let before = std::mem::replace(&mut ledger.synced, height);
                                if !ledger.restore(snapshot) {
                                    ledger.synced = before;
                                }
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
    use crate::demand::{BUSY, Demand, PERIOD};
    use crate::eth::tests::{Terms, contracts, wallet};
    use crate::market::{self, Slot};
    use crate::merger::{
        Host,
        tests::{certify, certify_in, claim, request, schemes},
    };
    use crate::tx::{Fee, Join, MAX_EXPIRY, Merge, Op, Program, User as _};
    use chimera_lane::keys::PrivateKey;
    use chimera_lane::{Application as _, Decided, Submission, block_digest};
    use commonware_cryptography::Signer as _;

    use std::collections::BTreeSet;

    const CHECKPOINT: u64 = 4;

    fn ledger() -> Ledger {
        let host = Host {
            skips: false,
            l1: None,
            now: Box::new(|| SystemTime::UNIX_EPOCH),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        let merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
        let balances = [1, 50, 51].map(|seed| (PrivateKey::from_seed(seed).id(), 10)).into();
        Ledger::new(Chain::A, State::new(balances), merger, CHECKPOINT)
    }

    /// Extends the chain by `n` finalized blocks.
    fn extend(ledger: &mut Ledger, n: u64) {
        for _ in 0..n {
            let block = ledger.build(ledger.finalized).unwrap();
            let certificate = certify(&ledger.blocks[&block], &schemes(ledger.asset)[..3]);
            ledger.ahead = Some(certificate);
            ledger.finalize().unwrap();
            ledger.execute().unwrap();
        }
    }

    /// Two chains that share few validators and joined the same program, on validators that are in one
    /// each. Their clock has the number, in milliseconds.
    fn undecided() -> ([Ledger; 2], Arc<AtomicU64>, Merge) {
        undecided_on(None)
    }

    /// What an L1 decided, by place.
    type Decisions = Arc<Mutex<HashMap<Key, Bytes>>>;

    impl crate::merger::Decisions for Decisions {
        fn merge(&self, key: &Key) -> Option<Bytes> {
            self.lock().unwrap().get(key).cloned()
        }

        fn tip(&self, height: u64) -> Option<Digest> {
            let decided = self.lock().unwrap();
            let at = |height| decided.iter().find(|(key, _)| key.height == height);
            match height {
                0 => Some(Sha256::hash(&[b"lane"])),
                _ => at(height).map(|(key, merge)| block_digest(key, merge)),
            }
        }
    }

    /// The same for rollups on this L1, if there is one.
    fn undecided_on(l1: Option<&Decisions>) -> ([Ledger; 2], Arc<AtomicU64>, Merge) {
        let clock = Arc::new(AtomicU64::new(0));
        let mut ledgers = Chain::ALL.map(|chain| {
            let time = clock.clone();
            let host = Host {
                skips: true,
                l1: l1.cloned().map(|l1| -> Box<dyn crate::merger::Decisions> { Box::new(l1) }),
                now: Box::new(move || {
                    SystemTime::UNIX_EPOCH + Duration::from_millis(time.load(Ordering::Relaxed))
                }),
                connect: Box::new(|_| {}),
                patience: Duration::ZERO,
            };
            let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
            let merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
            let balances = [50, 51].map(|seed| (PrivateKey::from_seed(seed).id(), 10)).into();
            let mut state = State::new(balances);
            (state.rollup, state.give_up) = (l1.is_some(), if l1.is_some() { 0 } else { 100 });
            let mut ledger = Ledger::new(chain, state, merger, CHECKPOINT);
            assert!(ledger.add_request(request(0)));
            extend(&mut ledger, 1);
            ledger
        });
        let claims = ledgers.each_ref().map(|ledger| ledger.claims[&1].clone());
        for ledger in &mut ledgers {
            for claim in &claims {
                assert_eq!(ledger.merger.submit(claim.item()), Submission::New);
            }
        }
        let [a, b] = claims;
        (ledgers, clock, Merge::Execute { a, b })
    }

    /// The lane tells this ledger what comes next.
    fn lane_decides(ledger: &mut Ledger, merge: &Merge) -> Digest {
        let (chain, payload) = (ledger.chain, merge.encode());
        let history = ledger.merger.history(chain);
        let key = Key { height: history.height + 1, parent: history.tip(history.height).unwrap() };
        let digest = block_digest(&key, &payload);
        let decided = Decided { chain, key, digest, payload, partner_bound: true };
        ledger.merger.decided(decided);
        digest
    }

    /// Tells a ledger what another one last said about its chain, after it asked.
    fn tell(from: &mut Ledger, to: &mut Ledger) {
        let item = |mark: Mark, asks| {
            let below = mark.header.lane_tip;
            Item::Report(Report { asks, mark, below, merges: vec![] }).encode()
        };
        let mark = from.report.take().expect("something is new");
        assert_eq!(from.merger.submit(item(mark, false)), Submission::New);
        let header = to.blocks[&to.finalized].header();
        let mark = Mark { header, finalization: to.certificate.clone().unwrap() };
        from.merger.submit(item(mark, true));
        for item in from.merger.news() {
            to.merger.submit(item);
        }
    }

    #[test]
    fn a_chain_does_not_listen_to_the_lane_after_it_settled_a_merge() {
        let ([mut a, mut b], clock, execute) = undecided();
        clock.store(200, Ordering::Relaxed);
        extend(&mut b, 1);
        assert!(b.states[&b.executed].yielded && b.realign.is_none());
        tell(&mut b, &mut a);
        let settled = next(&mut a);
        assert!(matches!(settled.exit, Some(Exit::Abort(_))));
        extend(&mut a, 1);
        let state = a.states[&a.executed].clone();
        assert!(state.locks.is_empty() && state.closed() == [1, 1]);
        assert_eq!(a.realign.take(), Some(continuation(&state)));

        // Too late, although it is what the lane decided.
        let ran = lane_decides(&mut a, &execute);
        let after = lane_decides(&mut a, &Merge::Skip);
        assert_ne!(ran, state.lane_tip);
        assert!(!state.clone().settle(Asset::A, &a.merger.history(Chain::A), 2));
        let good = next(&mut a);
        assert_eq!((good.lane_height, good.lane_tip), (1, state.lane_tip));
        let wrong = Block { lane_height: 2, lane_tip: after, join: None, ..good };
        let (parent, digest) = (wrong.parent, wrong.digest());
        a.arrived(wrong, true);
        assert_eq!(a.check(parent, digest), Err(Unknown::Lane));
        let id = request(0).id();
        assert_eq!(a.merger.history(Chain::A).outcome(&id), None);

        // Once the lane is where the chain is, it goes on.
        let (key, closed) = continuation(&state);
        assert!(!a.merger.agrees(Chain::A, &key));
        a.merger.restore(Chain::A, &key, closed);
        assert!(a.merger.agrees(Chain::A, &key));
        let tip = lane_decides(&mut a, &Merge::Skip);
        assert_eq!(next(&mut a).lane_tip, tip);

        // Chain B does the same.
        tell(&mut a, &mut b);
        extend(&mut b, 1);
        let own = &b.states[&b.executed];
        assert_eq!((own.lane_height, own.lane_tip), (1, state.lane_tip));
        assert!(!own.yielded && own.locks.is_empty() && b.realign.is_some());
    }

    #[test]
    fn rollups_only_vote_for_what_the_l1_decided() {
        let l1 = Decisions::default();
        let ([mut a, mut b], _, execute) = undecided_on(Some(&l1));
        let check = |ledger: &mut Ledger, block: &Block| {
            ledger.arrived(block.clone(), true);
            ledger.check(block.parent, block.digest())
        };
        let settled = |good: &Block, merge: &Merge| {
            let key = Key { height: 1, parent: Sha256::hash(&[b"lane"]) };
            let lane_tip = block_digest(&key, &merge.encode());
            let exit = Some(Exit::Settled(Box::new(merge.clone())));
            Block { lane_height: 1, lane_tip, from_l1: true, exit, ..good.clone() }
        };
        // Nothing is decided. Maybe this validator just does not know yet.
        let waiting = next(&mut a);
        assert!(waiting.exit.is_none() && waiting.lane_height == 0);
        assert_eq!(check(&mut a, &settled(&waiting, &Merge::Skip)), Err(Unknown::Lane));
        // They go on from what the lane decided.
        lane_decides(&mut a, &execute);
        let confirmed = next(&mut a);
        assert!(confirmed.exit.is_none() && !confirmed.from_l1);
        assert_eq!(confirmed.lane_height, 1);
        assert_eq!(check(&mut a, &confirmed), Ok(true));

        // Then the deadline passes.
        let key = Key { height: 1, parent: Sha256::hash(&[b"lane"]) };
        l1.lock().unwrap().insert(key, Merge::Skip.encode());
        assert_eq!(check(&mut a, &confirmed), Ok(false));
        assert_eq!(check(&mut a, &settled(&waiting, &execute)), Ok(false));
        let good = next(&mut a);
        assert_eq!(good, settled(&good, &Merge::Skip));
        assert_eq!(check(&mut a, &good), Ok(true));
        assert_eq!(check(&mut a, &Block { from_l1: false, ..good }), Ok(false));
        extend(&mut a, 1);
        let state = &a.states[&a.executed];
        assert!(state.from_l1() && state.locks.is_empty() && state.closed() == [1, 1]);
        assert_eq!(a.realign, Some(continuation(state)));

        // The lane catches up, and then it is the one that says so.
        assert_eq!(b.merger.propose(&key), Some(Merge::Skip.encode()));
        lane_decides(&mut b, &Merge::Skip);
        let same = next(&mut b);
        assert!(same.exit.is_none() && !same.from_l1 && same.lane_height == 1);
    }

    /// Lets the L1 decide the merge at this height, whatever is on the L1 below.
    fn l1_decides(l1: &Decisions, height: u64, merge: &Merge) -> Digest {
        use crate::merger::Decisions as _;
        let key = Key { height, parent: l1.tip(height - 1).unwrap() };
        l1.lock().unwrap().insert(key, merge.encode());
        block_digest(&key, &merge.encode())
    }

    /// Votes for a block after the last finalized one.
    fn check_next(ledger: &mut Ledger, block: &Block) -> Result<bool, Unknown> {
        ledger.arrived(block.clone(), true);
        ledger.check(ledger.finalized, block.digest())
    }

    /// A payment from user 60, who takes no part in merges.
    fn plain(nonce: u64) -> Transfer {
        let key = PrivateKey::from_seed(60);
        Transfer::sign(&key, Asset::A, &PrivateKey::from_seed(61).id(), 1, nonce)
    }

    /// Two rollups on an L1, where user 60 has 10 A as well.
    fn rollups() -> ([Ledger; 2], Decisions, Merge) {
        let l1 = Decisions::default();
        let (mut ledgers, _, execute) = undecided_on(Some(&l1));
        for ledger in &mut ledgers {
            // As if from the start.
            for state in ledger.states.values_mut() {
                state.balances.insert(Slot::Native(PrivateKey::from_seed(60).id()), 10);
            }
        }
        (ledgers, l1, execute)
    }

    #[test]
    fn rollups_give_up_what_they_built_on_a_merge_that_the_l1_skipped() {
        let ([mut a, _], l1, execute) = rollups();
        let below = a.finalized;
        let before = a.states[&below].clone();
        lane_decides(&mut a, &execute);
        assert!(a.add_transfer(plain(0)));
        extend(&mut a, 1);
        let stray = lane_decides(&mut a, &Merge::Skip);
        assert!(a.add_transfer(plain(1)));
        extend(&mut a, 2);
        let user = PrivateKey::from_seed(51).id();
        let last = a.states[&a.executed].clone();
        assert_eq!((last.lane_height, last.lane_tip, last.height), (2, stray, 4));
        assert_eq!((last.balance(&user), before.get(&Slot::Native(user))), (17, 10));
        let good = next(&mut a);
        assert_eq!(good.parent, a.finalized);
        assert_eq!(check_next(&mut a, &good), Ok(true));

        // Then the deadline passes. Only a block that goes back gets votes.
        let decided = l1_decides(&l1, 1, &Merge::Skip);
        assert_eq!(check_next(&mut a, &good), Ok(false));
        let undo = next(&mut a);
        assert_eq!((undo.parent, undo.height), (below, before.height + 1));
        assert_eq!(undo.exit, Some(Exit::Settled(Box::new(Merge::Skip))));
        assert_eq!(check_next(&mut a, &undo), Ok(true));
        // Not too far, not less than it has to, and not without the decision of the L1.
        for wrong in [
            Block { parent: genesis(Chain::A), height: before.height, ..undo.clone() },
            Block { parent: a.finalized, height: last.height + 1, ..undo.clone() },
            Block { exit: None, from_l1: false, lane_height: 0, ..undo.clone() },
            Block { exit: Some(Exit::Settled(Box::new(execute))), ..undo.clone() },
        ] {
            assert_eq!(check_next(&mut a, &wrong), Ok(false));
        }

        // Everybody who comes from there does the same.
        let abandoned = a.finalized;
        // As if there was an EVM.
        let accounts = [BTreeMap::new(), BTreeMap::new()];
        let [evm, _] = market::genesis(&accounts, &[contracts(1), Default::default()]).unwrap();
        for digest in [below, abandoned] {
            a.past.lock().unwrap().add(&a.blocks[&digest], &evm);
        }
        extend(&mut a, 1);
        let past = a.past.lock().unwrap();
        assert!(past.find(&below).is_some() && past.find(&abandoned).is_none());
        drop(past);
        assert_eq!(a.finalized, undo.digest());
        let state = a.states[&a.executed].clone();
        assert_eq!((state.height, state.lane_height, state.lane_tip), (undo.height, 1, decided));
        assert!(state.from_l1() && state.locks.is_empty());
        assert_eq!((state.balance(&user), a.height(), a.seen), (10, undo.height, undo.height));
        assert_eq!(a.realign, Some(continuation(&state)));
        assert!(!a.states.contains_key(&abandoned) && a.claims.is_empty());
        // What users sent in those blocks waits again, and runs.
        assert_eq!(a.transfers.len(), 2);
        extend(&mut a, 1);
        assert_eq!(a.blocks[&a.finalized].transfers, [plain(0), plain(1)]);
        // It does not go back again.
        let again = next(&mut a);
        assert_eq!(again.parent, a.finalized);
        assert_eq!(a.check(undo.digest(), undo.digest()), Ok(false));
    }

    /// The L1 has not told every validator at the same time.
    #[test]
    fn a_validator_waits_for_the_l1_before_it_gives_up_blocks() {
        let ([mut a, _], l1, execute) = rollups();
        let ([mut late, _], lag, _) = rollups();
        for ledger in [&mut a, &mut late] {
            lane_decides(ledger, &execute);
            extend(ledger, 2);
        }
        assert_eq!(a.finalized, late.finalized);
        l1_decides(&l1, 1, &Merge::Skip);
        let undo = next(&mut a);
        assert_eq!(check_next(&mut late, &undo), Err(Unknown::Lane));
        let last = late.finalized;
        late.ahead = Some(certify_in(9, undo.digest(), &schemes(Asset::A)[..3]));
        assert_eq!(late.finalize(), Err(Unknown::Lane));
        assert_eq!((late.finalized, late.ahead.is_some()), (last, true));
        l1_decides(&lag, 1, &Merge::Skip);
        late.finalize().unwrap();
        late.execute().unwrap();
        assert_eq!((late.finalized, late.executed), (undo.digest(), undo.digest()));
        // Other conflicts are still refused.
        let fork = Block { time: 1, exit: None, ..undo.clone() };
        late.arrived(fork.clone(), true);
        late.ahead = Some(certify_in(10, fork.digest(), &schemes(Asset::A)[..3]));
        assert_eq!(late.finalize(), Err(Unknown::Invalid));
    }

    /// Two merges are not settled, and the L1 only agrees with the first.
    #[test]
    fn a_rollup_keeps_what_the_l1_ran() {
        let ([mut a, _], l1, execute) = rollups();
        lane_decides(&mut a, &execute);
        extend(&mut a, 2);
        let below = a.finalized;
        lane_decides(&mut a, &Merge::Skip);
        extend(&mut a, 2);
        // The state before each of them is still here.
        let open = a.standing(a.finalized).unwrap().open;
        assert_eq!((open.len(), open[0]), (2, below));
        assert!(open.iter().all(|digest| a.states.contains_key(digest)));
        l1_decides(&l1, 1, &execute);
        extend(&mut a, 1);
        assert_eq!(a.standing(a.finalized).unwrap().open, [below]);
        assert!(!a.states.contains_key(&open[1]), "nobody goes back that far");
        // Whatever that is. The committees could only confirm it if they were faulty.
        l1_decides(&l1, 2, &execute);
        assert_eq!(next(&mut a).parent, below);
        extend(&mut a, 1);
        let user = PrivateKey::from_seed(51).id();
        assert_eq!(a.states[&a.executed].balance(&user), 17);
    }

    /// Otherwise, a merge could lock and change accounts for a join that is not there any more.
    #[test]
    fn joins_in_blocks_that_were_given_up_do_not_count() {
        let ([mut a, _], l1, execute) = rollups();
        let old = lane_decides(&mut a, &execute);
        assert!(a.add_request(request(1)));
        extend(&mut a, 1);
        let gone = a.claims[&2].clone();
        // The lane goes on, but the chain does not apply that any more.
        lane_decides(&mut a, &Merge::Skip);
        assert_eq!(a.merger.owed(Chain::A).len(), 2);
        assert_eq!(gone.block.lane_tip, old);
        assert_eq!(a.merger.submit(gone.item()), Submission::Unneeded, "it is closed");
        let tip = l1_decides(&l1, 1, &Merge::Skip);
        // The partner may be faster, and joins again. That is another join with the same number.
        let mut ahead = claim(Asset::B, &request(1));
        (ahead.seq, ahead.block.lane_tip) = (2, tip);
        ahead.block.join.as_mut().unwrap().seq = 2;
        ahead.finalization = certify(&ahead.block, &schemes(Asset::B)[..3]);
        assert_eq!(a.merger.submit(ahead.item()), Submission::New);
        extend(&mut a, 1);
        assert!(a.claims.is_empty());
        let (key, closed) = a.realign.take().unwrap();
        a.merger.restore(Chain::A, &key, closed);
        assert_eq!(a.merger.pending(), [ahead.item()]);
        assert_eq!(a.merger.owed(Chain::A), []);
        assert_eq!(a.merger.submit(gone.item()), Submission::Unneeded);
        // It joins again, since the program waits again.
        extend(&mut a, 1);
        let new = a.claims[&2].clone();
        assert_eq!((new.block.lane_tip, new.seq), (tip, gone.seq));
        assert_eq!(a.merger.submit(new.item()), Submission::New);
        assert_eq!(a.merger.pending(), [new.item(), ahead.item()]);
        let merge = |a: &Claim| Merge::Execute { a: a.clone(), b: ahead.clone() }.encode();
        assert!(a.merger.verify(&key, &merge(&new)));
        assert!(!a.merger.verify(&key, &merge(&gone)));
    }

    /// Nothing is built on the skipped merge yet.
    #[test]
    fn a_rollup_does_not_go_back_for_nothing() {
        let ([mut a, _], l1, _) = rollups();
        let first = a.finalized;
        // It has votes, but is not final, so the state before it is here.
        let last = a.build(first).unwrap();
        l1_decides(&l1, 1, &Merge::Skip);
        let good = a.build(last).unwrap();
        let wrong = a.build(first).unwrap();
        assert!([good, wrong].iter().all(|digest| a.blocks[digest].exit.is_some()));
        assert_eq!((a.blocks[&good].parent, a.blocks[&wrong].parent), (last, first));
        assert_eq!(a.check(last, good), Ok(true));
        assert_eq!(a.check(last, wrong), Ok(false));
        assert_eq!(a.check(first, wrong), Ok(true));
    }

    /// There is always a merge that the L1 has not decided yet.
    #[test]
    fn a_busy_rollup_still_saves_states() {
        const LAG: u64 = 5 * CHECKPOINT;
        let ([mut a, _], l1, execute) = rollups();
        for step in 1..=3 * LAG {
            lane_decides(&mut a, if step == 1 { &execute } else { &Merge::Skip });
            if let Some(height) = step.checked_sub(LAG).filter(|height| *height > 0) {
                l1_decides(&l1, height, if height == 1 { &execute } else { &Merge::Skip });
            }
            extend(&mut a, 1);
            assert!(a.states.len() as u64 <= LAG + 4, "{} states", a.states.len());
        }
        let newest = a.snapshots.last_key_value().expect("some are saved").0;
        assert!(a.height() - newest <= 2 * LAG + CHECKPOINT, "{newest}");
        assert_eq!(a.states[&a.executed].lane_height, 3 * LAG);
    }

    /// Otherwise, it would keep more and more blocks and states.
    #[test]
    fn a_rollup_waits_if_the_l1_does_not_decide() {
        let ([mut a, _], l1, execute) = rollups();
        a.max_open = 5;
        // Without a merge that is open, there is no limit.
        extend(&mut a, 7);
        lane_decides(&mut a, &execute);
        extend(&mut a, 2);
        assert!(a.add_request(request(1)));
        // Another validator does not know yet that the merge is decided. It asks again.
        let vote = |ledger: &mut Ledger, max_open, block: &Block| {
            let before = std::mem::replace(&mut ledger.max_open, max_open);
            let vote = check_next(ledger, block);
            ledger.max_open = before;
            vote
        };
        let join = |ledger: &mut Ledger, max_open| {
            let before = std::mem::replace(&mut ledger.max_open, max_open);
            let block = next(ledger);
            ledger.max_open = before;
            block
        };
        let third = join(&mut a, 6);
        assert!(third.join.is_some());
        assert_eq!(
            (vote(&mut a, 6, &third), vote(&mut a, 4, &third)),
            (Ok(true), Err(Unknown::Lane))
        );
        // Two of five blocks are not half yet, but three are.
        assert_eq!(check_next(&mut a, &third), Ok(true));
        assert!(a.requests.remove(&request(1).id()).is_some());
        extend(&mut a, 1);
        assert!(a.add_request(request(1)) && a.add_transfer(plain(0)));
        let fourth = next(&mut a);
        assert!(fourth.join.is_none() && fourth.transfers == [plain(0)]);
        // The limit counts from the first of all merges that are open.
        lane_decides(&mut a, &Merge::Skip);
        extend(&mut a, 2);
        assert_eq!(a.standing(a.finalized).unwrap().open.len(), 2);
        // Now it waits.
        assert_eq!(a.standing(a.finalized).unwrap().blocks, 5);
        assert_eq!(a.build(a.finalized), Err(Unknown::Lane));
        a.requests.clear();
        let sixth = join(&mut a, u64::MAX);
        assert!(sixth.join.is_none());
        assert!(a.add_request(request(1)));
        assert_eq!(check_next(&mut a, &sixth), Err(Unknown::Lane));

        // Once the L1 decides, it goes on, whatever that is.
        let undecided = l1.lock().unwrap().clone();
        l1_decides(&l1, 1, &Merge::Skip);
        let undo = next(&mut a);
        assert!(undo.exit.is_some() && undo.height < sixth.height);
        assert_eq!(check_next(&mut a, &undo), Ok(true));
        *l1.lock().unwrap() = undecided;
        l1_decides(&l1, 1, &execute);
        assert!(next(&mut a).join.is_some());
        l1_decides(&l1, 2, &Merge::Skip);
        extend(&mut a, 9);
    }

    /// Whatever point a restart happens at, the log has what is needed to go back and to go on.
    #[test]
    fn a_rollup_can_go_back_after_a_restart() {
        let ([mut a, _], l1, execute) = rollups();
        let ([start, _], ..) = rollups();
        let first = a.blocks[&a.finalized].clone();
        let genesis = genesis(Chain::A);
        let mut start_state = start.states[&start.executed].clone();
        // `rollups` changed the state after the first block, so begin there.
        start_state.balances.insert(Slot::Native(PrivateKey::from_seed(60).id()), 10);
        assert_ne!(first.digest(), genesis);
        let origin = |ledger: &mut Ledger| {
            ledger.floor = (first.digest(), 1);
            ledger.floor_lane = (0, first.lane_tip);
            ledger.states = HashMap::from([(first.digest(), start_state.clone())]);
            (ledger.finalized, ledger.executed) = (first.digest(), first.digest());
        };
        origin(&mut a);
        a.records.clear();
        let (mut log, mut begin, mut saves) = (VecDeque::new(), 0, 0);
        for step in 0..12 * CHECKPOINT {
            match step {
                1 => drop(lane_decides(&mut a, &execute)),
                // By then, no state was saved for long.
                13 => drop(l1_decides(&l1, 1, &Merge::Skip)),
                _ => {}
            }
            // No state is saved right after it goes back. So a restart then has to do that again, and find
            // out where the lane goes on, before it can execute the rest.
            a.grown = if (13..20).contains(&step) { 0 } else { usize::MAX / 2 };
            extend(&mut a, 1);
            assert!(a.saved.is_none() || step >= 20);
            if let Some((key, closed)) = a.realign.take() {
                a.merger.restore(Chain::A, &key, closed);
                // The lane goes on after that.
                lane_decides(&mut a, &Merge::Skip);
                l1_decides(&l1, 2, &Merge::Skip);
            }
            for record in std::mem::take(&mut a.records) {
                a.logged(&record, begin + log.len() as u64);
                log.push_back(record);
            }
            if a.lane.take().is_some() {
                saves += 1;
                let needed = a.needed();
                log.drain(..(needed - begin) as usize);
                begin = needed;
            }
            let open = (2..13).contains(&step);
            assert!(!open || saves == 0, "step {step}: the state could be given up");

            let ([mut again, _], same, _) = rollups();
            same.lock().unwrap().extend(l1.lock().unwrap().clone());
            again.blocks.clear();
            origin(&mut again);
            again.claims.clear();
            for (i, record) in log.iter().enumerate() {
                let bytes = record.encode();
                again.replay(Record::decode_cfg(bytes, &()).unwrap(), begin + i as u64);
            }
            if again.floor_lane.0 == 0 && step >= 1 {
                // All that the lane has in its log, before it hears where the chain is.
                lane_decides(&mut again, &execute);
            }
            let _ = again.finalize();
            while !matches!(again.execute(), Ok(None)) {
                let Some((key, closed)) = again.realign.take() else {
                    assert_eq!(again.executed, again.finalized, "step {step}: it is stuck");
                    continue;
                };
                again.merger.restore(Chain::A, &key, closed);
                lane_decides(&mut again, &Merge::Skip);
            }
            assert_eq!(again.executed, a.executed, "step {step}");
            assert_eq!(again.states[&again.executed], a.states[&a.executed], "step {step}");
        }
        assert!(saves > 0 && begin > 0);
    }

    /// One that missed when the others went back.
    #[test]
    fn a_state_sync_leads_away_from_blocks_that_were_given_up() {
        let ([mut a, _], l1, execute) = rollups();
        let ([mut old, _], ..) = rollups();
        old.merger = a.merger.clone();
        lane_decides(&mut a, &execute);
        for ledger in [&mut a, &mut old] {
            extend(ledger, 9);
            assert!(ledger.snapshots.is_empty() && !ledger.proofs.is_empty());
        }
        assert_eq!(a.finalized, old.finalized);
        let unsettled = a.blocks[&a.finalized].header();
        assert!(!a.lasts(&unsettled));
        l1_decides(&l1, 1, &Merge::Skip);
        assert!(!a.lasts(&unsettled));
        assert!(a.proofs.contains_key(&8));
        extend(&mut a, 1);
        assert!(a.proofs.is_empty());
        extend(&mut a, 3);
        assert!(a.lasts(&a.blocks[&a.finalized].header()));
        let snapshot = a.snapshots[&4].clone();
        assert_eq!((old.height(), old.kept_height()), (10, 1));
        assert!(old.restore(snapshot));
        assert_eq!((old.height(), old.finalized), (4, old.floor.0));
        let tip = a.blocks[&a.finalized].clone();
        old.arrived(tip.clone(), true);
        old.ahead = Some(certify_in(20, tip.digest(), &schemes(Asset::A)[..3]));
        old.finalize().unwrap();
        old.execute().unwrap();
        assert_eq!(old.states[&old.executed], a.states[&a.executed]);
    }

    /// The lane may forget what the partner still needs, and a validator may restart.
    #[test]
    fn what_the_partner_lacks_is_saved() {
        let ([mut a, mut b], _, execute) = undecided();
        let tip = lane_decides(&mut b, &execute);
        b.records.clear();
        b.grown = usize::MAX / 2;
        extend(&mut b, CHECKPOINT);
        let saved = |record: &Record| matches!(record, Record::Saved(_));
        let i = b.records.iter().rposition(saved).expect("a state was saved");
        let ([_, mut again], ..) = undecided();
        assert_eq!(again.merger.owed(Chain::B), []);
        for (position, record) in b.records.drain(i..).enumerate() {
            again.replay(record, position as u64);
        }
        assert_eq!(again.merger.owed(Chain::B), b.merger.owed(Chain::B));
        extend(&mut again, 1);
        tell(&mut again, &mut a);
        extend(&mut a, 1);
        let state = &a.states[&a.executed];
        assert_eq!((state.lane_height, state.lane_tip), (1, tip));
        assert_eq!(a.merger.history(Chain::A).outcome(&request(0).id()), Some(true));
        assert_eq!(state.balance(&PrivateKey::from_seed(51).id()), 17, "chain A ran its half");
        // Nobody needs it once chain A says so.
        tell(&mut a, &mut again);
        assert_eq!(again.merger.owed(Chain::B), []);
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

    /// Whatever point a restart happens at, the log has what is needed to go on.
    #[test]
    fn a_pruned_log_is_enough() {
        let mut ledger = self::ledger();
        // Never settled, so its accounts are locked and the claim is needed forever.
        assert!(ledger.add_request(request(0)));
        let (mut log, mut start, mut tip) = (VecDeque::new(), 0, ledger.finalized);
        for step in 0..10 * CHECKPOINT {
            // Finalization and execution are a few blocks behind.
            let parent = tip;
            tip = ledger.build(parent).unwrap();
            if step % 3 == 2 {
                ledger.ahead = Some(certify(&ledger.blocks[&parent], &schemes(Asset::A)[..3]));
                ledger.finalize().unwrap();
                ledger.execute().unwrap();
            }
            for record in std::mem::take(&mut ledger.records) {
                ledger.logged(&record, start + log.len() as u64);
                log.push_back(record);
            }
            if ledger.lane.take().is_some() {
                let needed = ledger.needed();
                log.drain(..(needed - start) as usize);
                start = needed;
            }
            assert!(log.len() < 8 * CHECKPOINT as usize, "step {step}: {} left", log.len());

            let mut again = self::ledger();
            for (i, record) in log.iter().enumerate() {
                let bytes = record.encode();
                again.replay(Record::decode_cfg(bytes, &()).unwrap(), start + i as u64);
            }
            assert_eq!(again.needed(), ledger.needed(), "step {step}");
            let _ = again.finalize();
            again.execute().unwrap();
            assert_eq!(again.finalized, ledger.finalized, "step {step}");
            let state = |l: &Ledger| l.states[&l.executed].clone();
            assert_eq!(state(&again), state(&ledger), "step {step}");
            assert_eq!(again.claims, ledger.claims, "step {step}");
            assert_eq!(again.claims.len(), usize::from(step >= 2), "step {step}");
            // The blocks it may have voted for are there as well.
            assert_eq!(again.check(parent, tip), Ok(true), "step {step}");
        }
        assert!(start > 0, "pruned");
    }

    #[test]
    fn a_chain_continues_from_a_snapshot() {
        let (mut old, mut new) = (ledger(), ledger());
        // A merged block that aborts a request.
        let request = request(0);
        let abort = |key: Key| {
            let mut claim = claim(Asset::A, &request);
            claim.block.join.as_mut().unwrap().programs[0].last = true;
            let payload = Merge::Abort(claim).encode();
            let digest = block_digest(&key, &payload);
            Decided { chain: Chain::A, key, digest, payload, partner_bound: true }
        };
        let first = Key { height: 1, parent: Sha256::hash(&[b"lane"]) };
        old.merger.decided(abort(first));
        extend(&mut old, 9);
        let fork = new.build(genesis(Chain::A)).unwrap();
        let snapshot = old.snapshots[&8].clone();
        assert!(new.restore(snapshot.clone()));
        let (next, closed) = new.lane.take().unwrap();
        assert_eq!((next.height, new.height(), new.floor.1), (2, 8, 8));
        new.merger.restore(Chain::A, &next, closed);
        // Both know that the join is closed, so doing it again has no effect.
        for ledger in [&mut old, &mut new] {
            ledger.merger.decided(abort(next));
            let history = ledger.merger.history(Chain::A);
            assert!(history.height == 2 && !history.resolutions.contains_key(&2));
            assert_eq!(history.closed, [1, 0]);
            assert!(!ledger.add_request(request.clone()), "settled");
        }
        assert!(!new.restore(snapshot), "not ahead of it any more");
        assert_eq!(new.check(genesis(Chain::A), fork), Ok(false), "forks off below");
        // It executes what the others built on top, and can serve the state itself.
        let tip = old.blocks[&old.finalized].clone();
        new.arrived(tip.clone(), true);
        assert_eq!(new.check(tip.parent, tip.digest()), Ok(true));
        new.ahead = Some(certify(&tip, &schemes(Asset::A)[..3]));
        new.finalize().unwrap();
        assert_eq!(new.execute().unwrap().as_deref(), old.states.get(&old.finalized));
        assert_eq!(new.snapshots[&8], old.snapshots[&8]);
    }

    /// User 50 pays user 51 one A, and bids the same on both chains.
    fn payment(nonce: u64, bid: u64) -> Request {
        let user = |seed| PrivateKey::from_seed(seed).id();
        let (chain, asset) = (Asset::A, Asset::A);
        let ops = vec![Op::Move { chain, asset, from: user(50), to: user(51), amount: 1 }];
        let fee = Some(Fee { payer: user(50), bid_a: bid, bid_b: bid });
        let keys = [50, 51].map(PrivateKey::from_seed);
        Request::sign_paid(ops, nonce, fee, MAX_EXPIRY, &keys.each_ref())
    }

    #[test]
    fn a_full_pool_keeps_the_best_bids() {
        let mut ledger = self::ledger();
        // Signing thousands would take long, and nothing checks these again.
        let model = payment(0, 2);
        for nonce in 0..MAX_POOL as u64 {
            let request = Request { nonce, ..model.clone() };
            ledger.requests.insert(request.id(), request);
        }
        let (worst, best) = {
            let ranked = ledger.ranked();
            (ranked.last().unwrap().1.id(), ranked[0].1.id())
        };
        assert!(!ledger.add_request(payment(9999, 1)), "bids less than all others");
        assert!(ledger.requests.contains_key(&worst));
        let better = payment(9999, 3);
        assert!(ledger.add_request(better.clone()));
        assert_eq!(ledger.requests.len(), MAX_POOL);
        assert!(!ledger.requests.contains_key(&worst) && ledger.requests.contains_key(&best));
        assert_eq!(ledger.ranked()[0].1.id(), better.id());
    }

    #[test]
    fn payments_wait_only_if_they_can_pay() {
        let mut ledger = self::ledger();
        let state = ledger.states.get_mut(&genesis(Chain::A)).unwrap();
        state.min_fee = 1;
        let [rich, poor] = [50, 60].map(PrivateKey::from_seed);
        for (seed, amount) in [(50, 1000), (51, 1000)] {
            state.balances.insert(Slot::Native(PrivateKey::from_seed(seed).id()), amount);
        }
        let to = poor.id();
        let pay = |key: &PrivateKey, amount, fee, nonce| {
            Transfer::sign_known(key, Asset::A, &to, amount, fee, nonce, false)
        };
        assert!(!ledger.add_transfer(pay(&poor, 0, 1, 0)), "has nothing");
        assert!(!ledger.add_transfer(pay(&rich, 1, 0, 0)), "below the minimum");
        assert!(!ledger.add_transfer(pay(&rich, 1000, 1, 0)), "not enough for the fee");
        assert!(!ledger.add_transfer(pay(&rich, u64::MAX, 1, 0)), "overflows");
        assert!(ledger.add_transfer(pay(&rich, 999, 1, 0)), "just enough");
        for nonce in 1..MAX_QUEUE as u64 {
            assert!(ledger.add_transfer(pay(&rich, 1, 1, nonce)));
        }
        assert!(!ledger.add_transfer(pay(&rich, 1, 1, MAX_QUEUE as u64)), "too many");
        assert!(ledger.add_transfer(pay(&PrivateKey::from_seed(51), 1, 1, 0)), "others may");
        // The first payment took everything, so nothing else can pay any more.
        extend(&mut ledger, 1);
        assert!(!ledger.transfers.keys().any(|(from, ..)| *from == rich.id()));

        // When the pool is full, the lowest fee gives way. Nothing checks these signatures again.
        let model = pay(&PrivateKey::from_seed(51), 1, 2, 5);
        for i in 0..MAX_POOL as u64 {
            let key = (rich.id(), 1000 + i, Sha256::hash(&[&i.to_be_bytes()]));
            let fee = if i == 7 { 1 } else { 2 };
            ledger.transfers.insert(key, Transfer { fee, ..model.clone() });
        }
        assert!(!ledger.add_transfer(pay(&PrivateKey::from_seed(51), 1, 1, 1)));
        assert!(ledger.add_transfer(pay(&PrivateKey::from_seed(51), 1, 3, 1)));
        assert_eq!(ledger.transfers.len(), MAX_POOL);
        assert!(ledger.transfers.values().all(|t| t.fee > 1));
    }

    #[test]
    fn higher_fees_go_first() {
        let mut ledger = self::ledger();
        let state = ledger.states.get_mut(&genesis(Chain::A)).unwrap();
        let keys = [70, 71, 72].map(PrivateKey::from_seed);
        for key in &keys {
            state.balances.insert(Slot::Native(key.id()), 1000);
        }
        let to = keys[0].id();
        // The payer, the fee and the nonce. A payer's own payments stay in order.
        for (i, fee, nonce) in [(0, 1, 0), (0, 9, 1), (1, 5, 0), (1, 2, 1), (2, 3, 0), (2, 8, 2)] {
            let key = &keys[i];
            let t = Transfer::sign_known(key, Asset::A, &to, 1, fee, nonce, false);
            assert!(ledger.add_transfer(t));
        }
        extend(&mut ledger, 1);
        let fees = ledger.blocks[&ledger.finalized].transfers.iter().map(|t| t.fee);
        // The last one waits for a payment that nobody sent.
        assert_eq!(fees.collect::<Vec<_>>(), [5, 3, 2, 1, 9]);
        assert_eq!(ledger.transfers.len(), 1);
    }

    /// Programs for one chain pay as well, and run before a join in the same block locks what they
    /// need.
    #[test]
    fn programs_for_one_chain_pay_and_go_first() {
        let mut ledger = self::ledger();
        ledger.states.get_mut(&genesis(Chain::A)).unwrap().min_bid = 1;
        let users = [50, 51].map(|seed| PrivateKey::from_seed(seed).id());
        // Two slots each.
        let fee = Some(Fee { payer: users[0], bid_a: 2, bid_b: 0 });
        let keys = [50, 51].map(PrivateKey::from_seed);
        let merge = Request::sign_paid(request(0).ops, 0, fee, MAX_EXPIRY, &keys.each_ref());
        assert!(ledger.add_request(merge.clone()));
        assert!(ledger.add_request(payment(1, 1)));
        assert!(!ledger.add_request(payment(2, 0)), "below the minimum");
        extend(&mut ledger, 1);
        let block = ledger.blocks[&ledger.finalized].clone();
        assert_eq!(block.calls, [payment(1, 1)]);
        let join = block.join.unwrap();
        assert_eq!(join.programs[0].request, merge);
        let state = ledger.states[&ledger.finalized].clone();
        assert_eq!(users.each_ref().map(|user| state.balance(user)), [10 - 1 - 2 - 4, 10 + 1]);
        assert_eq!(state.get(&Slot::Fees), 2 + 4);
        let locked = users.map(Slot::Native).map(|slot| state.get(&slot));
        assert!(join.locked.iter().all(|(_, value)| locked.contains(value)), "values after paying");

        // The next one has to wait for the lock.
        assert!(ledger.add_request(payment(2, 1)));
        extend(&mut ledger, 1);
        assert!(ledger.blocks[&ledger.finalized].calls.is_empty());
        assert!(ledger.requests.contains_key(&payment(2, 1).id()));
    }

    /// While many programs wait, a low bid waits for the minimum to fall. But if the partner joined
    /// when less was enough, this chain still does.
    #[test]
    fn low_bids_wait_while_demand_is_high() {
        let clock = Arc::new(Mutex::new(100 * PERIOD));
        let (time, mut ledger) = (clock.clone(), self::ledger());
        let host = Host {
            skips: false,
            l1: None,
            now: Box::new(move || {
                SystemTime::UNIX_EPOCH + Duration::from_millis(*time.lock().unwrap())
            }),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        ledger.merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
        let state = ledger.states.get_mut(&genesis(Chain::A)).unwrap();
        state.min_bid = 1;
        state.demand = Demand { bid: 4, before: 2, period: 100, joins: 0, bytes: 0 };
        let sign = |nonce, bid| {
            let keys = [50, 51].map(PrivateKey::from_seed);
            let fee = Some(Fee { payer: keys[0].id(), bid_a: bid, bid_b: 0 });
            Request::sign_paid(request(0).ops, nonce, fee, MAX_EXPIRY, &keys.each_ref())
        };
        assert!(!ledger.add_request(sign(0, 0)), "never enough");
        let [lower, low, enough] = [(1, 1), (2, 2), (3, 4)].map(|(nonce, bid)| sign(nonce, bid));
        assert!(ledger.add_request(lower.clone()) && ledger.add_request(low.clone()));
        assert_eq!(joined(&next(&mut ledger)), []);
        assert!(ledger.add_request(enough.clone()));
        assert_eq!(joined(&next(&mut ledger)), [enough.id()]);
        ledger.requests.remove(&enough.id());

        let mut partner = self::ledger();
        partner.merger = ledger.merger.clone();
        partner.states = ledger.states.clone();
        partner.merger.submit(claim(Asset::B, &low).item());
        assert_eq!(joined(&next(&mut partner)), [low.id()], "enough in the last period");
        // Whoever only needs this chain does not wait.
        assert!(ledger.add_request(payment(4, 1)));
        assert_eq!(next(&mut ledger).calls, [payment(4, 1)]);
    }

    /// Else the partner leaves it out, and it soon has no tries left.
    #[test]
    fn a_program_waits_until_the_partner_accepts_its_bid() {
        let mut ledger = self::ledger();
        let host = Host {
            skips: false,
            l1: None,
            now: Box::new(|| SystemTime::UNIX_EPOCH + Duration::from_millis(100 * PERIOD)),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        ledger.merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
        let sign = |nonce, bid_b| {
            let keys = [50, 51].map(PrivateKey::from_seed);
            let fee = Some(Fee { payer: keys[0].id(), bid_a: 0, bid_b });
            Request::sign_paid(request(0).ops, nonce, fee, MAX_EXPIRY, &keys.each_ref())
        };
        let picked = |ledger: &mut Ledger, asks, period| {
            ledger.merger.note_asks(Asset::B, asks, period);
            joined(&next(ledger))
        };
        let [low, enough] = [(1, 3), (2, 4)].map(|(nonce, bid)| sign(nonce, bid));
        assert!(ledger.add_request(low.clone()));
        assert_eq!(picked(&mut ledger, 4, 100), []);
        assert!(ledger.add_request(enough.clone()));
        assert_eq!(picked(&mut ledger, 4, 100), [enough.id()]);
        assert!(ledger.requests.contains_key(&low.id()), "it waits");
        ledger.requests.remove(&enough.id());
        assert_eq!(picked(&mut ledger, 4, 96), [low.id()], "long ago");
    }

    #[test]
    fn low_bids_go_on_when_demand_falls() {
        let mut state = State::new([50, 51].map(|s| (PrivateKey::from_seed(s).id(), 10)).into());
        state.min_bid = 1;
        state.demand = Demand { bid: 4, before: 4, period: 0, joins: 1, bytes: 1 };
        let program = |bid| {
            let keys = [50, 51].map(PrivateKey::from_seed);
            let fee = Some(Fee { payer: keys[0].id(), bid_a: bid, bid_b: 0 });
            Request::sign_paid(request(0).ops, bid, fee, MAX_EXPIRY, &keys.each_ref())
        };
        // Accepted is what was enough in this period or the last.
        for (period, asked, accepted) in [(0, 4, 4), (1, 3, 3), (2, 2, 2), (3, 1, 1), (9, 1, 1)] {
            let mut state = state.clone();
            assert!(state.begin(Asset::A, period * PERIOD));
            assert_eq!(state.current_bid(), asked, "period {period}");
            for bid in 0..=4 {
                let joins = state.clone().join(Asset::A, vec![program(bid)]).is_some();
                assert_eq!(joins, bid >= accepted, "period {period}, bid {bid}");
                assert_eq!(state.ready(Asset::A, &program(bid)), joins);
                assert_eq!(state.may_wait(Asset::A, &program(bid)), bid > 0);
            }
        }
        // A join counts by the size of its programs, and decides about the next period.
        let join = state.join(Asset::A, vec![program(4)]).unwrap();
        assert_eq!((join.asks, join.period), (4, 0), "not the fixed minimum");
        let size = join.programs[0].request.room() as u64;
        assert_eq!((state.demand.joins, state.demand.bytes), (2, 1 + size));
        state.demand.bytes = 2 * BUSY + 1;
        assert!(state.begin(Asset::A, PERIOD));
        assert_eq!((state.current_bid(), state.accepted_bid()), (5, 4));
        assert_eq!(State::decode_cfg(state.encode(), &()).unwrap(), state);
    }

    /// A program that only one chain joins cannot run, so a chain joins what its partner did.
    #[test]
    fn a_chain_joins_what_its_partner_did() {
        let mut ledger = self::ledger();
        let (ours, theirs) = (request(0), request(1));
        for request in [&ours, &theirs] {
            assert!(ledger.add_request(request.clone()));
        }
        let both = |ledger: &mut Ledger| {
            let block = ledger.build(ledger.finalized).unwrap();
            let programs = ledger.blocks[&block].join.clone().unwrap().programs;
            programs.into_iter().map(|p| p.request.nonce).collect::<BTreeSet<_>>()
        };
        assert_eq!(both(&mut ledger), [0, 1].into());
        ledger.merger.submit(claim(Asset::B, &theirs).item());
        assert_eq!(both(&mut ledger), [1].into());
        // Even if nobody sent it to this chain.
        ledger.requests.clear();
        assert_eq!(both(&mut ledger), [1].into());
    }

    /// A program that needs more than half a block, because 102 users sign it.
    fn large(nonce: u64) -> Request {
        let users: Vec<_> = (200..302).map(PrivateKey::from_seed).collect();
        let ops = users.chunks(2).enumerate().map(|(i, pair)| {
            let chain = if i == 0 { Asset::A } else { Asset::B };
            let (from, to) = (pair[0].id(), pair[1].id());
            Op::Move { chain, asset: chain, from, to, amount: 1 }
        });
        Request::sign(ops.collect(), nonce, MAX_EXPIRY, &users.iter().collect::<Vec<_>>())
    }

    /// What goes into chain A's next block.
    fn next(ledger: &mut Ledger) -> Block {
        let digest = ledger.build(ledger.finalized).unwrap();
        ledger.blocks[&digest].clone()
    }

    fn joined(block: &Block) -> Vec<Digest> {
        block.join.iter().flat_map(|join| &join.programs).map(|p| p.request.id()).collect()
    }

    #[test]
    fn the_most_often_missed_goes_first() {
        let programs = [large(0), large(1)];
        let ids = programs.each_ref().map(Request::id);
        // Whichever goes first without that.
        for often in [0, 1] {
            let mut ledger = ledger();
            ledger.states.values_mut().for_each(|state| state.joined = 2);
            let mut parent = Sha256::hash(&[b"lane"]);
            for (height, other) in [(1, &programs[1 - often]), (2, &request(0))] {
                let mut a = claim(Asset::A, &programs[often]);
                let mut b = claim(Asset::B, other);
                for claim in [&mut a, &mut b] {
                    claim.seq = height;
                    claim.block.join.as_mut().unwrap().seq = height;
                }
                let (chain, key) = (Chain::A, Key { height, parent });
                let payload = Merge::Execute { a, b }.encode();
                let digest = block_digest(&key, &payload);
                let decided = Decided { chain, key, digest, payload, partner_bound: true };
                ledger.merger.decided(decided);
                parent = digest;
            }
            let picked = joined(&next(&mut ledger));
            assert!(picked.contains(&ids[often]) && !picked.contains(&ids[1 - often]));
        }
    }

    /// Chain A with an EVM where gas costs 1, and wallets 1 and 2 have a million each.
    fn with_wallets() -> Ledger {
        let mut ledger = self::ledger();
        let purse = [1, 2].map(|seed| (UserId::wallet(wallet(seed).1), 1_000_000));
        let accounts = [purse.into(), BTreeMap::new()];
        let [start, _] = market::genesis(&accounts, &[contracts(1), Default::default()]).unwrap();
        ledger.states = HashMap::from([(genesis(Chain::A), start)]);
        ledger
    }

    fn add(ledger: &Ledger, tx: Transaction) -> Result<(), &'static str> {
        ledger.pool.lock().unwrap().add(&ledger.states[&ledger.executed], tx)
    }

    #[test]
    fn wallets_run_in_order_and_by_price() {
        let mut ledger = with_wallets();
        let ((key, one), (other, two)) = (wallet(1), wallet(2));
        let pay = |nonce, tip| Terms { tip, max_fee: 9, ..Terms::pay(nonce, [9; 20], 1) };
        let first = [pay(0, 0), pay(1, 7), pay(3, 7)].map(|terms| terms.sign(&key));
        let second = [pay(0, 3), pay(1, 2)].map(|terms| terms.sign(&other));
        for tx in first.iter().chain(&second).rev() {
            assert_eq!(add(&ledger, tx.clone()), Ok(()));
        }
        extend(&mut ledger, 1);
        let block = ledger.blocks[&ledger.finalized].clone();
        let expected = [&second[0], &second[1], &first[0], &first[1]];
        assert!(block.ethereum.iter().eq(expected), "and one waits for nonce 2");
        let pool = ledger.pool.lock().unwrap().clone();
        assert_eq!(pool.iter().map(|(_, tx)| tx.hash).collect::<Vec<_>>(), [first[2].hash]);

        // What wallets ask about later.
        let past = ledger.past.lock().unwrap();
        let (found, index) = past.transaction(&first[1].hash).unwrap();
        assert_eq!((found.height, found.digest, index), (1, ledger.finalized, 3));
        let senders = found.transactions.iter().map(|(_, done)| done.from);
        assert_eq!(senders.collect::<Vec<_>>(), [two, two, one, one]);
        drop(past);

        // Nobody can run them twice or skip one.
        for ethereum in [vec![first[0].clone()], vec![first[2].clone()]] {
            let mut bad = next(&mut ledger);
            bad.ethereum = ethereum;
            let digest = bad.digest();
            ledger.arrived(bad, true);
            assert_eq!(ledger.check(ledger.finalized, digest), Ok(false));
        }
    }

    #[test]
    fn accounts_are_never_older_than_blocks_or_the_pool() {
        let mut ledger = with_wallets();
        let (key, one) = wallet(1);
        let tx = Terms::pay(0, [9; 20], 1).sign(&key);
        assert_eq!(add(&ledger, tx.clone()), Ok(()));
        let block = ledger.build(ledger.finalized).unwrap();
        ledger.ahead = Some(certify(&ledger.blocks[&block], &schemes(Asset::A)[..3]));
        ledger.finalize().unwrap();
        let shared = (ledger.published.clone(), ledger.past.clone(), ledger.pool.clone());
        let (published, past, pool) = shared;
        std::thread::scope(|scope| {
            // Stops it just before it drops the transaction from the pool.
            let pool = pool.lock().unwrap();
            scope.spawn(|| ledger.execute().unwrap());
            while past.lock().unwrap().transaction(&tx.hash).is_none() {
                std::thread::yield_now();
            }
            let nonce = published.lock().unwrap().evm.as_ref().unwrap().nonce(&one);
            assert_eq!((nonce, pool.get(one, 0).is_some()), (1, true));
        });
        assert!(pool.lock().unwrap().get(one, 0).is_none());
    }

    #[test]
    fn a_chain_waits_for_the_one_where_others_agree() {
        let mut ledger = ledger();
        let (from, payee) = (UserId::wallet([1; 20]), crate::tx::TRANSIT);
        // Whoever agrees has accounts on chain B only, and a user of chain A pays.
        let sponsor = PrivateKey::from_seed(1);
        let cross = Op::Cross { asset: Asset::B, to: Asset::A, from, payee, amount: 1 };
        let fee = Some(Fee { payer: sponsor.id(), bid_a: 1, bid_b: 0 });
        let expires = ledger.merger.now() + 1000;
        let (ops, asked, signatures) = (vec![cross], vec![from], vec![]);
        let program = Request {
            ops,
            nonce: 0,
            fee,
            expires,
            asked,
            list: Default::default(),
            fills: vec![],
            signatures,
        };
        let program = program.sign_rest(&[&sponsor], |_| false).unwrap();
        assert!(ledger.add_request(program.clone()), "it may be right");
        assert!(next(&mut ledger).join.is_none(), "but the sponsor would pay for it");
        let locked = program.slots(Asset::B).map(|slot| (slot, 1)).collect();
        let programs = vec![Program { request: program.clone(), last: false }];
        let (contracts, version) = (vec![], crate::calls::VERSION);
        let join =
            Join { seq: 1, programs, locked, contracts, version, chain_id: 0, asks: 0, period: 0 };
        let block = Block { join: Some(join), ..claim(Asset::B, &request(0)).block };
        let finalization = certify(&block, &schemes(Asset::B)[..3]);
        let claim = Claim { seq: 1, block, headers: vec![], finalization };
        assert_eq!(ledger.merger.submit(claim.item()), Submission::New);
        assert_eq!(joined(&next(&mut ledger)), [program.id()], "chain B says so");
    }

    #[test]
    fn programs_that_everyone_asked_for_start_by_themselves() {
        let mut ledger = with_wallets();
        let (key, one) = wallet(1);
        let (from, payee) = (UserId::wallet(one), crate::tx::TRANSIT);
        let cross = Op::Cross { asset: Asset::A, to: Asset::B, from, payee, amount: 1 };
        let expires = ledger.merger.now() + 1000;
        let (ops, asked, signatures) = (vec![cross], vec![from], vec![]);
        let good = Request {
            ops,
            nonce: 0,
            fee: None,
            expires,
            asked,
            list: Default::default(),
            fills: vec![],
            signatures,
        };
        // Somebody still has to sign this one.
        let unsigned = Request { asked: vec![], nonce: 7, ..good.clone() };
        for (nonce, program) in [&good, &unsigned].into_iter().enumerate() {
            let data = crate::asked::ask(&program.program(), 0);
            let (to, value) = (crate::evm::SYSTEM, crate::asked::ASK);
            let terms = Terms { gas: 200_000, data, ..Terms::pay(nonce as u64, to, value) };
            assert_eq!(add(&ledger, terms.sign(&key)), Ok(()));
        }
        extend(&mut ledger, 1);
        assert_eq!(ledger.requests.keys().collect::<Vec<_>>(), [&good.id()]);
        let block = next(&mut ledger);
        assert_eq!(joined(&block), [good.id()]);
    }

    #[test]
    fn useless_transactions_are_dropped_and_blocked_ones_wait() {
        let mut ledger = with_wallets();
        let ((key, one), (other, _)) = (wallet(1), wallet(2));
        let useless = Terms { gas: 20_000, ..Terms::pay(0, [9; 20], 1) }.sign(&key);
        let blocked = Terms::pay(0, [8; 20], 1).sign(&other);
        assert_eq!(add(&ledger, useless.clone()), Ok(()), "only shows when it runs");
        assert_eq!(add(&ledger, blocked.clone()), Ok(()));
        let lock = Slot::Native(UserId::wallet([8; 20]));
        let start = ledger.states.get_mut(&ledger.executed).unwrap();
        start.locks.insert(lock);
        assert!(next(&mut ledger).ethereum.is_empty());
        let pool = ledger.pool.lock().unwrap().clone();
        assert!(pool.get(one, 0).is_none());
        assert_eq!(pool.iter().count(), 1);
        ledger.states.get_mut(&ledger.executed).unwrap().locks.clear();
        assert_eq!(next(&mut ledger).ethereum, [blocked]);
    }

    /// Its partner starts it again as long as this chain accepts the bid. If this chain asked for more,
    /// as it does for new programs, then they could go on to pick different programs.
    #[test]
    fn a_missed_program_goes_on_while_the_minimum_rises() {
        let keys = [50, 51].map(PrivateKey::from_seed);
        let fee = Some(Fee { payer: keys[0].id(), bid_a: 2, bid_b: 0 });
        let program = Request::sign_paid(request(1).ops, 1, fee, MAX_EXPIRY, &keys.each_ref());
        for (missed, asks, picks) in [(false, 2, false), (true, 2, true), (true, 3, false)] {
            let mut ledger = ledger();
            let host = Host {
                skips: false,
                l1: None,
                now: Box::new(|| SystemTime::UNIX_EPOCH + Duration::from_millis(100 * PERIOD)),
                connect: Box::new(|_| {}),
                patience: Duration::ZERO,
            };
            let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
            let parent = Sha256::hash(&[b"lane"]);
            ledger.merger = Merger::new(host, verifiers, parent);
            for state in ledger.states.values_mut() {
                state.joined = 1;
                state.demand = Demand { bid: 3, before: 2, period: 100, joins: 0, bytes: 0 };
            }
            assert!(ledger.add_request(program.clone()));
            let theirs = if missed { &program } else { &request(2) };
            let (a, b) = (claim(Asset::A, &request(0)), claim(Asset::B, theirs));
            let (chain, key) = (Chain::A, Key { height: 1, parent });
            let payload = Merge::Execute { a, b }.encode();
            let digest = block_digest(&key, &payload);
            let decided = Decided { chain, key, digest, payload, partner_bound: true };
            ledger.merger.decided(decided);
            ledger.merger.note_asks(Asset::A, asks, 100);
            let picked = joined(&next(&mut ledger));
            assert_eq!(picked.contains(&program.id()), picks, "missed: {missed}, asks {asks}");
        }
    }

    #[test]
    fn blocks_follow_the_clock() {
        let clock = Arc::new(Mutex::new(SystemTime::UNIX_EPOCH));
        let set = |ms| *clock.lock().unwrap() = SystemTime::UNIX_EPOCH + Duration::from_millis(ms);
        let (time, mut ledger) = (clock.clone(), ledger());
        let host = Host {
            skips: false,
            l1: None,
            now: Box::new(move || *time.lock().unwrap()),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        ledger.merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
        set(10_000);
        extend(&mut ledger, 1);
        assert_eq!(ledger.states[&ledger.finalized].time, 10_000);
        // A slow clock does not turn back time.
        set(9000);
        let parent = ledger.finalized;
        let block = next(&mut ledger);
        assert_eq!(block.time, 10_000);

        let mut check = |time| {
            let block = Block { time, ..block.clone() };
            let digest = block.digest();
            ledger.arrived(block, true);
            ledger.check(parent, digest)
        };
        assert_eq!(check(9999), Ok(false), "before its parent");
        assert_eq!(check(9000 + MAX_AHEAD), Ok(true));
        assert_eq!(check(9001 + MAX_AHEAD), Err(Unknown::Early));
        set(9001);
        assert_eq!(check(9001 + MAX_AHEAD), Ok(true), "the time has come");
    }

    /// The first block of a chain, or the first after an outage, comes long after the last one.
    #[test]
    fn requests_wait_by_the_clock() {
        const NOW: u64 = 100 * MAX_EXPIRY;
        let mut ledger = ledger();
        let host = Host {
            skips: false,
            l1: None,
            now: Box::new(|| SystemTime::UNIX_EPOCH + Duration::from_millis(NOW)),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        ledger.merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
        assert_eq!(ledger.states[&ledger.finalized].time, 0);

        let keys = [50, 51].map(PrivateKey::from_seed);
        let merge = request(0).ops;
        let mut local = merge.clone();
        local.truncate(1);
        let sign = |ops: &Vec<Op>, nonce, expires| {
            Request::sign(ops.clone(), nonce, expires, &keys.each_ref())
        };
        let latest = NOW + MAX_EXPIRY;
        for ops in [&merge, &local] {
            assert!(!ledger.add_request(sign(ops, 7, latest + 1)), "too far ahead");
        }
        let (merge, local) = (sign(&merge, 0, latest), sign(&local, 0, latest));
        assert!(ledger.add_request(merge.clone()) && ledger.add_request(local.clone()));
        let block = next(&mut ledger);
        assert_eq!(joined(&block), [merge.id()]);
        assert_eq!(block.calls, [local]);
    }

    /// Chain A does not lock accounts for a partner that is down.
    #[test]
    fn a_chain_waits_for_an_absent_partner() {
        let clock = Arc::new(Mutex::new(SystemTime::UNIX_EPOCH));
        let patience = Duration::from_secs(5);
        let start = |partner_is_local: bool| {
            let time = clock.clone();
            let host = Host {
                skips: false,
                l1: None,
                now: Box::new(move || *time.lock().unwrap()),
                connect: Box::new(|_| {}),
                patience,
            };
            let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
            let mut ledger = ledger();
            ledger.merger = Merger::new(host, verifiers, Sha256::hash(&[b"lane"]));
            ledger.requests.insert(request(0).id(), request(0));
            if partner_is_local {
                ledger.merger.progressed(Chain::B);
            }
            ledger
        };
        let decide = |ledger: &mut Ledger, height, merge: Merge| {
            ledger.states.values_mut().for_each(|state| state.joined = height);
            let payload = merge.encode();
            let key = Key { height, parent: Sha256::hash(&[b"lane"]) };
            let (chain, digest) = (Chain::A, block_digest(&key, &payload));
            let decided = Decided { chain, key, digest, payload, partner_bound: true };
            ledger.merger.decided(decided);
        };
        let abort =
            |ledger: &mut Ledger| decide(ledger, 1, Merge::Abort(claim(Asset::A, &request(0))));
        let joins = |ledger: &mut Ledger| !joined(&next(ledger)).is_empty();

        // A validator of both chains sees whether chain B makes progress.
        let mut both = start(true);
        assert!(joins(&mut both));
        *clock.lock().unwrap() += patience + Duration::from_secs(1);
        assert!(!joins(&mut both), "even before anything was aborted");
        abort(&mut both);
        assert!(!joins(&mut both));
        both.merger.progressed(Chain::B);
        assert!(joins(&mut both));

        // Others wait after an abort, until chain B joins.
        let mut one = start(false);
        assert!(joins(&mut one));
        abort(&mut one);
        assert!(!joins(&mut one));
        one.merger.submit(claim(Asset::B, &request(1)).item());
        assert_eq!(joined(&next(&mut one)), [request(1).id()]);
        // If chain A cannot run what chain B joined, it can join something else.
        for state in one.states.values_mut() {
            state.spent.insert(request(1).id(), MAX_EXPIRY);
        }
        assert_eq!(joined(&next(&mut one)), [request(0).id()]);
        // Chain B itself was not there, so it does not wait for chain A.
        let absent = one.merger.with_partner(Chain::B, |_, _, lead| !lead);
        assert!(!absent);
        // Once chain B answered, chain A goes first again.
        let mut a = claim(Asset::A, &request(2));
        a.seq = 2;
        a.block.join.as_mut().unwrap().seq = 2;
        decide(&mut one, 2, Merge::Execute { a, b: claim(Asset::B, &request(1)) });
        assert_eq!(joined(&next(&mut one)).len(), 2, "request 0, and 2 that chain B missed");

        // Finalizing a block is what counts as progress.
        let mut own = start(false);
        let watched = |ledger: &Ledger| ledger.merger.with_partner(Chain::B, |_, _, lead| lead);
        extend(&mut own, 1);
        assert!(watched(&own));
        *clock.lock().unwrap() += patience + Duration::from_secs(1);
        assert!(!watched(&own));
        extend(&mut own, 1);
        assert!(watched(&own));
    }

    #[test]
    fn payments_and_joins_leave_room_for_each_other() {
        let mut ledger = ledger();
        let payer = PrivateKey::from_seed(1);
        let start = State::new([(payer.id(), 1000)].into());
        ledger.states.values_mut().for_each(|state| *state = start.clone());
        for nonce in 0..250 {
            let t = Transfer::sign(&payer, Asset::A, &PrivateKey::from_seed(50).id(), 1, nonce);
            ledger.transfers.insert((t.from, nonce, Sha256::hash(&[t.encode().as_ref()])), t);
        }
        let alone = next(&mut ledger);
        assert!(alone.transfers.len() < 250, "more than fits");
        ledger.requests.insert(request(0).id(), request(0));
        let few = next(&mut ledger);
        assert_eq!(joined(&few), [request(0).id()]);
        assert!(few.transfers.len() + 5 > alone.transfers.len(), "takes only what it needs");
        for request in [large(0), large(1)] {
            ledger.requests.insert(request.id(), request);
        }
        let many = next(&mut ledger);
        assert!(many.transfers.len() * 5 > alone.transfers.len(), "a quarter is left");
        assert!(!joined(&many).is_empty());
    }

    /// Otherwise the join could not be decoded, or the partner would refuse it.
    #[test]
    fn leaders_pick_no_more_calls_than_a_join_can_have() {
        let (state, programs) = crate::called::heavy();
        for (programs, fit) in programs.into_iter().zip([2, 4]) {
            let mut ledger = Ledger::new(Chain::B, state.clone(), ledger().merger, CHECKPOINT);
            ledger.requests.extend(programs.into_iter().map(|program| (program.id(), program)));
            let block = next(&mut ledger);
            assert_eq!(joined(&block).len(), fit);
            assert_eq!(Block::decode_cfg(block.encode(), &()).unwrap(), block);
            assert!(block.join.unwrap().verify(Asset::B));
        }
    }

    /// Both chains fill every block, know different programs, and join at the same time. Payments
    /// also take up room on chain A. Yet no program may fail because the chains pick different ones.
    #[test]
    fn full_blocks_do_not_fail_programs() {
        const PROGRAMS: u64 = 50;
        let users: Vec<_> = (100..116).map(PrivateKey::from_seed).collect();
        let step = |chain, from: &PrivateKey, to: &PrivateKey| Op::Move {
            chain,
            asset: chain,
            from: from.id(),
            to: to.id(),
            amount: 1,
        };
        let pairs = || users.iter().zip(users.iter().skip(1)).step_by(2);
        let ops: Vec<_> =
            pairs().flat_map(|(x, y)| [step(Asset::A, x, y), step(Asset::B, y, x)]).collect();
        let signers: Vec<_> = users.iter().collect();
        let programs: Vec<_> = (0..PROGRAMS)
            .map(|nonce| Request::sign(ops.clone(), nonce, MAX_EXPIRY, &signers))
            .collect();
        let payer = PrivateKey::from_seed(99);
        let pay = |nonce| Transfer::sign(&payer, Asset::A, &users[0].id(), 1, nonce);

        let mut ledgers = [Chain::A, Chain::B].map(|chain| {
            let keys = users.iter().chain([&payer]);
            let state = State::new(keys.map(|key| (key.id(), 100_000)).collect());
            Ledger::new(chain, state, ledger().merger, CHECKPOINT)
        });
        // Each chain misses some that the other knows.
        for (i, program) in programs.iter().enumerate() {
            for (own, ledger) in ledgers.iter_mut().enumerate() {
                if i % 5 != own {
                    ledger.requests.insert(program.id(), program.clone());
                }
            }
        }
        for t in (0..1000).map(pay) {
            let id = Sha256::hash(&[t.encode().as_ref()]);
            ledgers[0].transfers.insert((t.from, t.nonce, id), t);
        }

        let (mut outcomes, mut parent) = (BTreeMap::new(), Sha256::hash(&[b"lane"]));
        let (mut open, mut height, mut paid) = ([None, None], 1, 0);
        for _ in 0..30 {
            // Both build before they hear of the other's join.
            for (ledger, open) in ledgers.iter_mut().zip(&mut open) {
                let block = ledger.build(ledger.finalized).unwrap();
                paid += ledger.blocks[&block].transfers.len();
                ledger.ahead = Some(certify(&ledger.blocks[&block], &schemes(ledger.asset)[..3]));
                *open = ledger.finalize().unwrap().pop().or(open.take());
                ledger.execute().unwrap();
            }
            for claim in open.iter().flatten() {
                for ledger in &mut ledgers {
                    ledger.merger.submit(claim.item());
                }
            }
            let [Some(a), Some(b)] = &open else { continue };
            let payload = Merge::Execute { a: a.clone(), b: b.clone() }.encode();
            open = [None, None];
            let key = Key { height, parent };
            let digest = block_digest(&key, &payload);
            for ledger in &mut ledgers {
                let (key, payload, chain) = (key, payload.clone(), ledger.chain);
                let decided = Decided { chain, key, digest, payload, partner_bound: true };
                ledger.merger.decided(decided);
            }
            let history = ledgers[0].merger.history(Chain::A);
            assert_eq!(history, ledgers[1].merger.history(Chain::B));
            outcomes.extend(history.resolutions[&height].outcomes.clone());
            (parent, height) = (digest, height + 1);
        }
        let ran = outcomes.values().filter(|outcome| outcome.ran).count();
        assert_eq!((ran, outcomes.len()), (programs.len(), programs.len()), "in {height} merges");
        assert!(paid > 100, "payments go on, but only {paid}");
    }
}
