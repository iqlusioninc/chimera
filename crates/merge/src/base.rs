//! A base chain: accounts ordered by the chain's own Simplex consensus.
//!
//! Simplex agrees on block digests. [`Actor`] moves the blocks behind them between validators,
//! makes them durable before voting for them, executes them, and turns finalized joins into
//! claims for the lane.
use crate::{
    merger::{MAX_PAYLOAD, Merger},
    state::State,
    tx::{Asset, Block, Claim, MAX_ITEMS, MAX_VALIDATORS, Request, Scheme, Transfer},
};
use bytes::BufMut;
use chimera_lane::{Chain, Mailbox as Lane};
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
    sync::{Arc, Mutex},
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
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

/// An entry of the chain's log.
#[derive(Clone)]
enum Record {
    /// A block this validator may have voted for, or needs to execute.
    Block(Block),
    /// The chain finalized a block. It and its ancestors are earlier in the log.
    Finalized(Finalization<Scheme, Digest>),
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
        }
    }
}

impl EncodeSize for Record {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Block(block) => block.encode_size(),
            Self::Finalized(finalization) => finalization.encode_size(),
        }
    }
}

impl Read for Record {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Block(Block::read(buf)?)),
            1 => Ok(Self::Finalized(Finalization::read_cfg(buf, &MAX_VALIDATORS)?)),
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
}

impl Base {
    /// Accounts after the last finalized block that this validator has executed.
    pub fn finalized(&self) -> State {
        self.finalized.lock().expect("no panics while held").clone()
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
    genesis: Digest,
    /// Payments by payer, nonce and digest. One that cannot succeed must not block a corrected
    /// one with the same nonce.
    transfers: BTreeMap<(PublicKey, u64, Digest), Transfer>,
    requests: BTreeMap<Digest, Request>,
    /// Entries to append to the log.
    records: Vec<Record>,
}

impl Ledger {
    fn new(chain: Chain, balances: BTreeMap<PublicKey, u64>, merger: Merger) -> Self {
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
            genesis,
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

    /// Accounts after a block, executing whatever lies between it and a known state.
    fn state(&mut self, digest: Digest) -> Result<&State, Unknown> {
        let (mut path, mut cursor) = (Vec::new(), digest);
        while !self.states.contains_key(&cursor) {
            if cursor == self.genesis {
                return Err(Unknown::Invalid); // Forks off below the finalized block.
            }
            path.push(cursor);
            cursor = self.block(cursor)?.parent;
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
            Ok(Block { chain: asset, parent, lane_height, transfers, joins })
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
        let (mut path, mut cursor) = (Vec::new(), tip);
        while cursor != self.finalized {
            if cursor == self.genesis {
                self.ahead = None;
                return Err(Unknown::Invalid); // Conflicts with a finalized block.
            }
            path.push(cursor);
            cursor = self.block(cursor)?.parent;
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
        self.states.retain(|digest, s| *digest == tip || s.height > state.height);
        self.transfers.retain(|(from, nonce, _), _| *nonce >= state.nonce(from));
        self.merger.with_history(self.chain, |history| {
            self.requests.retain(|id, _| !history.settled(id, state.lane_height));
        });
        Ok(Some(state))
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
}

impl<E: Clock + Spawner + Metrics + Storage> Actor<E> {
    /// Creates an actor and the handle that feeds it.
    pub fn new(context: E, config: Config, merger: Merger, lane: Lane) -> (Self, Base) {
        let (sender, mailbox) = mailbox::new(context.child("mailbox"), config.mailbox_size);
        let state = State::new(config.balances.clone());
        let finalized = Arc::new(Mutex::new(state));
        let base = Base { sender, finalized: finalized.clone() };
        (Self { context, config, merger, lane, mailbox, finalized }, base)
    }

    /// Replays the log and starts serving consensus.
    pub fn start(
        self,
        network: (impl Sender<Name = PublicKey>, impl Receiver<Name = PublicKey>),
    ) -> Handle<()> {
        let Self { context, config, merger, lane, mailbox, finalized } = self;
        context.spawn(move |context| async move {
            let actor =
                Self { context: context.child("log"), config, merger, lane, mailbox, finalized };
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
        let mut ledger = Ledger::new(self.config.chain, self.config.balances, self.merger);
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
                    }
                }
            }
        }
        ledger.records.clear();

        let mut proposals: Vec<Proposal> = Vec::new();
        let mut checks: Vec<Check> = Vec::new();
        let mut wanted: HashSet<Digest> = HashSet::new();
        let mut retry = context.current() + RETRY;
        let mut regossip = context.current() + REGOSSIP;
        loop {
            // Make whatever progress the last event allowed.
            let now = context.current();
            if now >= retry {
                retry = now + RETRY;
                wanted.clear(); // Ask again.
            }
            let mut missing = HashSet::new();
            let mut waiting = false;
            let mut note = |unknown: Unknown| {
                waiting = true;
                match unknown {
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
                Ok(Some(state)) => *self.finalized.lock().expect("no panics while held") = state,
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

            // A vote promises that this validator can produce the block later.
            let records = std::mem::take(&mut ledger.records);
            if !records.is_empty() {
                for record in &records {
                    (journal, _) = journal.append(record).await?;
                }
                journal = journal.commit().await?;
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
