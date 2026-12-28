use crate::keys::{Name, PrivateKey, PublicKey, name};
use crate::{
    fetch::{Allowance, Area, Fetch, Index},
    wire::{Content, Have, Key, MAX_REFS, Packet, Record, Signed, block_digest},
};
use bytes::Bytes;
use chimera_hpaxos::{Acceptor, Ballot, Body, Chain, Draft, Graph, Message};
use commonware_codec::EncodeSize as _;
use commonware_cryptography::{Signer as _, sha256::Digest};
use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap},
    time::{Duration, SystemTime},
};
use tracing::{debug, info, warn};

// Limits for each peer per second. The `load` example of `chimera-merge` measures how much correct
// validators need, and what a peer that uses all of it costs.

/// Items accepted.
const SUBMISSIONS: u32 = 1000;
/// Summaries answered.
const SUMMARIES: u32 = 1000;
/// Bytes sent in answers to requests and summaries.
const ANSWERS: u32 = 4 << 20;

/// Bytes sent at once to a validator that is behind, rounded up to whole instances.
const FETCHED: usize = 1 << 20;

/// The replicated application above the lane.
pub trait Application: Send + 'static {
    /// Whether a payload is well formed. Must depend on the arguments alone, since validators
    /// that disagree here cannot exchange votes. Reject invalid state changes on execution.
    fn verify(&self, key: &Key, payload: &[u8]) -> bool;

    /// Builds the next block's payload, or returns `None` when there is nothing to do.
    fn propose(&mut self, key: &Key) -> Option<Bytes>;

    /// The payload that a chain can decide without [`Graph::needed`] shared validators, if they are
    /// needed for others. Never changes.
    fn abort(&self) -> Option<Bytes> {
        None
    }

    /// Accepts an item for a future block.
    fn submit(&mut self, item: Bytes) -> Submission;

    /// Items still waiting for a block. Peers may have missed them, so they are sent again
    /// every round. Return a few at a time.
    fn pending(&self) -> Vec<Bytes>;

    /// Items to send to everyone at every heartbeat, also while nothing waits for a block.
    fn news(&mut self) -> Vec<Bytes> {
        Vec::new()
    }

    /// Whether the blocks that `chain` decided here agree with `next`, which is where the chain says
    /// that it continues. Only asked if it has decided the block there already.
    fn agrees(&self, _chain: Chain, _next: &Key) -> bool {
        true
    }

    /// Applies a chain's next block. Called in height order for each chain this validator
    /// belongs to, and again after a restart, for the blocks that are still in the log.
    fn decided(&mut self, block: Decided);

    /// Replaces everything it knows about `chain` with `state`, which includes the effect of all
    /// blocks below `next`. Follows a call to [`Node::skip`] or [`Node::realign`] if the chain was not
    /// that far or decided other blocks, and comes before any block after a restart.
    fn restore(&mut self, chain: Chain, next: &Key, state: Bytes);
}

/// What became of an item for a future block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Submission {
    /// It is new and valid, and waits for a block.
    New,
    /// It is not needed, for example because it is known already.
    Unneeded,
    /// No correct validator would pass it on. The peer that did is ignored from now on, so this
    /// must not depend on what this validator happens to know.
    Invalid,
}

/// A block decided by one chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decided {
    /// The chain that decided.
    pub chain: Chain,
    /// Height and parent.
    pub key: Key,
    /// Digest of the block.
    pub digest: Digest,
    /// Block contents.
    pub payload: Bytes,
    /// Whether the partner chain is still bound to the same block, given the faults exposed when
    /// this node decided. Validators can see different evidence, so use it to alert operators and
    /// never to change how a block executes.
    pub partner_bound: bool,
}

/// Lane parameters. All but `signer` must match across validators.
#[derive(Clone, Debug)]
pub struct Config {
    /// Separates this lane's signatures from every other use of the keys.
    pub namespace: Vec<u8>,
    /// This validator's key.
    pub signer: PrivateKey,
    /// Validators of both chains. Positions are the indices used by `graph`.
    pub validators: Vec<PublicKey>,
    /// Who belongs to which chain.
    pub graph: Graph,
    /// Parent of the first block.
    pub genesis: Digest,
    /// Length of the first leader round. Should exceed five network delays.
    pub timeout: Duration,
    /// Rounds double in length up to this, then grow by an eighth each. Also the idle sync
    /// interval.
    pub max_timeout: Duration,
    /// Finished heights kept in memory for peers that miss a few messages. Older ones are read
    /// from the log, which keeps at least this many as well.
    pub retention: u64,
}

/// Who receives a packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    /// Every other validator.
    All,
    /// One validator.
    One(Name),
}

/// Effects to carry out, in field order.
#[derive(Debug, Default)]
pub struct Output {
    /// Append these to the log.
    pub records: Vec<Record>,
    /// Make the log durable before sending anything.
    pub sync: bool,
    /// Then send the messages at these positions of the log. The first record ever is at zero.
    pub stored: Vec<(Name, Vec<u64>)>,
    /// Then send these.
    pub packets: Vec<(Target, Packet)>,
    /// Then remove everything before this position from the log.
    pub prune: Option<u64>,
}

struct Instance {
    acceptor: Acceptor<Digest>,
    /// Signed form of every message the acceptor knows.
    signed: HashMap<Digest, Signed>,
    /// For each signer, authentic messages waiting for references or for a later round.
    waiting: Vec<Area>,
    /// Signers that broke the rules. Their messages are only taken in as part of the history of
    /// someone else's.
    distrusted: Vec<bool>,
    round: u64,
    /// When the round ends. `None` while the instance is idle.
    deadline: Option<SystemTime>,
    /// Whether the round has ended, but too few validators have reached it to start the next.
    expired: bool,
    /// When this validator may propose, if it leads the round.
    propose_at: SystemTime,
    /// Highest round each validator reported.
    reported: Vec<u64>,
    /// Round of this validator's last proposal.
    proposed: Option<u64>,
}

/// Whether to take in a message.
enum Verdict {
    /// Yes, after everything it references.
    Adopt,
    /// Only if someone else's message references it, because its signer sent a conflicting one.
    Conflict,
    /// Never. It, or something it references, breaks the rules.
    Invalid(&'static str),
}

impl Instance {
    /// Judges the last message of `history`, which starts with the messages it needs first.
    fn judge(&self, history: &[(Digest, Signed)]) -> Verdict {
        let mut dag = Cow::Borrowed(self.acceptor.dag());
        for (i, (_, signed)) in history.iter().enumerate() {
            let message = to_message(signed);
            let info = match dag.evaluate(message.signer, message.body, &message.refs) {
                Ok(info) => info,
                Err(error) => {
                    debug!(?error, "invalid message");
                    return Verdict::Invalid("invalid message");
                }
            };
            if let Err(why) = dag.check_conduct(&message, &info) {
                return Verdict::Invalid(why);
            }
            if i + 1 < history.len() {
                dag.to_mut().insert(message).expect("just evaluated");
            } else if dag.conflicts(&message, &info) {
                return Verdict::Conflict;
            }
        }
        Verdict::Adopt
    }

    /// Adds a message whose references are known, and returns the vote it calls for.
    fn adopt(&mut self, id: Digest, signed: Signed) -> Option<Draft<Digest>> {
        let draft = self.acceptor.receive(to_message(&signed)).expect("judged");
        self.signed.insert(id, signed);
        for area in &mut self.waiting {
            area.adopted(&id);
        }
        draft
    }

    fn distrust(&mut self, signer: usize) {
        self.distrusted[signer] = true;
        self.waiting[signer].clear();
    }
}

/// What this validator knows about a peer, and how much the peer may still ask for.
struct Peer {
    /// The next height each chain has to decide, according to the peer.
    heights: [u64; 2],
    /// Whether it sent something that correct validators never pass on.
    ignored: bool,
    submissions: Allowance,
    summaries: Allowance,
    answers: Allowance,
}

/// One validator's lane state.
pub struct Node<A> {
    config: Config,
    /// The validators' names, in the same order.
    names: Vec<Name>,
    me: usize,
    app: A,
    instances: BTreeMap<Key, Instance>,
    /// Next undecided instance of each chain this validator belongs to.
    cursors: [Option<Key>; 2],
    peers: Vec<Peer>,
    /// The current attempt to catch up, if this validator is behind.
    fetch: Option<Fetch>,
    /// Whom it asked last.
    asked: usize,
    index: Index,
    /// Where each chain starts after a restart, and the position of the record that says so.
    floors: [Option<(u64, u64)>; 2],
    heartbeat: SystemTime,
    /// Time of the last call that passed one.
    now: SystemTime,
    output: Output,
}

impl<A: Application> Node<A> {
    /// Rebuilds a node from its log, which is empty on first start. `first` is the position of
    /// the first record in `log`. It is above zero once old records have been removed.
    ///
    /// # Panics
    ///
    /// If the signer is not a validator, or the log is not from this node.
    pub fn new(config: Config, app: A, first: u64, log: Vec<Record>, now: SystemTime) -> Self {
        let public = config.signer.public_key();
        let me = config.validators.iter().position(|v| *v == public).expect("not a validator");
        assert!(config.graph.is_acceptor(me), "validator belongs to neither chain");
        let start = Key { height: 1, parent: config.genesis };
        let cursors = Chain::ALL.map(|c| config.graph.is_member(c, me).then_some(start));
        let peer = |_| Peer {
            heights: [0; 2],
            ignored: false,
            submissions: Allowance::new(SUBMISSIONS, now),
            summaries: Allowance::new(SUMMARIES, now),
            answers: Allowance::new(ANSWERS, now),
        };
        let peers = (0..config.validators.len()).map(peer).collect();
        let names = config.validators.iter().map(name).collect();
        let mut node = Self {
            config,
            names,
            me,
            app,
            instances: BTreeMap::new(),
            cursors,
            peers,
            fetch: None,
            asked: me,
            index: Index::new(first),
            floors: [None; 2],
            heartbeat: now,
            now,
            output: Output::default(),
        };
        node.open(start);
        let mut skips = [None, None];
        let mut messages = Vec::new();
        for record in log {
            let position = node.index.append(&record);
            match record {
                Record::Message(signed) => messages.push(signed),
                Record::Skip { chain, next, state } => {
                    skips[chain.index()] = Some((position, next, state));
                }
            }
        }
        // Each chain starts where its last skip says, since what comes before may be gone.
        for (chain, skip) in Chain::ALL.into_iter().zip(skips) {
            if let Some((position, next, state)) = skip {
                node.floors[chain.index()] = Some((next.height, position));
                node.jump(chain, next, state);
            }
        }
        // One chain may have taken part in instances that the other has yet to reach. The skip
        // passes over them, but the votes there must not be forgotten.
        let low = node.active().iter().map(|key| key.height).min().expect("in a chain");
        for signed in messages.iter().filter(|signed| signed.key.height >= low) {
            node.open(signed.key);
        }
        // A crash can cut off the message for whose sake a conflicting one was taken in. Then
        // nothing relied on it yet, so set it aside until something does.
        let mut aside: BTreeMap<Key, Area> = BTreeMap::new();
        for signed in messages {
            let key = signed.key;
            // Finished instances may have been dropped again during replay.
            let Some(instance) = node.instances.get_mut(&key) else { continue };
            let (id, signer) = (signed.id(), signed.signer);
            if instance.signed.contains_key(&id) {
                continue;
            }
            let area = aside.entry(key).or_default();
            area.insert(id, signed, &instance.signed);
            let history = area.history(id, &instance.signed).expect("log out of order");
            if signer as usize != me && matches!(instance.judge(&history), Verdict::Conflict) {
                continue;
            }
            for (id, signed) in history {
                if let Content::Proposal { round, .. } = signed.content {
                    instance.round = instance.round.max(round);
                    if signed.signer as usize == me {
                        instance.proposed = instance.proposed.max(Some(round));
                    }
                }
                area.adopted(&id);
                // A vote drafted here is either next in the log or was never sent.
                let _ = instance.adopt(id, signed);
            }
            node.advance(key);
        }
        for key in node.instances.keys().copied().collect::<Vec<_>>() {
            let instance = node.instances.get_mut(&key).expect("listed");
            instance.acceptor.enter(instance.round);
            let draft = instance.acceptor.poll();
            node.vote(key, draft);
            node.advance(key);
        }
        node.prune();
        node
    }

    /// The application.
    pub fn app(&self) -> &A {
        &self.app
    }

    /// Effects since the last call.
    pub fn take_output(&mut self) -> Output {
        std::mem::take(&mut self.output)
    }

    /// Height and parent of the next block `chain` has to decide, if this validator is in it.
    pub fn cursor(&self, chain: Chain) -> Option<Key> {
        self.cursors[chain.index()]
    }

    /// Accepts an item from a local user.
    pub fn submit(&mut self, item: Bytes, now: SystemTime) -> bool {
        let new = self.app.submit(item.clone()) == Submission::New;
        if new {
            self.broadcast(Packet::Submit(item));
            self.tick(now);
        }
        new
    }

    /// Makes `next` the block at which `chain` continues after a restart, and removes the blocks
    /// that no chain needs any more from the log. If this validator is not that far yet, it
    /// continues there right away. Does nothing if it is not in the chain, or has done this for
    /// the same or a later block.
    ///
    /// The caller must have proof that the chain decided the block below `next`, and that the
    /// blocks up to it have the effect `state`. This validator never votes again on blocks that
    /// it skipped or removed, so what it said about them before stays true.
    pub fn skip(&mut self, chain: Chain, next: Key, state: Bytes, now: SystemTime) {
        let i = chain.index();
        if self.cursors[i].is_some() && self.floors[i].map_or(1, |(h, _)| h) < next.height {
            let jumped = self.jump(chain, next, state.clone());
            // It has to be in the log before any vote on what follows a jump. Otherwise a restart
            // would not find the instances of those votes, and forget them.
            let position = self.record(Record::Skip { chain, next, state });
            self.output.sync = true;
            self.floors[i] = Some((next.height, position));
            self.prune();
            if jumped {
                info!(?chain, height = next.height, "skipped blocks");
                self.fetch = None;
                for key in self.active() {
                    self.announce(key, Target::All, false);
                }
            }
        }
        self.tick(now);
    }

    /// Continues `chain` at `next` if it is not that far yet, or if it decided other blocks here than
    /// the chain itself says. Unlike [`Self::skip`], this removes nothing, and has to be repeated after
    /// a restart.
    ///
    /// The caller must have proof that the chain continues there. Votes stay true, because this
    /// validator remembers all of them from where the chain would start after a restart.
    pub fn realign(&mut self, chain: Chain, next: Key, state: Bytes, now: SystemTime) {
        if self.jump(chain, next, state) {
            info!(?chain, height = next.height, "continues where the chain says");
            self.fetch = None;
            for key in self.active() {
                self.announce(key, Target::All, false);
            }
        }
        self.tick(now);
    }

    /// Where the lane may have to go back to, if chains can settle a block without it. Everything
    /// from there on has to stay in memory.
    fn fixed(&self) -> u64 {
        if self.app.abort().is_none() {
            return u64::MAX;
        }
        let own = Chain::ALL.map(Chain::index).into_iter().filter(|i| self.cursors[*i].is_some());
        own.map(|i| self.floors[i].map_or(1, |(height, _)| height)).min().unwrap_or(u64::MAX)
    }

    /// Removes what a restart does not need from the log, except for a few blocks that peers may
    /// ask for. As long as one of this validator's chains needs a block, all of it stays. So a
    /// chain that was down for long gets what it missed from its own validators.
    fn prune(&mut self) {
        let own = Chain::ALL.map(Chain::index).into_iter().filter(|i| self.cursors[*i].is_some());
        let floors = own.map(|i| self.floors[i].unwrap_or((1, u64::MAX)));
        let (low, skip) = floors.fold((u64::MAX, u64::MAX), |a, b| (a.0.min(b.0), a.1.min(b.1)));
        let message = self.index.prune(low.saturating_sub(self.config.retention));
        self.output.prune = Some(message.min(skip));
    }

    /// Moves a chain ahead or to the blocks that it says it decided, and returns whether it did.
    fn jump(&mut self, chain: Chain, next: Key, state: Bytes) -> bool {
        let stays =
            |key: Key| key == next || key.height > next.height && self.app.agrees(chain, &next);
        if self.cursors[chain.index()].is_none_or(stays) {
            return false;
        }
        self.cursors[chain.index()] = Some(next);
        self.open(next);
        self.app.restore(chain, &next, state);
        // Nobody will finish the instances that were skipped.
        let low = self.active().iter().map(|k| k.height).min().unwrap_or(0).min(self.fixed());
        self.instances.retain(|key, _| key.height >= low);
        // The partner chain may have finished this height already.
        self.advance(next);
        true
    }

    fn record(&mut self, record: Record) -> u64 {
        let position = self.index.append(&record);
        self.output.records.push(record);
        position
    }

    /// Handles a packet from an authenticated peer.
    pub fn receive(&mut self, from: &Name, packet: Packet, now: SystemTime) {
        let Some(peer) = self.names.iter().position(|v| v == from) else { return };
        let limits = &mut self.peers[peer];
        if limits.ignored {
            return;
        }
        // From here on, always end with a tick. Otherwise `next_tick` skips what became due.
        self.now = now;
        match packet {
            Packet::Message(signed) => self.on_message(from, peer, signed),
            Packet::Have(have) => {
                if limits.summaries.any(now) && limits.answers.any(now) {
                    limits.summaries.spend(1);
                    let before = self.output.packets.len();
                    self.on_have(from, peer, have, now);
                    let answers = self.output.packets[before..].iter();
                    let answers = answers.filter(|(target, _)| *target != Target::All);
                    self.peers[peer].answers.spend(answers.map(|(_, p)| p.encode_size()).sum());
                }
            }
            Packet::Request(key, ids) => {
                if let Some(instance) = self.instances.get(&key) {
                    let known = ids.iter().filter_map(|id| instance.signed.get(id));
                    for signed in known {
                        if !limits.answers.any(now) {
                            break; // The peer asks again.
                        }
                        let packet = Packet::Message(signed.clone());
                        limits.answers.spend(packet.encode_size());
                        self.output.packets.push((Target::One(*from), packet));
                    }
                }
            }
            Packet::Fetch(height) => {
                if limits.summaries.any(now) && limits.answers.any(now) {
                    limits.summaries.spend(1);
                    let (positions, bytes) = self.index.from(height, FETCHED);
                    limits.answers.spend(bytes);
                    self.output.stored.push((*from, positions));
                    // Says how far this validator is, and that the answer ends here.
                    let newest = self.active().into_iter().max_by_key(|key| key.height);
                    self.announce(newest.expect("in a chain"), Target::One(*from), true);
                }
            }
            Packet::Submit(item) => {
                if limits.submissions.any(now) {
                    limits.submissions.spend(1);
                    if self.app.submit(item) == Submission::Invalid {
                        warn!(?from, "invalid item, ignoring this peer from now on");
                        limits.ignored = true;
                    }
                }
            }
        }
        self.tick(now);
    }

    /// When [`Self::tick`] must be called next.
    pub fn next_tick(&self) -> SystemTime {
        self.active()
            .iter()
            .filter_map(|key| {
                let instance = &self.instances[key];
                let waits = self.leader(key.height, instance.round) == self.me
                    && instance.proposed < Some(instance.round)
                    && instance.propose_at > self.now;
                instance.deadline.map(|d| if waits { d.min(instance.propose_at) } else { d })
            })
            .chain(self.fetch.as_ref().map(|fetch| fetch.deadline))
            .fold(self.heartbeat, SystemTime::min)
    }

    /// Starts and expires leader rounds.
    pub fn tick(&mut self, now: SystemTime) {
        self.now = now;
        if self.heartbeat <= now {
            self.heartbeat = now + self.config.max_timeout;
            for key in self.active() {
                self.announce(key, Target::All, false);
            }
            for item in self.app.news() {
                self.broadcast(Packet::Submit(item));
            }
        }
        for key in self.active() {
            let round = self.instances[&key].round;
            let length = self.round_length(round);
            let instance = self.instances.get_mut(&key).expect("open instance");
            let Some(deadline) = instance.deadline else {
                if !self.app.pending().is_empty()
                    || !instance.signed.is_empty()
                    || instance.waiting.iter().any(|area| !area.is_empty())
                {
                    self.enter(key, round, now);
                } else {
                    self.propose(key);
                }
                continue;
            };
            let late = deadline <= now;
            instance.expired |= late;
            // Nobody runs ahead alone. Its votes would then not count toward the others' ballots.
            let joined = joint_round(&self.config.graph, &instance.reported) >= round;
            if instance.expired && joined {
                self.enter(key, round + 1, now);
            } else if late {
                instance.deadline = Some(now + length);
                self.remind(key);
            } else {
                self.propose(key);
            }
        }
        self.catch_up();
    }

    /// Asks a peer for the next blocks if this validator is behind. Peers take turns, so that
    /// faulty ones cannot hold it up for long.
    fn catch_up(&mut self) {
        let behind = Chain::ALL.into_iter().filter(|c| self.ahead(*c).next().is_some());
        let height = |chain: &Chain| self.cursors[chain.index()].map(|key| key.height);
        let Some(chain) = behind.min_by_key(height) else {
            self.fetch = None;
            return;
        };
        let key = self.cursors[chain.index()].expect("is behind");
        if let Some(fetch) = &self.fetch
            && self.now < fetch.deadline
            && !(fetch.answered && fetch.key != key)
        {
            return;
        }
        let (n, asked) = (self.peers.len(), self.asked);
        let turn = |peer: &usize| (peer + n - asked - 1) % n;
        let peer = self.ahead(chain).min_by_key(turn).expect("is behind");
        debug!(height = key.height, peer, "catching up");
        self.asked = peer;
        self.fetch = Some(Fetch::new(peer, key, self.now + self.config.timeout));
        let target = Target::One(self.names[peer]);
        self.output.packets.push((target, Packet::Fetch(key.height)));
    }

    /// Peers that say `chain` has decided more than one block that this validator, a member, has
    /// not. The messages for a single one are usually on their way already.
    fn ahead(&self, chain: Chain) -> impl Iterator<Item = usize> {
        let next = self.cursors[chain.index()].map(|key| key.height.saturating_add(1));
        let peers = self.peers.iter().enumerate();
        let ahead = peers.filter(move |(i, peer)| {
            next.is_some_and(|next| peer.heights[chain.index()] > next)
                && self.config.graph.is_member(chain, *i)
                && !peer.ignored
        });
        ahead.map(|(i, _)| i)
    }

    /// Whether correct peers are far ahead of this instance. Then [`Self::catch_up`] gets
    /// everything, and there is no need to ask all of them about it.
    fn passed(&self, key: Key) -> bool {
        let graph = &self.config.graph;
        let passed = |c: &Chain| self.ahead(*c).count() > graph.faults(*c);
        Chain::ALL.iter().any(|c| self.cursors[c.index()] == Some(key) && passed(c))
    }

    /// The instances this validator's own chains are working on.
    fn active(&self) -> Vec<Key> {
        let mut keys: Vec<Key> = self.cursors.iter().flatten().copied().collect();
        keys.dedup();
        keys
    }

    fn open(&mut self, key: Key) {
        let (me, graph, n) = (self.me, &self.config.graph, self.config.validators.len());
        let acceptor = || {
            let acceptor = Acceptor::new(me, graph.clone());
            match self.app.abort() {
                Some(payload) => acceptor.aborting(block_digest(&key, &payload)),
                None => acceptor,
            }
        };
        self.instances.entry(key).or_insert_with(|| Instance {
            acceptor: acceptor(),
            signed: HashMap::new(),
            waiting: (0..n).map(|_| Area::default()).collect(),
            // Everything this validator signed is in its log already.
            distrusted: (0..n).map(|i| i == me).collect(),
            round: 0,
            deadline: None,
            expired: false,
            propose_at: SystemTime::UNIX_EPOCH,
            reported: vec![0; n],
            proposed: None,
        });
    }

    fn leader(&self, height: u64, round: u64) -> usize {
        (height.wrapping_add(round) % self.config.validators.len() as u64) as usize
    }

    /// Rounds never stop growing, so in the end they are long enough for any network delay and
    /// for any head start that some validators have.
    fn round_length(&self, round: u64) -> Duration {
        const LONGEST: Duration = Duration::from_secs(365 * 24 * 60 * 60);
        let mut length = self.config.timeout;
        for _ in 0..round {
            if length >= LONGEST {
                return LONGEST;
            }
            length = if length < self.config.max_timeout {
                (length * 2).min(self.config.max_timeout)
            } else {
                length + (length / 8).max(Duration::from_nanos(1))
            };
        }
        length
    }

    fn enter(&mut self, key: Key, round: u64, now: SystemTime) {
        let length = self.round_length(round);
        let me = self.me;
        let instance = self.instances.get_mut(&key).expect("open instance");
        debug!(height = key.height, round, "entering round");
        instance.round = round;
        instance.acceptor.enter(round);
        instance.reported[me] = round;
        instance.deadline = Some(now + length);
        instance.expired = false;
        // A later leader first waits for the votes that others cast before they got here.
        instance.propose_at = if round == 0 { now } else { now + length / 4 };
        if round > 0 && !self.passed(key) {
            self.remind(key);
        }
        self.settle(key);
        self.propose(key);
    }

    /// Repeats what peers may have missed.
    fn remind(&mut self, key: Key) {
        self.announce(key, Target::All, false);
        for item in self.app.pending() {
            self.broadcast(Packet::Submit(item));
        }
    }

    fn announce(&mut self, key: Key, target: Target, reply: bool) {
        let instance = &self.instances[&key];
        let mut tips = instance.acceptor.proposal_refs();
        tips.truncate(MAX_REFS);
        let heights = self.cursors.map(|cursor| cursor.map_or(0, |key| key.height));
        let have = Have { key, round: instance.round, tips, heights, reply };
        self.output.packets.push((target, Packet::Have(have)));
    }

    fn broadcast(&mut self, packet: Packet) {
        self.output.packets.push((Target::All, packet));
    }

    fn request(&mut self, to: &Name, key: Key, mut ids: Vec<Digest>) {
        ids.sort_unstable();
        ids.dedup();
        ids.truncate(MAX_REFS);
        if !ids.is_empty() {
            self.output.packets.push((Target::One(*to), Packet::Request(key, ids)));
        }
    }

    fn on_message(&mut self, from: &Name, peer: usize, signed: Signed) {
        let key = signed.key;
        if self.instances.contains_key(&key)
            && let Some(fetch) = self.fetch.as_mut().filter(|fetch| fetch.peer == peer)
        {
            fetch.hold(signed.id(), &signed);
        }
        let (mut arrived, mut missing) = (vec![(peer, signed)], Vec::new());
        while let Some((peer, signed)) = arrived.pop() {
            for id in self.take_in(peer, signed) {
                let fetch = self.fetch.as_ref();
                match fetch.and_then(|fetch| Some((fetch.peer, fetch.held(&id)?.clone()))) {
                    Some(held) => arrived.push(held),
                    None => missing.push(id),
                }
            }
        }
        self.request(from, key, missing);
    }

    /// Handles a message that came from `peer`, and returns which messages it still needs.
    fn take_in(&mut self, peer: usize, signed: Signed) -> Vec<Digest> {
        let key = signed.key;
        let Some(instance) = self.instances.get(&key) else { return vec![] };
        let (id, signer) = (signed.id(), signed.signer as usize);
        if instance.signed.contains_key(&id) {
            return vec![];
        }
        // Hold it for every signer whose messages need it, and for its own unless that broke the
        // rules or this is a proposal from far ahead.
        let n = self.config.validators.len();
        let mut areas: Vec<usize> = (0..n).filter(|&i| instance.waiting[i].wants(&id)).collect();
        let far = instance.round.saturating_add(n as u64);
        let mut conflict = false;
        let early = matches!(signed.content, Content::Proposal { round, .. } if round > far);
        if signer < n
            && !early
            && !instance.distrusted[signer]
            && !instance.waiting[signer].contains(&id)
            && !areas.contains(&signer)
        {
            let ready = signed.refs.iter().all(|r| instance.signed.contains_key(r));
            let judged = ready.then(|| instance.judge(&[(id, signed.clone())]));
            conflict = matches!(judged, Some(Verdict::Conflict));
            if !conflict {
                areas.push(signer);
            }
        }
        if areas.is_empty() && !conflict {
            return vec![];
        }
        let public = self.config.validators.get(signer);
        if !public.is_some_and(|public| signed.verify(&self.config.namespace, public)) {
            warn!(peer, "forged message, ignoring this peer from now on");
            self.peers[peer].ignored = true;
            self.fetch.take_if(|fetch| fetch.peer == peer);
            return vec![];
        }
        let valid = match &signed.content {
            Content::Proposal { round, payload } => {
                self.leader(key.height, *round) == signer && self.app.verify(&key, payload)
            }
            Content::Vote => true,
        };
        let instance = self.instances.get_mut(&key).expect("checked");
        if !valid {
            // Whoever references it broke the rules as well.
            debug!(signer, "rejected proposal");
            instance.distrust(signer);
            areas.into_iter().for_each(|i| instance.distrust(i));
            return vec![];
        }
        if conflict {
            instance.distrust(signer);
        }
        for i in &areas {
            instance.waiting[*i].insert(id, signed.clone(), &instance.signed);
        }
        // With a gap below it, it cannot complete anything.
        let gap = |i: &usize| signed.refs.iter().any(|r| instance.waiting[*i].wants(r));
        if areas.iter().any(|i| !gap(i)) {
            self.settle(key);
        }
        let Some(instance) = self.instances.get(&key) else { return vec![] };
        let missing = |r: &&Digest| areas.iter().any(|i| instance.waiting[*i].wants(r));
        signed.refs.iter().filter(missing).copied().collect()
    }

    fn on_have(&mut self, from: &Name, peer: usize, have: Have, now: SystemTime) {
        let key = have.key;
        self.peers[peer].heights = have.heights;
        if have.reply
            && let Some(fetch) = self.fetch.as_mut().filter(|fetch| fetch.peer == peer)
        {
            fetch.answered = true;
        }
        // If the peer is far behind, tell it. It then asks for whole blocks.
        let mut replied = have.reply;
        for chain in Chain::ALL {
            if let Some(next) = self.cursors[chain.index()]
                && !replied
                && have.heights[chain.index()] == key.height
                && next.height > key.height.saturating_add(1)
            {
                self.announce(next, Target::One(*from), true);
                replied = true;
            }
        }
        let Some(instance) = self.instances.get_mut(&key) else { return };
        instance.reported[peer] = instance.reported[peer].max(have.round);
        let round = joint_round(&self.config.graph, &instance.reported);
        let jump = (round > instance.round).then_some(round);

        // Ask again for every gap, since earlier requests or replies may have been lost.
        let instance = &self.instances[&key];
        // Every signer gets the same share, so that no one crowds out the others.
        let share = MAX_REFS / (self.config.validators.len() + 1);
        let held = |id: &Digest| instance.waiting.iter().any(|area| area.contains(id));
        let new = |id: &&Digest| !instance.signed.contains_key(id) && !held(id);
        let mut wanted: Vec<Digest> = have.tips.iter().filter(new).take(share).copied().collect();
        wanted.extend(instance.waiting.iter().flat_map(|area| area.wanted().take(share)));
        self.request(from, key, wanted);
        let instance = &self.instances[&key];
        let behind = have.round < instance.round
            || instance.acceptor.proposal_refs().iter().any(|t| !have.tips.contains(t));
        if behind && !replied {
            self.announce(key, Target::One(*from), true);
        }
        if let Some(round) = jump {
            self.enter(key, round, now);
        }
    }

    /// Takes in every waiting message whose references are known, voting as needed.
    fn settle(&mut self, key: Key) {
        let mut signer = 0;
        while let Some(instance) = self.instances.get_mut(&key)
            && signer < instance.waiting.len()
        {
            let area = &instance.waiting[signer];
            let ready = area.complete(signer as u32, instance.round, &instance.signed);
            let Some(history) = ready else {
                signer += 1;
                continue;
            };
            match instance.judge(&history) {
                Verdict::Adopt => {
                    // Vote only once all of it is in.
                    let mut draft = None;
                    for (id, signed) in history {
                        draft = instance.adopt(id, signed.clone());
                        let record = Record::Message(signed);
                        self.index.append(&record);
                        self.output.records.push(record);
                    }
                    self.vote(key, draft);
                    signer = 0; // This may have completed anyone's history.
                }
                Verdict::Conflict => {
                    warn!(signer, "validator sent conflicting messages");
                    instance.distrust(signer);
                }
                Verdict::Invalid(why) => {
                    warn!(signer, why, "validator broke the rules");
                    instance.distrust(signer);
                }
            }
        }
        // Messages can show that others are in a later round, whose proposals wait until this
        // validator gets there.
        if let Some(instance) = self.instances.get_mut(&key) {
            for (i, area) in instance.waiting.iter().enumerate() {
                instance.reported[i] = instance.reported[i].max(area.reached(i as u32));
            }
            let round = joint_round(&self.config.graph, &instance.reported);
            if round > instance.round {
                self.enter(key, round, self.now); // Continues here.
                return;
            }
        }
        self.advance(key);
    }

    /// Signs, records and queues a vote. The engine makes it durable before it is sent.
    fn vote(&mut self, key: Key, mut draft: Option<Draft<Digest>>) {
        while let Some(Draft { refs }) = draft {
            draft = self.publish(key, Content::Vote, refs);
        }
    }

    fn publish(&mut self, key: Key, content: Content, refs: Vec<Digest>) -> Option<Draft<Digest>> {
        let Config { namespace, signer, .. } = &self.config;
        let signed = Signed::sign(namespace, signer, self.me as u32, key, content, refs);
        let message = to_message(&signed);
        let instance = self.instances.get_mut(&key).expect("open instance");
        debug_assert!(
            matches!(instance.judge(&[(message.id, signed.clone())]), Verdict::Adopt),
            "own message breaks the rules"
        );
        instance.signed.insert(message.id, signed.clone());
        let draft = instance.acceptor.sent(message).expect("own message is valid");
        self.record(Record::Message(signed.clone()));
        self.output.sync = true;
        self.broadcast(Packet::Message(signed));
        draft
    }

    fn propose(&mut self, key: Key) {
        let Some(instance) = self.instances.get(&key) else { return };
        let round = instance.round;
        if self.leader(key.height, round) != self.me
            || instance.proposed >= Some(round)
            || instance.propose_at > self.now
        {
            return;
        }
        let dag = instance.acceptor.dag();
        let open: Vec<Chain> =
            Chain::ALL.into_iter().filter(|c| dag.decision(*c).is_none()).collect();
        let turn = turn(round, self.config.validators.len() as u64);
        let Some(target) = open.get(turn % open.len().max(1)) else { return };
        let payload_of = |value: Digest| {
            dag.messages().iter().find_map(|m| match m.body {
                Body::Proposal(ballot) if ballot.value == value => payload(&instance.signed[&m.id]),
                _ => None,
            })
        };
        let payload = match dag.required_value(*target) {
            Some(value) => payload_of(value),
            None => self
                .app
                .propose(&key)
                .or_else(|| dag.highest_ballot().and_then(|ballot| payload_of(ballot.value))),
        };
        let Some(payload) = payload else { return };
        let ballot = Ballot { round, value: block_digest(&key, &payload) };
        let refs = instance.acceptor.proposal_refs();
        if dag.evaluate(self.me, Body::Proposal(ballot), &refs).is_err() {
            return; // Something at least as high is already known.
        }
        self.instances.get_mut(&key).expect("checked").proposed = Some(round);
        let draft = self.publish(key, Content::Proposal { round, payload }, refs);
        self.vote(key, draft);
        self.advance(key);
    }

    /// Hands new decisions to the application and opens the next height.
    fn advance(&mut self, key: Key) {
        let Some(instance) = self.instances.get(&key) else { return };
        let dag = instance.acceptor.dag();
        let mut blocks = Vec::new();
        for chain in Chain::ALL {
            if self.cursors[chain.index()] == Some(key)
                && let Some(outcome) = dag.decision(chain)
            {
                let ballot = Body::Proposal(outcome.ballot);
                let proposal = dag.messages().iter().find(|m| m.body == ballot);
                let id = proposal.expect("decision has a proposal").id;
                blocks.push(Decided {
                    chain,
                    key,
                    digest: outcome.ballot.value,
                    payload: payload(&instance.signed[&id]).expect("is a proposal"),
                    partner_bound: outcome.partner_bound,
                });
            }
        }
        if blocks.is_empty() {
            return;
        }
        for block in blocks {
            info!(chain = ?block.chain, height = key.height, block = ?block.digest, "decided");
            let next = Key { height: key.height + 1, parent: block.digest };
            self.cursors[block.chain.index()] = Some(next);
            self.open(next);
            self.app.decided(block);
        }
        let low = self.active().iter().map(|k| k.height).min().unwrap_or(0);
        let (retention, fixed) = (self.config.retention, self.fixed());
        self.instances.retain(|k, instance| {
            let done = Chain::ALL.iter().all(|c| instance.acceptor.dag().decision(*c).is_some());
            !done || k.height.saturating_add(retention) >= low || k.height >= fixed
        });
        for next in self.active().into_iter().filter(|k| k.height > key.height) {
            if self.instances[&next].signed.is_empty() {
                // Catch up at once if peers are already further along.
                if !self.passed(next) {
                    self.announce(next, Target::All, false);
                }
            } else {
                // The partner chain may have finished this height already.
                self.advance(next);
            }
        }
    }
}

/// Alternates between the chains that rounds serve. After `n` rounds each leader serves the other
/// chain, so neither depends on just some of the leaders.
fn turn(round: u64, n: u64) -> usize {
    (round / n + round % n) as usize
}

fn payload(signed: &Signed) -> Option<Bytes> {
    match &signed.content {
        Content::Proposal { payload, .. } => Some(payload.clone()),
        Content::Vote => None,
    }
}

fn to_message(signed: &Signed) -> Message<Digest> {
    let body = match &signed.content {
        Content::Proposal { round, payload } => {
            Body::Proposal(Ballot { round: *round, value: block_digest(&signed.key, payload) })
        }
        Content::Vote => Body::Vote,
    };
    Message { id: signed.id(), signer: signed.signer as usize, body, refs: signed.refs.clone() }
}

/// Highest round that more validators than either chain's fault limit have reached.
///
/// Requiring both chains keeps a captured partner from dragging a healthy chain through rounds.
/// A dead partner does not block it, because honest shared validators report for both.
fn joint_round(graph: &Graph, reported: &[u64]) -> u64 {
    Chain::ALL
        .into_iter()
        .map(|chain| {
            let mut rounds: Vec<u64> = (0..reported.len())
                .filter(|&i| graph.is_member(chain, i))
                .map(|i| reported[i])
                .collect();
            rounds.sort_unstable_by(|a, b| b.cmp(a));
            rounds[graph.faults(chain)]
        })
        .min()
        .expect("two chains")
}

#[cfg(test)]
mod tests {
    use super::turn;

    #[test]
    fn every_leader_serves_both_chains() {
        for n in 1..12 {
            for leader in 0..n {
                assert_ne!(turn(leader, n) % 2, turn(leader + n, n) % 2, "{leader} of {n}");
            }
        }
    }
}
