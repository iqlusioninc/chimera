//! A base chain: an account ledger ordered by the chain's own Simplex consensus.
use crate::{
    merger::Merger,
    tx::{Asset, Block, Claim, Join, Request, Scheme, Transfer},
};
use chimera_lane::{Chain, Mailbox};
use commonware_actor::Feedback;
use commonware_codec::Encode as _;
use commonware_consensus::{
    Automaton, CertifiableAutomaton, Relay, Reporter,
    simplex::{
        Plan,
        types::{Activity, Context, Finalization},
    },
};
use commonware_cryptography::{Hasher as _, Sha256, ed25519::PublicKey, sha256::Digest};
use commonware_utils::channel::oneshot;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::{Arc, Mutex, MutexGuard},
};

/// Accounts after some block.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// Balances.
    pub balances: BTreeMap<PublicKey, u64>,
    /// Accounts frozen by a merge, and the request that froze them.
    pub locks: BTreeMap<PublicKey, Digest>,
    /// Merged blocks up to this lane height have been applied.
    pub lane_height: u64,
    joined: BTreeSet<Digest>,
    nonces: BTreeMap<PublicKey, u64>,
}

impl State {
    /// Balance of `account`.
    pub fn balance(&self, account: &PublicKey) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    /// Applies a payment, or changes nothing if it is invalid.
    pub fn transfer(&mut self, asset: Asset, t: &Transfer) -> bool {
        let nonce = self.nonces.get(&t.from).copied().unwrap_or(0);
        let (from, to) = (self.balance(&t.from), self.balance(&t.to));
        let locked = self.locks.contains_key(&t.from) || self.locks.contains_key(&t.to);
        if t.asset != asset || t.nonce != nonce || locked || from < t.amount || !t.verify() {
            return false;
        }
        let Some(to) = to.checked_add(t.amount) else { return false };
        self.nonces.insert(t.from.clone(), nonce + 1);
        if t.from != t.to {
            self.balances.insert(t.from.clone(), from - t.amount);
            self.balances.insert(t.to.clone(), to);
        }
        true
    }

    /// Commits to a merge, locking this chain's side of its footprint.
    pub fn join(&mut self, asset: Asset, request: &Request) -> Option<Join> {
        let id = request.id();
        let own: Vec<PublicKey> = request
            .footprint()
            .into_iter()
            .filter(|(a, _)| *a == asset)
            .map(|(_, account)| account)
            .collect();
        if self.joined.contains(&id)
            || own.iter().any(|a| self.locks.contains_key(a))
            || !request.verify()
        {
            return None;
        }
        self.joined.insert(id);
        self.locks.extend(own.iter().map(|a| (a.clone(), id)));
        let locked = own.into_iter().map(|a| (a.clone(), self.balance(&a))).collect();
        Some(Join { request: request.clone(), locked })
    }
}

/// Block bodies and queued transactions. Stands in for a chain's gossip, and is shared in memory
/// by all of its validators.
#[derive(Clone, Default)]
pub struct Gossip(Arc<Mutex<Queues>>);

#[derive(Default)]
struct Queues {
    blocks: HashMap<Digest, Block>,
    transfers: Vec<Transfer>,
    requests: Vec<Request>,
}

impl Gossip {
    fn lock(&self) -> MutexGuard<'_, Queues> {
        self.0.lock().expect("no panics while held")
    }

    /// Queues a payment.
    pub fn transfer(&self, transfer: Transfer) {
        self.lock().transfers.push(transfer);
    }

    /// Queues a merge request.
    pub fn request(&self, request: Request) {
        self.lock().requests.push(request);
    }

    fn block(&self, digest: &Digest) -> Option<Block> {
        self.lock().blocks.get(digest).cloned()
    }
}

struct Inner {
    states: HashMap<Digest, State>,
    finalized: Digest,
}

/// One validator of a base chain.
#[derive(Clone)]
pub struct Base {
    chain: Chain,
    gossip: Gossip,
    merger: Merger,
    lane: Mailbox,
    inner: Arc<Mutex<Inner>>,
}

/// Digest of a chain's empty first block.
pub fn genesis(chain: Chain) -> Digest {
    Sha256::hash(&[b"chimera-merge-genesis", &[chain.index() as u8]])
}

impl Base {
    /// Creates a validator with initial balances.
    pub fn new(
        chain: Chain,
        balances: BTreeMap<PublicKey, u64>,
        gossip: Gossip,
        merger: Merger,
        lane: Mailbox,
    ) -> Self {
        let genesis = genesis(chain);
        let states = HashMap::from([(genesis, State { balances, ..State::default() })]);
        let inner = Arc::new(Mutex::new(Inner { states, finalized: genesis }));
        Self { chain, gossip, merger, lane, inner }
    }

    /// Accounts after the last finalized block, once this validator can compute them.
    pub fn finalized(&self) -> Option<State> {
        let digest = self.inner.lock().expect("no panics while held").finalized;
        self.state(digest)
    }

    /// Accounts after a block, or `None` if it is invalid or runs ahead of the local lane.
    fn state(&self, digest: Digest) -> Option<State> {
        let mut inner = self.inner.lock().expect("no panics while held");
        let mut path = Vec::new();
        let mut cursor = digest;
        while !inner.states.contains_key(&cursor) {
            let block = self.gossip.block(&cursor)?;
            path.push(cursor);
            cursor = block.parent;
        }
        let mut state = inner.states[&cursor].clone();
        for digest in path.into_iter().rev() {
            state = self.execute(state, &self.gossip.block(&digest)?)?;
            inner.states.insert(digest, state.clone());
        }
        Some(state)
    }

    fn execute(&self, mut state: State, block: &Block) -> Option<State> {
        let asset = Asset::from(self.chain);
        if block.chain != asset || !self.settle(&mut state, block.lane_height) {
            return None;
        }
        let history = self.merger.history(self.chain);
        let valid = block.transfers.iter().all(|t| state.transfer(asset, t))
            && block.joins.iter().all(|join| {
                // Joining after the merge was settled would lock the accounts forever.
                !history.settled(&join.request.id(), block.lane_height)
                    && state.join(asset, &join.request).as_ref() == Some(join)
            });
        valid.then_some(state)
    }

    /// Applies this chain's half of the merged blocks up to `height`, and unlocks.
    fn settle(&self, state: &mut State, height: u64) -> bool {
        let history = self.merger.history(self.chain);
        if height < state.lane_height || height > history.height {
            return false;
        }
        let asset = Asset::from(self.chain);
        for (_, resolution) in history.resolutions.range(state.lane_height + 1..height + 1) {
            let State { balances, locks, .. } = state;
            locks.retain(|account, request| {
                if *request != resolution.request {
                    return true;
                }
                if let Some(writes) = &resolution.writes {
                    let balance = writes[&(asset, account.clone())];
                    balances.insert(account.clone(), balance);
                }
                false
            });
        }
        state.lane_height = height;
        true
    }

    fn build(&self, parent: Digest) -> Option<Digest> {
        let mut state = self.state(parent)?;
        let history = self.merger.history(self.chain);
        let lane_height = history.height;
        if !self.settle(&mut state, lane_height) {
            return None;
        }
        let asset = Asset::from(self.chain);
        let mut gossip = self.gossip.lock();
        let transfers =
            gossip.transfers.iter().filter(|t| state.transfer(asset, t)).cloned().collect();
        let joins = gossip
            .requests
            .iter()
            .filter(|r| !history.settled(&r.id(), lane_height))
            .filter_map(|r| state.join(asset, r))
            .collect();
        let block = Block { chain: asset, parent, lane_height, transfers, joins };
        let digest = block.digest();
        gossip.blocks.insert(digest, block);
        Some(digest)
    }

    /// Turns newly finalized joins into claims for the lane, which starts the merged block.
    fn finalize(&self, finalization: Finalization<Scheme, Digest>) {
        let tip = finalization.proposal.payload;
        let mut inner = self.inner.lock().expect("no panics while held");
        let (mut blocks, mut cursor) = (Vec::new(), tip);
        while cursor != inner.finalized {
            // An older certificate can arrive late. Its blocks are already final.
            let Some(block) = self.gossip.block(&cursor) else { return };
            cursor = block.parent;
            blocks.push(block);
        }
        inner.finalized = tip;
        drop(inner);
        blocks.reverse();
        for (i, block) in blocks.iter().enumerate() {
            for join in &block.joins {
                let claim = Claim {
                    request: join.request.id(),
                    blocks: blocks[i..].to_vec(),
                    finalization: finalization.clone(),
                };
                let _ = self.lane.submit(claim.encode());
            }
        }
    }
}

impl Automaton for Base {
    type Context = Context<Digest, PublicKey>;
    type Digest = Digest;

    async fn propose(&mut self, context: Self::Context) -> oneshot::Receiver<Digest> {
        let (sender, receiver) = oneshot::channel();
        if let Some(digest) = self.build(context.parent.1) {
            let _ = sender.send(digest);
        }
        receiver
    }

    async fn verify(&mut self, context: Self::Context, payload: Digest) -> oneshot::Receiver<bool> {
        let (sender, receiver) = oneshot::channel();
        let extends = self.gossip.block(&payload).is_some_and(|b| b.parent == context.parent.1);
        let _ = sender.send(extends && self.state(payload).is_some());
        receiver
    }
}

impl CertifiableAutomaton for Base {}

impl Relay for Base {
    type Digest = Digest;
    type Name = PublicKey;
    type Plan = Plan<PublicKey>;

    fn broadcast(&mut self, _: Digest, _: Self::Plan) -> Feedback {
        Feedback::Ok // Bodies are already in `Gossip`.
    }
}

impl Reporter for Base {
    type Activity = Activity<Scheme, Digest>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        if let Activity::Finalization(finalization) = activity {
            self.finalize(finalization);
        }
        Feedback::Ok
    }
}
