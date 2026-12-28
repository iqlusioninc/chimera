//! The lane application: decides what goes into merged blocks and what they do.
use crate::{
    calls::{Called, Calls, Failure, Site, Words, World},
    demand, market,
    tx::{Asset, Claim, Join, Merge, Request, Scheme, View},
};
use bytes::Bytes;
use chimera_lane::{Application, Chain, Decided, Key, Submission};
use commonware_codec::{Decode as _, DecodeExt as _, Encode as _};
use commonware_consensus::simplex::types::Finalization;
use commonware_cryptography::sha256::Digest;
use commonware_parallel::Sequential;
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex, MutexGuard},
    time::{Duration, SystemTime},
};

/// Largest merged block or claim.
pub const MAX_PAYLOAD: usize = 3 * 1024 * 1024;

/// What a merged block did with a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    /// Whether it took effect.
    pub ran: bool,
    /// Why it had no effect, if both chains joined it.
    pub failure: Option<Failure>,
    /// When it expires. A chain may not have joined it, but has to know how long to remember it.
    pub expires: u64,
}

/// The effect of a merged block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolution {
    /// Whether it closes the open join of chain A and of chain B.
    pub closes: [bool; 2],
    /// The requests it settles. Programs that only one chain joined
    /// are missing, also after an abort, unless that chain gives up on them. They can run later.
    pub outcomes: BTreeMap<Digest, Outcome>,
    /// New values of what the joins had locked. Empty after an abort.
    pub writes: View,
    /// The same for words of contracts.
    pub words: Words,
    /// Calls that took effect, in order.
    pub calls: Vec<Called>,
}

/// Executed merges after which a missed program is forgotten, unless it was missed again.
const KEEP_MISSED: u64 = 8;

/// A program that only one chain had joined, so it could not run. The other one picked different
/// programs or was down.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Missed {
    pub(crate) request: Arc<Request>,
    /// How often that happened.
    pub(crate) times: u32,
    /// Which chains joined it, so it has paid them.
    joined: [bool; 2],
    /// Executed merges since the last time.
    age: u64,
}

/// Merged blocks as one chain decided them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct History {
    /// Last decided height.
    pub height: u64,
    /// Merged blocks by height. Old ones are missing.
    tips: BTreeMap<u64, Digest>,
    /// Effects by height. Old ones are missing, and those that do not fit the open joins.
    pub resolutions: BTreeMap<u64, Resolution>,
    /// Number of joins of each chain that are closed.
    pub closed: [u64; 2],
    /// Programs that should go first in the next joins. Both chains see the same ones, so they pick
    /// the same, even if a block has no room for all or nobody sent one of them to this chain. Only a
    /// preference, so a validator that starts from a saved state can do without.
    missed: BTreeMap<Digest, Missed>,
    /// The chain that did not join the last merged block, which was aborted.
    absent: Option<Asset>,
    /// The minimum bid that each chain asked for in its last closed join, and the period of that. Only
    /// a preference too.
    asks: [(u64, u64); 2],
}

impl History {
    /// Nothing is decided yet.
    fn new(genesis: Digest) -> Self {
        Self {
            height: 0,
            tips: BTreeMap::from([(0, genesis)]),
            resolutions: BTreeMap::new(),
            closed: [0; 2],
            missed: BTreeMap::new(),
            absent: None,
            asks: [(0, 0); 2],
        }
    }

    /// Whether a request took effect, or `None` if it is not settled or that was long ago.
    pub fn outcome(&self, request: &Digest) -> Option<bool> {
        self.resolutions.values().find_map(|r| r.outcomes.get(request).map(|o| o.ran))
    }

    /// Why a request had no effect, if both chains joined it.
    pub fn failure(&self, request: &Digest) -> Option<Failure> {
        self.resolutions.values().find_map(|r| r.outcomes.get(request)?.failure)
    }

    /// Programs that only one chain had joined.
    pub(crate) fn missed(&self) -> &BTreeMap<Digest, Missed> {
        &self.missed
    }

    /// Whether the chain accepts the program's bid at this time, as far as its last join tells.
    pub(crate) fn enough(&self, chain: Asset, request: &Request, time: u64) -> bool {
        let (asks, period) = self.asks[chain as usize];
        request.bid(chain) >= demand::enough(asks, period, time)
    }

    /// Whether a chain that joins first should pick this missed program. Chains that join at the same
    /// time have to agree on that, or else it is missed again. So both only go by merged blocks.
    pub(crate) fn retry(&self, missed: &Missed, time: u64) -> bool {
        [Asset::A, Asset::B]
            .into_iter()
            .all(|chain| missed.joined[chain as usize] || self.enough(chain, &missed.request, time))
    }

    /// Notes what the chains asked for, and which programs the merge could not run, because one chain
    /// left them out or never joined.
    fn miss(&mut self, merge: &Merge, outcomes: &BTreeMap<Digest, Outcome>) {
        let (joins, passed) = match merge {
            Merge::Execute { a, b } => (vec![a, b], 1),
            // While a chain is absent, nobody could pick a program that it missed before.
            Merge::Abort(claim) => (vec![claim], 0),
        };
        for claim in &joins {
            if let Some(join) = claim.join() {
                self.asks[claim.chain() as usize] = (join.asks, join.period);
            }
        }
        self.missed.retain(|id, missed| {
            missed.age += passed;
            !outcomes.contains_key(id) && missed.age < KEEP_MISSED
        });
        let programs = joins.into_iter().filter_map(|claim| Some((claim.chain(), claim.join()?)));
        for (chain, program) in
            programs.flat_map(|(chain, join)| join.programs.iter().map(move |p| (chain, p)))
        {
            let id = program.request.id();
            if !outcomes.contains_key(&id) {
                let request = || Arc::new(program.request.clone());
                let missed = self.missed.entry(id);
                let missed = missed.or_insert_with(|| Missed {
                    request: request(),
                    times: 0,
                    joined: [false; 2],
                    age: 0,
                });
                missed.times += 1;
                missed.joined[chain as usize] = true;
                missed.age = 0;
            }
        }
    }

    /// The merged block at this height, or what the first one builds on at height 0.
    pub(crate) fn tip(&self, height: u64) -> Option<Digest> {
        self.tips.get(&height).copied()
    }
}

/// What the merger needs from its host.
pub struct Host {
    /// The local clock.
    pub now: Box<dyn Fn() -> SystemTime + Send>,
    /// Called with `true` when a merge starts and `false` when none is left, to open and close
    /// connections to the partner's validators.
    pub connect: Box<dyn Fn(bool) + Send>,
    /// How long to wait for the partner's join before proposing to abort.
    pub patience: Duration,
}

struct Inner {
    host: Host,
    verifiers: [Scheme; 2],
    /// Each chain's view. They are equal unless too many shared validators are faulty.
    histories: [History; 2],
    /// Finalized joins that are not closed, and when they arrived.
    claims: BTreeMap<(Asset, u64), (Claim, SystemTime)>,
    /// When each chain last finalized a block, if this validator runs it.
    progress: [Option<SystemTime>; 2],
    connected: bool,
}

/// One validator's lane application. Clones share state with its base chains.
#[derive(Clone)]
pub struct Merger(Arc<Mutex<Inner>>);

impl Merger {
    /// Creates an application with no history.
    pub fn new(host: Host, verifiers: [Scheme; 2], genesis: Digest) -> Self {
        let history = History::new(genesis);
        let histories = [history.clone(), history];
        let (claims, progress, connected) = (BTreeMap::new(), [None; 2], false);
        let inner = Inner { host, verifiers, histories, claims, progress, connected };
        Self(Arc::new(Mutex::new(inner)))
    }

    fn lock(&self) -> MutexGuard<'_, Inner> {
        self.0.lock().expect("no panics while held")
    }

    /// Merged blocks decided by `chain`.
    pub fn history(&self, chain: Chain) -> History {
        self.lock().histories[chain.index()].clone()
    }

    /// Reads the merged blocks decided by `chain` without copying them.
    pub(crate) fn with_history<T>(&self, chain: Chain, read: impl FnOnce(&History) -> T) -> T {
        read(&self.lock().histories[chain.index()])
    }

    /// As if this chain had asked for that in its last join.
    #[cfg(test)]
    pub(crate) fn note_asks(&self, chain: Asset, asks: u64, period: u64) {
        for history in &mut self.lock().histories {
            history.asks[chain as usize] = (asks, period);
        }
    }

    /// Reads the merged blocks decided by `chain`, along with the partner's open join, if it has one
    /// that this validator knows, and whether to make a join before the partner does.
    pub(crate) fn with_partner<T>(
        &self,
        chain: Chain,
        read: impl FnOnce(&History, Option<&Join>, bool) -> T,
    ) -> T {
        let inner = self.lock();
        let history = &inner.histories[chain.index()];
        let partner = Asset::from(chain).other();
        let claim = inner.claims.get(&(partner, history.closed[partner as usize] + 1));
        // A join that the partner never answers locks accounts for nothing, and costs its programs one
        // of their tries. A validator of both chains sees whether the partner makes progress. Others
        // only see that it did not answer, and wait until it joins first.
        let lead = match inner.progress[partner as usize] {
            Some(last) => {
                let since = (inner.host.now)().duration_since(last).unwrap_or_default();
                since <= inner.host.patience
            }
            None => history.absent != Some(partner),
        };
        read(history, claim.and_then(|(claim, _)| claim.join()), lead)
    }

    /// The local clock, in milliseconds since 1970.
    pub(crate) fn now(&self) -> u64 {
        let now = (self.lock().host.now)().duration_since(SystemTime::UNIX_EPOCH);
        now.map_or(0, |now| now.as_millis() as u64)
    }

    /// Notes that `chain` finalized a block just now.
    pub(crate) fn progressed(&self, chain: Chain) {
        let mut inner = self.lock();
        inner.progress[chain.index()] = Some((inner.host.now)());
    }

    /// Forgets what the merged blocks below `height` did.
    pub(crate) fn forget(&self, chain: Chain, height: u64) {
        let history = &mut self.lock().histories[chain.index()];
        history.tips = history.tips.split_off(&height);
        history.resolutions = history.resolutions.split_off(&height);
    }

    /// Whether a quorum of `chain` signed this certificate.
    pub(crate) fn certified(
        &self,
        chain: Chain,
        finalization: &Finalization<Scheme, Digest>,
    ) -> bool {
        let verifier = self.lock().verifiers[chain.index()].clone();
        finalization.verify(&mut rand::rng(), &verifier, &Sequential)
    }

    /// Whether the partner's validators should currently be connected.
    pub fn connected(&self) -> bool {
        self.lock().connected
    }
}

impl Inner {
    /// Forgets claims for joins that are closed.
    fn drop_closed(&mut self) {
        let Self { histories, claims, .. } = self;
        claims.retain(|(chain, seq), _| {
            histories.iter().all(|history| *seq > history.closed[*chain as usize])
        });
        self.update_connection();
    }

    fn update_connection(&mut self) {
        let wanted = !self.claims.is_empty();
        if wanted != self.connected {
            self.connected = wanted;
            (self.host.connect)(wanted);
        }
    }
}

/// Whether the claim contains a well-formed join, whoever finalized it.
pub(crate) fn verify_join(claim: &Claim) -> bool {
    claim.join().is_some_and(|join| join.verify(claim.chain()))
}

/// Whether a chain's quorum finalized the join. Depends only on the validator sets.
fn verify_claim(claim: &Claim, verifiers: &[Scheme; 2]) -> bool {
    let verifier = &verifiers[claim.chain() as usize];
    claim.tip() == Some(claim.finalization.proposal.payload)
        && claim.finalization.verify(&mut rand::rng(), verifier, &Sequential)
        && verify_join(claim)
}

/// Whether a merge is well-formed and `valid` accepts its claims.
pub(crate) fn verify_merge_with(merge: &Merge, valid: impl Fn(&Claim) -> bool) -> bool {
    match merge {
        Merge::Execute { a, b } => {
            (a.chain(), b.chain()) == (Asset::A, Asset::B) && valid(a) && valid(b)
        }
        Merge::Abort(claim) => valid(claim),
    }
}

fn verify_merge(merge: &Merge, verifiers: &[Scheme; 2]) -> bool {
    verify_merge_with(merge, |claim| verify_claim(claim, verifiers))
}

/// Runs a verified merge. Pure, so every validator of both chains gets the same result without
/// holding the other chain's state.
fn resolve(merge: &Merge) -> Resolution {
    let mut outcomes = BTreeMap::new();
    let dropped = |request: &Request| {
        (request.id(), Outcome { ran: false, failure: None, expires: request.expires })
    };
    let (mut words, mut calls) = (Words::new(), Vec::new());
    let (a, b) = match merge {
        Merge::Execute { a, b } => (a, b),
        Merge::Abort(claim) => {
            let programs = &claim.join().expect("verified").programs;
            outcomes.extend(programs.iter().filter(|p| p.last).map(|p| dropped(&p.request)));
            let closes = [Asset::A, Asset::B].map(|chain| chain == claim.chain());
            return Resolution { closes, outcomes, writes: View::new(), words, calls };
        }
    };
    let sites = [a, b].map(|claim| {
        let (join, block) = (claim.join().expect("verified"), &claim.block);
        let Join { version, chain_id, .. } = *join;
        Site { version, chain_id, height: block.height, time: block.time }
    });
    let joins = [a, b].map(|claim| claim.join().expect("verified"));
    let mut codes = BTreeMap::new();
    let mut writes: View = View::new();
    for (chain, join) in [Asset::A, Asset::B].into_iter().zip(joins) {
        writes.extend(join.locked.iter().map(|(slot, value)| ((chain, slot.clone()), *value)));
        for contract in &join.contracts {
            codes.insert((chain, contract.address), contract.code.clone());
            let loaded = contract.words.iter();
            words.extend(loaded.map(|(place, word)| ((chain, contract.address, *place), *word)));
        }
    }
    let mut world = World { chains: sites, words, codes };
    let [ours, theirs] =
        joins.map(|j| j.programs.iter().map(|p| (p.request.id(), p)).collect::<BTreeMap<_, _>>());
    // Both joins have the same order, so it does not matter which one this follows.
    for program in &joins[0].programs {
        let id = program.request.id();
        if theirs.contains_key(&id) {
            // It only sees what it listed itself, whatever other programs there are.
            let request = &program.request;
            let own = request.footprint().into_iter();
            let own = own.map(|key| (key.clone(), writes[&key])).collect();
            let mut run = Calls::new(&world, request);
            let result = market::execute(&request.ops, &request.fills, own, Some(&mut run));
            let Calls { words, done, .. } = run;
            let failure = result.as_ref().err().copied();
            let ran = failure.is_none();
            outcomes.insert(id, Outcome { ran, failure, expires: request.expires });
            if let Ok((own, _)) = result {
                writes.extend(own);
                world.words.extend(words);
                calls.extend(done);
            }
        }
    }
    for (id, program) in ours.iter().chain(&theirs) {
        if program.last && !outcomes.contains_key(id) {
            outcomes.extend([dropped(&program.request)]);
        }
    }
    Resolution { closes: [true; 2], outcomes, writes, words: world.words, calls }
}

impl History {
    /// Whether the merge closes the next join of every chain that it closes one of. Any other merge
    /// has no effect. It repeats an old one, or a captured chain made its join up.
    fn fits(&self, merge: &Merge) -> bool {
        let next = |claim: &Claim| claim.seq == self.closed[claim.chain() as usize] + 1;
        match merge {
            Merge::Execute { a, b } => next(a) && next(b),
            Merge::Abort(claim) => next(claim),
        }
    }
}

impl Application for Merger {
    fn verify(&self, _: &Key, payload: &[u8]) -> bool {
        let verifiers = self.lock().verifiers.clone();
        Merge::decode(Bytes::copy_from_slice(payload))
            .is_ok_and(|merge| verify_merge(&merge, &verifiers))
    }

    fn propose(&mut self, key: &Key) -> Option<Bytes> {
        let inner = self.lock();
        let history = inner.histories.iter().find(|h| h.tip(h.height) == Some(key.parent))?;
        let now = (inner.host.now)();
        let [a, b] = [Asset::A, Asset::B]
            .map(|chain| inner.claims.get(&(chain, history.closed[chain as usize] + 1)));
        if let (Some((a, _)), Some((b, _))) = (a, b) {
            return Some(Merge::Execute { a: a.clone(), b: b.clone() }.encode());
        }
        let (claim, since) = a.or(b)?;
        let waited = now.duration_since(*since).unwrap_or_default();
        (waited >= inner.host.patience).then(|| Merge::Abort(claim.clone()).encode())
    }

    fn submit(&mut self, item: Bytes) -> Submission {
        // Every peer passes on every claim, and decoding the block inside takes long.
        let Ok(key) = Claim::peek(&item) else { return Submission::Invalid };
        let mut inner = self.lock();
        if inner.claims.contains_key(&key)
            || inner.histories.iter().any(|h| h.closed[key.0 as usize] >= key.1)
        {
            return Submission::Unneeded;
        }
        let Ok(claim) = Claim::decode(item) else { return Submission::Invalid };
        if !verify_claim(&claim, &inner.verifiers) {
            return Submission::Invalid;
        }
        let now = (inner.host.now)();
        inner.claims.insert(key, (claim, now));
        inner.update_connection();
        Submission::New
    }

    fn pending(&self) -> Vec<Bytes> {
        self.lock().claims.values().take(4).map(|(claim, _)| claim.encode()).collect()
    }

    fn decided(&mut self, block: Decided) {
        let merge = Merge::decode(block.payload).expect("verified before voting");
        let resolution = resolve(&merge);
        let mut inner = self.lock();
        let height = block.key.height;
        let history = &mut inner.histories[block.chain.index()];
        history.height = height;
        history.tips.insert(height, block.digest);
        if history.fits(&merge) {
            for (closed, closes) in history.closed.iter_mut().zip(resolution.closes) {
                *closed += u64::from(closes);
            }
            history.miss(&merge, &resolution.outcomes);
            history.absent = match &merge {
                Merge::Execute { .. } => None,
                Merge::Abort(claim) => Some(claim.chain().other()),
            };
            history.resolutions.insert(height, resolution);
        }
        inner.drop_closed();
    }

    fn restore(&mut self, chain: Chain, next: &Key, closed: Bytes) {
        let closed =
            <(u64, u64)>::decode_cfg(closed, &((), ())).expect("encoded by this validator");
        let mut inner = self.lock();
        let history = &mut inner.histories[chain.index()];
        history.height = next.height - 1;
        history.tips = BTreeMap::from([(history.height, next.parent)]);
        history.closed = closed.into();
        history.missed.clear();
        history.absent = None;
        inner.drop_closed();
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        market::Slot,
        state::State,
        tx::{Block, Fee, MAX_EXPIRY, Op, User as _},
    };
    use chimera_lane::keys::PrivateKey;
    use chimera_lane::keys::name;
    use commonware_consensus::{
        simplex::types::{Finalize, Proposal},
        types::{Epoch, Round, View as ConsensusView},
    };
    use commonware_cryptography::{Hasher as _, Sha256, Signer as _};
    use commonware_utils::{TryCollect as _, non_empty, ordered::BiMap};
    use std::sync::LazyLock;

    /// Four validators per chain, so a quorum is three.
    pub(crate) fn schemes(chain: Asset) -> Vec<Scheme> {
        let base = 10 * chain as u64;
        let keys: Vec<_> = (base..base + 4).map(PrivateKey::from_seed).collect();
        let set: BiMap<_, _> =
            keys.iter().map(|k| k.public_key()).map(|k| (name(&k), k)).try_collect().unwrap();
        let namespace = [b'c', chain as u8];
        keys.into_iter().map(|k| Scheme::signer(&namespace, set.clone(), k).unwrap()).collect()
    }

    pub(crate) fn certify(block: &Block, signers: &[Scheme]) -> Finalization<Scheme, Digest> {
        let round = Round::new(Epoch::zero(), ConsensusView::new(block.height + 1));
        let proposal = Proposal::new(round, ConsensusView::new(block.height), block.digest());
        let votes: Vec<_> =
            signers.iter().map(|s| Finalize::sign(s, proposal.clone()).unwrap()).collect();
        Finalization::from_finalizes(&signers[0], non_empty![@votes.iter()], &Sequential).unwrap()
    }

    pub(crate) fn request(nonce: u64) -> Request {
        let (x, y) = (PrivateKey::from_seed(50), PrivateKey::from_seed(51));
        let step = |asset, from: &PrivateKey, to: &PrivateKey| Op::Move {
            chain: asset,
            asset,
            from: from.id(),
            to: to.id(),
            amount: 7,
        };
        Request::sign(
            vec![step(Asset::A, &x, &y), step(Asset::B, &y, &x)],
            nonce,
            MAX_EXPIRY,
            &[&x, &y],
        )
    }

    fn block(chain: Asset, request: &Request) -> Block {
        let mut state = State::default();
        for seed in [50, 51] {
            state.balances.insert(Slot::Native(PrivateKey::from_seed(seed).id()), 10);
        }
        Block {
            chain,
            parent: Sha256::hash(&[b"parent"]),
            height: 1,
            time: 0,
            lane_height: 0,
            transfers: vec![],
            calls: vec![],
            ethereum: vec![],
            join: Some(state.join(chain, vec![request.clone()]).unwrap()),
            state: None,
        }
    }

    /// Both chains join the program, as far as they accept it, and the merge is decided.
    pub(crate) fn merge(states: &mut [State; 2], history: &mut History, program: &Request) -> bool {
        let programs = std::slice::from_ref(program);
        let Some(mut merge) = joined(states, programs, |_| {}) else { return false };
        let certify = |claim: &mut Claim| {
            claim.finalization = certify(&claim.block, &schemes(claim.chain())[..3]);
        };
        match &mut merge {
            Merge::Execute { a, b } => [a, b].into_iter().for_each(certify),
            Merge::Abort(claim) => certify(claim),
        }
        assert!(verify_merge(&merge, &[Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0))));
        decide(history, &merge);
        true
    }

    /// Like [`merge`], with changed joins and without signatures.
    pub(crate) fn merge_with(
        states: &mut [State; 2],
        history: &mut History,
        program: &Request,
        change: impl Fn(&mut Join),
    ) {
        decide(history, &joined(states, std::slice::from_ref(program), change).unwrap());
    }

    /// What a merge of these programs does.
    pub(crate) fn resolve_all(states: &[State; 2], programs: &[Request]) -> Resolution {
        resolve(&joined(&mut states.clone(), programs, |_| {}).unwrap())
    }

    /// A merge of the joins that the chains make now, without valid certificates.
    fn joined(
        states: &mut [State; 2],
        programs: &[Request],
        change: impl Fn(&mut Join),
    ) -> Option<Merge> {
        static ANY: LazyLock<Block> = LazyLock::new(|| block(Asset::A, &request(0)));
        static FORGED: LazyLock<Finalization<Scheme, Digest>> =
            LazyLock::new(|| certify(&ANY, &schemes(Asset::A)[..3]));
        let claims = [Asset::A, Asset::B].map(|chain| {
            let mut state = states[chain as usize].clone();
            let mut join = state.join(chain, programs.to_vec())?;
            states[chain as usize] = state;
            change(&mut join);
            assert!(join.verify(chain));
            let (seq, finalization) = (join.seq, FORGED.clone());
            let block = Block { chain, join: Some(join), ..ANY.clone() };
            Some(Claim { seq, block, headers: vec![], finalization })
        });
        match claims {
            [Some(a), Some(b)] => Some(Merge::Execute { a, b }),
            [Some(claim), None] | [None, Some(claim)] => Some(Merge::Abort(claim)),
            [None, None] => None,
        }
    }

    fn decide(history: &mut History, merge: &Merge) {
        let resolution = resolve(merge);
        history.height += 1;
        history.tips.insert(history.height, Sha256::hash(&[&history.height.to_be_bytes()]));
        for (closed, closes) in history.closed.iter_mut().zip(resolution.closes) {
            *closed += u64::from(closes);
        }
        history.resolutions.insert(history.height, resolution);
    }

    pub(crate) fn history() -> History {
        History::new(Sha256::hash(&[]))
    }

    pub(crate) fn claim(chain: Asset, request: &Request) -> Claim {
        let block = block(chain, request);
        let finalization = certify(&block, &schemes(chain)[..3]);
        Claim { seq: 1, block, headers: vec![], finalization }
    }

    #[test]
    fn what_chains_ask_for_is_noted() {
        let mut history = History::new(Sha256::hash(&[]));
        let asking = |chain, asks, period| {
            let mut claim = claim(chain, &request(0));
            let join = claim.block.join.as_mut().unwrap();
            (join.asks, join.period) = (asks, period);
            claim
        };
        let (a, b) = (asking(Asset::A, 3, 7), asking(Asset::B, 4, 8));
        history.miss(&Merge::Execute { a, b }, &BTreeMap::new());
        assert_eq!(history.asks, [(3, 7), (4, 8)]);
        history.miss(&Merge::Abort(asking(Asset::B, 5, 9)), &BTreeMap::new());
        assert_eq!(history.asks, [(3, 7), (5, 9)]);
    }

    #[test]
    fn missed_programs_need_not_pay_twice() {
        let keys = [50, 51].map(PrivateKey::from_seed);
        let fee = Some(Fee { payer: keys[0].id(), bid_a: 3, bid_b: 4 });
        let program =
            Request::sign_paid(request(0).ops, 0, fee, request(0).expires, &keys.each_ref());
        let mut history = History::new(Sha256::hash(&[]));
        let mut retries = |chain| {
            history.miss(&Merge::Abort(claim(chain, &program)), &BTreeMap::new());
            let missed = history.missed()[&program.id()].clone();
            [(3, 4), (4, 4), (3, 5), (4, 5)].map(|(a, b)| {
                history.asks = [(a, 100), (b, 100)];
                history.retry(&missed, 100 * demand::PERIOD)
            })
        };
        assert_eq!(retries(Asset::A), [true, true, false, false], "chain B still wants its fee");
        assert_eq!(retries(Asset::B), [true; 4], "it has paid both");
    }

    #[test]
    fn missed_programs_are_noted_for_a_while() {
        let mut history = History::new(Sha256::hash(&[]));
        let programs = [0, 1, 2].map(request);
        let mut note = |merge: Merge| {
            history.miss(&merge, &resolve(&merge).outcomes);
            programs.each_ref().map(|p| history.missed().get(&p.id()).map_or(0, |m| m.times))
        };
        let execute = |a: usize, b: usize| Merge::Execute {
            a: claim(Asset::A, &programs[a]),
            b: claim(Asset::B, &programs[b]),
        };
        assert_eq!(note(execute(0, 1)), [1, 1, 0]);
        assert_eq!(note(execute(2, 0)), [2, 1, 1], "whichever chain it was");
        assert_eq!(note(execute(0, 0)), [0, 1, 1], "it ran");
        for _ in 3..KEEP_MISSED {
            assert_eq!(note(execute(0, 0)), [0, 1, 1]);
        }
        for times in 1..=2 * KEEP_MISSED as u32 {
            let abort = Merge::Abort(claim(Asset::A, &programs[0]));
            assert_eq!(note(abort), [times, 1, 1], "an outage forgets nothing");
        }
        assert_eq!(note(execute(0, 0)), [0, 0, 1], "nobody wants it any more");
    }

    #[test]
    fn outcomes_say_when_programs_expire() {
        let last = |chain, nonce, expires| {
            let mut claim = claim(chain, &request(nonce));
            let program = &mut claim.block.join.as_mut().unwrap().programs[0];
            program.last = true;
            program.request.expires = expires;
            claim
        };
        let expiries = |merge: Merge| -> Vec<_> {
            let mut all: Vec<_> = resolve(&merge).outcomes.values().map(|o| o.expires).collect();
            all.sort();
            all
        };
        let both = |a, b| Merge::Execute { a, b };
        let ran = both(last(Asset::A, 0, 5), last(Asset::B, 0, 5));
        assert_eq!(expiries(ran), [5]);
        let left_out = both(last(Asset::A, 0, 5), last(Asset::B, 1, 6));
        assert_eq!(expiries(left_out), [5, 6], "also what only the partner joined");
        assert_eq!(expiries(Merge::Abort(last(Asset::A, 0, 5))), [5]);
    }

    /// Users 50 and 51 have 10 of each asset, and pay each other on both chains.
    #[test]
    fn a_batch_runs_in_order_and_only_what_both_joined() {
        let key = |seed| PrivateKey::from_seed(seed);
        let (x, y) = (key(50), key(51));
        // `x` sends `amount` A, and gets one B for it.
        let request = |amount, bid_a, bid_b| {
            let step = |asset, from: &PrivateKey, to: &PrivateKey, amount| Op::Move {
                chain: asset,
                asset,
                from: from.id(),
                to: to.id(),
                amount,
            };
            let ops = vec![step(Asset::A, &x, &y, amount), step(Asset::B, &y, &x, 1)];
            let fee = Some(Fee { payer: key(52).id(), bid_a, bid_b });
            Request::sign_paid(ops, 0, fee, MAX_EXPIRY, &[&x, &y, &key(52)])
        };
        let start = || {
            let mut state = State::default();
            for seed in [50, 51, 52] {
                state.balances.insert(Slot::Native(key(seed).id()), 10);
            }
            state.min_bid = 1;
            state
        };
        let prove = |chain, join: Join| {
            let block = Block { join: Some(join.clone()), ..block(chain, &self::request(0)) };
            let finalization = certify(&block, &schemes(chain)[..3]);
            Claim { seq: join.seq, block, headers: vec![], finalization }
        };
        let programs = [request(7, 2, 1), request(6, 1, 2), request(3, 1, 1)];
        let [mut a, mut b] = [start(), start()];

        // Chain A joins all three, chain B leaves out the last.
        let first = a.join(Asset::A, programs.to_vec()).unwrap();
        assert_eq!(a.get(&Slot::Fees), 2 * (2 + 1 + 1), "two slots each");
        assert_eq!(a.balance(&key(52).id()), 2);
        assert!(a.clone().join(Asset::A, vec![request(1, 1, 1)]).is_none(), "one is open");
        let second = b.join(Asset::B, programs[..2].to_vec()).unwrap();
        let merge = |a: &Join, b: &Join| Merge::Execute {
            a: prove(Asset::A, a.clone()),
            b: prove(Asset::B, b.clone()),
        };
        let resolution = resolve(&merge(&first, &second));
        let ids = programs.each_ref().map(Request::id);
        // The best bid moved 7 of 10, so 6 more fail. The program that only A joined waits.
        let ran = |resolution: &Resolution| -> Vec<_> {
            ids.iter().map(|id| resolution.outcomes.get(id).map(|o| o.ran)).collect()
        };
        assert_eq!(ran(&resolution), [Some(true), Some(false), None]);
        let amount =
            |chain, user: &PrivateKey| resolution.writes[&(chain, Slot::Native(user.id()))];
        assert_eq!([amount(Asset::A, &x), amount(Asset::A, &y)], [3, 17]);
        assert_eq!([amount(Asset::B, &x), amount(Asset::B, &y)], [11, 9]);

        // If both join all three, the one that fails does not stop the next.
        let all = |chain| start().join(chain, programs.to_vec()).unwrap();
        let resolution = resolve(&merge(&all(Asset::A), &all(Asset::B)));
        assert_eq!(ran(&resolution), [Some(true), Some(false), Some(true)]);

        // Chain A applies that. The one left over gets two more tries, and pays only once.
        let host = Host {
            now: Box::new(|| SystemTime::UNIX_EPOCH),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        let mut merger = Merger::new(host, verifiers, Sha256::hash(&[b"any"]));
        let mut decide = |merge: &Merge| {
            let height = merger.history(Chain::A).height + 1;
            let key = Key { height, parent: Sha256::hash(&[b"any"]) };
            let (payload, digest) = (merge.encode(), Sha256::hash(&[b"any"]));
            merger.decided(Decided { chain: Chain::A, key, digest, payload, partner_bound: true });
            merger.history(Chain::A)
        };
        let history = decide(&merge(&first, &second));
        assert!(a.settle(Asset::A, &history, 1) && a.locks.is_empty());
        assert!(a.join(Asset::A, vec![programs[0].clone()]).is_none(), "it ran already");
        for (height, last) in [(2, false), (3, true)] {
            let mut empty = second.clone();
            empty.seq = height;
            let again = a.join(Asset::A, vec![programs[2].clone()]).unwrap();
            assert_eq!((again.seq, again.programs[0].last), (height, last));
            assert_eq!(a.get(&Slot::Fees), 8, "paid once");
            let history = decide(&merge(&again, &empty));
            assert_eq!(history.outcome(&ids[2]), last.then_some(false));
            assert!(a.settle(Asset::A, &history, height));
            assert_eq!(a.done(&ids[2]), last);
            // Repeating the merged block closes nothing.
            if last {
                let after = decide(&merge(&again, &empty));
                assert_eq!((after.closed, after.height), ([3, 3], 4));
                assert!(!after.resolutions.contains_key(&4));
            }
        }

        // An order that differs from the bids, and programs that cannot pay.
        let swapped = vec![programs[1].clone(), programs[0].clone()];
        assert!(start().join(Asset::A, swapped).is_none());
        assert!(start().join(Asset::A, vec![programs[0].clone(); 2]).is_none(), "twice");
        assert!(start().join(Asset::A, vec![]).is_none());
        assert!(start().join(Asset::A, vec![request(1, 6, 1)]).is_none(), "costs 12 of 10");
        assert!(start().join(Asset::A, vec![request(1, u64::MAX, 1)]).is_none());
        assert!(start().join(Asset::A, vec![request(1, 0, 1)]).is_none(), "below the minimum");
        assert!(start().join(Asset::B, vec![request(1, 0, 1)]).is_some(), "enough for chain B");
        // The payer has to agree, even if the program does not touch its balance otherwise.
        let mut unpaid = programs[0].clone();
        let payer = unpaid.owners().iter().position(|o| *o == key(52).id()).unwrap();
        unpaid.signatures[payer].signature = key(50).sign(b"other", b"message");
        assert!(start().join(Asset::A, vec![unpaid.clone()]).is_none());
        unpaid.signatures.remove(payer);
        assert!(!unpaid.verify());
        let mut unordered = first.clone();
        unordered.programs.swap(0, 1);
        assert!(!verify_join(&prove(Asset::A, unordered)));
        assert!(verify_join(&prove(Asset::A, first)));
    }

    #[test]
    fn only_honest_claims_verify() {
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        let ok = |merge: &Merge| verify_merge(merge, &verifiers);
        let (a, b) = (claim(Asset::A, &request(0)), claim(Asset::B, &request(0)));
        let execute = |a: &Claim, b: &Claim| Merge::Execute { a: a.clone(), b: b.clone() };
        assert!(ok(&execute(&a, &b)));
        assert!(ok(&Merge::Abort(b.clone())));
        for claim in [&a, &b] {
            assert_eq!(Claim::peek(&claim.encode()).unwrap(), (claim.chain(), claim.seq));
        }

        assert!(!ok(&execute(&b, &a)), "sides swapped");
        assert!(!ok(&execute(&a, &a)), "one chain twice");
        // The chains may have picked different programs. Then neither runs.
        let merge = execute(&a, &claim(Asset::B, &request(1)));
        assert!(ok(&merge) && resolve(&merge).outcomes.is_empty());

        let mut richer = a.clone();
        richer.block.join.as_mut().unwrap().locked[0].1 += 1;
        assert!(!ok(&execute(&richer, &b)), "balance changed after finalization");

        // Even a real quorum cannot sign for the other chain.
        let mut forged = a.clone();
        forged.finalization = certify(&forged.block, &schemes(Asset::B)[..3]);
        assert!(!ok(&execute(&forged, &b)), "A's join certified by B's validators");

        // A certified join must lock exactly the chain's side of the footprint.
        let mut partial = block(Asset::A, &request(0));
        partial.join.as_mut().unwrap().locked.pop();
        let finalization = certify(&partial, &schemes(Asset::A)[..3]);
        let partial = Claim { seq: 1, block: partial, headers: vec![], finalization };
        assert!(!ok(&execute(&partial, &b)), "missing account");

        // A later certificate proves the join only through an unbroken chain of headers.
        let later = |parent| {
            let child = Block { join: None, parent, ..block(Asset::A, &request(0)) };
            let finalization = certify(&child, &schemes(Asset::A)[..3]);
            Claim { headers: vec![child.header()], finalization, ..a.clone() }
        };
        assert!(ok(&execute(&later(a.block.digest()), &b)));
        assert!(!ok(&execute(&later(a.block.parent), &b)), "does not extend the join");
        let mut gap = later(a.block.digest());
        gap.headers.clear();
        assert!(!ok(&execute(&gap, &b)), "certificate for a block that is not shown");
    }
}
