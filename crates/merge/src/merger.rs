//! The lane application: decides what goes into merged blocks and what they do.
use crate::{
    calls::{Called, Calls, Failure, Site, Words, World},
    demand, market,
    state::State,
    tx::{
        Asset, Claim, Exit, Item, Join, MAX_ITEMS, Mark, Merge, Report, Request, Scheme, View,
        lane_tip,
    },
};
use bytes::Bytes;
use chimera_lane::{Application, Chain, Decided, Key, Submission, block_digest};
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
/// Largest [`Item`]. A report has a certificate and may contain a merged block.
pub const MAX_ITEM: usize = MAX_PAYLOAD + 1024 * 1024;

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
    /// Whether nobody knows from it what the chains had joined. Then each chain settles the programs
    /// of its own join, and does not use the number of a join that it did not make.
    pub skips: bool,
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
    /// What the first merged block builds on.
    origin: Digest,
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
    /// What merged blocks did that the chain settled itself, by height, see [`Exit`]. The lane may
    /// have decided otherwise.
    exits: BTreeMap<u64, Resolution>,
    /// Merged blocks that the partner may not have applied, each after what it builds on, by height.
    /// Only kept where chains can settle merges themselves.
    owed: BTreeMap<u64, (Digest, Bytes)>,
}

impl History {
    /// Nothing is decided yet.
    fn new(genesis: Digest) -> Self {
        Self {
            height: 0,
            origin: genesis,
            tips: BTreeMap::from([(0, genesis)]),
            resolutions: BTreeMap::new(),
            closed: [0; 2],
            missed: BTreeMap::new(),
            absent: None,
            asks: [(0, 0); 2],
            exits: BTreeMap::new(),
            owed: BTreeMap::new(),
        }
    }

    /// What a chain in this state learns from these merged blocks. `None` if they do not close its next joins.
    pub(crate) fn replay(state: &State, origin: Digest, merges: &[Merge]) -> Option<Self> {
        let mut history = Self::new(origin);
        (history.height, history.closed) = (state.lane_height, state.closed());
        let tip = if state.lane_height == 0 { origin } else { state.lane_tip };
        history.tips = BTreeMap::from([(state.lane_height, tip)]);
        for merge in merges {
            fits(merge, &history.closed).then_some(())?;
            let resolution = resolve(merge);
            for (closed, closes) in history.closed.iter_mut().zip(resolution.closes) {
                *closed += u64::from(closes);
            }
            let height = history.height + 1;
            let tip = lane_tip(height, history.tip(history.height)?, std::slice::from_ref(merge))?;
            history.height = height;
            history.tips.insert(height, tip);
            history.resolutions.insert(height, resolution);
        }
        Some(history)
    }

    /// What the merged blocks did, as far as the chain says.
    fn settled(&self) -> impl Iterator<Item = &Resolution> {
        let lane = self.resolutions.iter().filter(|(height, _)| !self.exits.contains_key(height));
        self.exits.values().chain(lane.map(|(_, resolution)| resolution))
    }

    /// What the first merged block builds on.
    pub(crate) fn origin(&self) -> Digest {
        self.origin
    }

    /// Whether the lane continues from where the chain is. It does not if the chain settled a merge
    /// itself, until [`Merger::restore`].
    pub(crate) fn follows(&self, state: &State) -> bool {
        self.tip(state.lane_height) == Some(state.lane_tip)
    }

    /// Whether a request took effect, or `None` if it is not settled or that was long ago.
    pub fn outcome(&self, request: &Digest) -> Option<bool> {
        self.settled().find_map(|r| r.outcomes.get(request).map(|o| o.ran))
    }

    /// Why a request had no effect, if both chains joined it.
    pub fn failure(&self, request: &Digest) -> Option<Failure> {
        self.settled().find_map(|r| r.outcomes.get(request)?.failure)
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
            Merge::Skip => (vec![], 0),
        };
        self.note(joins, passed, outcomes);
    }

    /// The same for these joins, with the number of executed merges that this is.
    fn note(&mut self, joins: Vec<&Claim>, passed: u64, outcomes: &BTreeMap<Digest, Outcome>) {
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
    /// Whether the chains share so few validators that there is only one way to abort, which is
    /// [`Merge::Skip`].
    pub skips: bool,
    /// What the L1 decided about a merge, if both chains are [rollups](crate::rollup).
    pub l1: Option<Box<dyn Decisions>>,
}

/// What the L1 of two rollups decided. Never changes.
pub trait Decisions: Send {
    /// The merged block with this height, on top of this parent, once that is decided.
    fn merge(&self, key: &Key) -> Option<Bytes>;
    /// Digest of the merged block with this height, once that is decided, or what the first one builds on.
    fn tip(&self, height: u64) -> Option<Digest>;
}

impl Host {
    /// Whether chains tell each other which merged blocks they applied. Rollups ask the L1 instead.
    fn reports(&self) -> bool {
        self.skips && self.l1.is_none()
    }
}

/// Which join a claim is about: the chain, its number, and for rollups the merged block before it. A rollup that
/// gave up some blocks uses their numbers again. Digests are zero for other chains.
type Place = (Asset, u64, Digest);

struct Inner {
    host: Host,
    verifiers: [Scheme; 2],
    /// Each chain's view. They are equal unless too many shared validators are faulty.
    histories: [History; 2],
    /// Finalized joins that are not closed, and when they arrived.
    claims: BTreeMap<Place, (Claim, SystemTime)>,
    /// When each chain last finalized a block, if this validator runs it.
    progress: [Option<SystemTime>; 2],
    /// The newest report from each chain, and when it came that far. Only where chains can settle
    /// merges themselves.
    reports: [Option<(Report, SystemTime)>; 2],
    /// Whether someone asked for that.
    asked: bool,
    connected: bool,
}

/// One validator's lane application. Clones share state with its base chains.
#[derive(Clone)]
pub struct Merger(Arc<Mutex<Inner>>);

impl Merger {
    /// Creates an application with no history.
    pub fn new(host: Host, verifiers: [Scheme; 2], genesis: Digest) -> Self {
        let histories = [History::new(genesis), History::new(genesis)];
        let (claims, progress, connected) = (BTreeMap::new(), [None; 2], false);
        let (reports, asked) = ([None, None], false);
        let inner =
            Inner { host, verifiers, histories, claims, progress, reports, asked, connected };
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
        let claim = inner.next_claim(history, partner);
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
        history.exits = history.exits.split_off(&height);
    }

    /// The merged blocks that the partner of `chain`, or the L1, may still need, by height.
    pub(crate) fn owed(&self, chain: Chain) -> Vec<(u64, (Digest, Bytes))> {
        let owed = &self.lock().histories[chain.index()].owed;
        owed.iter().map(|(height, merge)| (*height, merge.clone())).collect()
    }

    /// Takes back what [`Self::owed`] returned before a restart.
    pub(crate) fn owe(&self, chain: Chain, owed: Vec<(u64, (Digest, Bytes))>) {
        self.lock().histories[chain.index()].owed.extend(owed);
    }

    /// Notes that `chain` settled this merge in its own blocks. The merge has this height and builds on
    /// `below`. `fits` says whether it had an effect.
    pub(crate) fn exited(
        &self,
        chain: Chain,
        height: u64,
        below: Digest,
        merge: &Merge,
        fits: bool,
    ) {
        let mut inner = self.lock();
        let reports = inner.host.reports();
        let history = &mut inner.histories[chain.index()];
        if reports {
            history.owed.insert(height, (below, merge.encode()));
        }
        let mut resolution = resolve(merge);
        if !fits {
            resolution.outcomes.clear();
        }
        history.exits.insert(height, resolution);
    }

    /// Whether the certificates in it are genuine, and its merged blocks well-formed.
    pub(crate) fn proves(&self, chain: Chain, exit: &Exit) -> bool {
        let verifiers = match exit {
            Exit::Yield | Exit::Settled(_) => return true,
            _ => self.lock().verifiers.clone(),
        };
        let (mark, merges) = match exit {
            Exit::Yield | Exit::Settled(_) => return true, // See `Ledger::state`.
            Exit::Abort(mark) => (mark, &[][..]),
            Exit::Follow { mark, merges } => (mark, &merges[..]),
        };
        mark.chain() == Asset::from(chain).other()
            && verify_mark(mark, &verifiers)
            && merges.iter().all(|merge| allowed(merge, true) && verify_merge(merge, &verifiers))
    }

    /// What the L1 decided about the merge after this height, which builds on `parent`.
    pub(crate) fn decision(&self, height: u64, parent: Digest) -> Option<Bytes> {
        let inner = self.lock();
        // At the start, a chain has not noted what the lane builds on.
        let parent = if height == 0 { inner.histories[0].origin } else { parent };
        inner.host.l1.as_ref()?.merge(&Key { height: height + 1, parent })
    }

    /// Digest of the merged block that the L1 decided at this height, or `None` if it did not.
    pub(crate) fn l1_tip(&self, height: u64) -> Option<Digest> {
        self.lock().host.l1.as_ref()?.tip(height)
    }

    /// How a chain in this state should settle the next merge, if the lane does not. `time` is that of
    /// the next block.
    pub(crate) fn exit(&self, chain: Chain, state: &State, time: u64) -> Option<Exit> {
        if state.rollup {
            let (height, tip) = (state.lane_height, state.lane_tip);
            let merge = self.decision(height, tip)?;
            // Usually the lane has it, too.
            let same = self.with_history(chain, |history| {
                let parent = if height == 0 { history.origin } else { tip };
                history.tip(height) == Some(parent)
                    && history.tip(height + 1)
                        == Some(block_digest(&Key { height: height + 1, parent }, &merge))
            });
            return (!same)
                .then(|| Exit::Settled(Box::new(Merge::decode(merge).expect("valid on the L1"))));
        }
        let inner = self.lock();
        let history = &inner.histories[chain.index()];
        if state.give_up == 0
            || !state.yielded && history.follows(state) && history.height > state.lane_height
        {
            return None;
        }
        let asset = Asset::from(chain);
        if let Some((report, since)) = &inner.reports[asset.other() as usize] {
            let mark = report.mark.clone();
            let (height, yielded) = mark.stage();
            if let Some(ahead) = height.checked_sub(state.lane_height).filter(|n| *n > 0) {
                // Usually the lane tells the same a moment later.
                let waited = (inner.host.now)().duration_since(*since).unwrap_or_default();
                let missing = report.merges.len().checked_sub(usize::try_from(ahead).ok()?)?;
                let merges = report.merges[missing..].to_vec();
                let fits = lane_tip(height, state.lane_tip, &merges) == Some(mark.header.lane_tip);
                let due = state.yielded || waited >= inner.host.patience;
                return (due && fits).then_some(Exit::Follow { mark, merges });
            }
            let same = (height, mark.header.lane_tip) == (state.lane_height, state.lane_tip);
            if asset == Asset::A && yielded && same {
                return Some(Exit::Abort(mark));
            }
        }
        state.may_yield(asset, time).then_some(Exit::Yield)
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
    /// The next join of `chain` after these merged blocks, if it is known.
    fn next_claim(&self, history: &History, chain: Asset) -> Option<&(Claim, SystemTime)> {
        self.claims.get(&self.place(chain, history.closed[chain as usize] + 1, || {
            // It is missing if a state sync is ahead of the lane.
            history.tip(history.height).unwrap_or(Digest::from([0; 32]))
        }))
    }

    /// `below` returns the merged block before the join.
    fn place(&self, chain: Asset, seq: u64, below: impl FnOnce() -> Digest) -> Place {
        let below = self.host.l1.as_ref().map_or(Digest::from([0; 32]), |_| below());
        (chain, seq, below)
    }

    /// Whether nobody needs this claim, because the join is closed, or was given up.
    fn passed(&self, (chain, seq, below): &Place) -> bool {
        let closed = |history: &History| history.closed[*chain as usize] >= *seq;
        let Some(l1) = &self.host.l1 else { return self.histories.iter().any(closed) };
        // Every merged block closes a join of both rollups. One with another number is invalid.
        let Some(height) = seq.checked_sub(1) else { return true };
        let elsewhere = |tip: Option<Digest>| tip.is_some_and(|tip| tip != *below);
        elsewhere(l1.tip(height))
            || self.histories.iter().any(|h| closed(h) && !elsewhere(h.tip(height)))
    }

    /// Forgets claims for joins that are closed.
    fn drop_closed(&mut self) {
        let mut claims = std::mem::take(&mut self.claims);
        claims.retain(|place, _| !self.passed(place));
        self.claims = claims;
        self.update_connection();
    }

    /// How far a chain has come for certain.
    fn stage(&self, chain: Asset) -> (u64, bool) {
        self.reports[chain as usize].as_ref().map_or((0, false), |(report, _)| report.mark.stage())
    }

    /// Whether both chains have applied all merged blocks that this validator knows of, or do not have to
    /// tell each other.
    fn settled(&self) -> bool {
        let stages = [Asset::A, Asset::B].map(|chain| self.stage(chain));
        let heights = self.histories.iter().map(|history| history.height);
        let top = heights.chain(stages.map(|(height, _)| height)).max();
        !self.host.reports()
            || stages.iter().all(|(height, yielded)| Some(*height) == top && !yielded)
    }

    /// Forgets merged blocks that the partner has applied.
    fn drop_owed(&mut self) {
        if let Some(l1) = &self.host.l1 {
            // Whoever brings merges to the L1 needs the others, unless they build on what it decided otherwise.
            for history in &mut self.histories {
                history.owed.retain(|height, (parent, _)| {
                    l1.tip(*height).is_none() && l1.tip(height - 1).is_none_or(|tip| tip == *parent)
                });
            }
            return;
        }
        for chain in [Asset::A, Asset::B] {
            let (height, _) = self.stage(chain.other());
            let owed = &mut self.histories[chain as usize].owed;
            *owed = owed.split_off(&height.saturating_add(1));
        }
    }

    /// The newest report from a chain, along with what the partner needs to follow it.
    fn full_report(&self, chain: Asset) -> Option<Report> {
        let (report, _) = self.reports[chain as usize].as_ref()?;
        let header = &report.mark.header;
        let (mut merges, mut below, mut size) = (Vec::new(), header.lane_tip, 0);
        let (partner, _) = self.stage(chain.other());
        for height in (partner.saturating_add(1)..=header.lane_height).rev().take(MAX_ITEMS) {
            let Some((parent, payload)) = self.histories[chain as usize].owed.get(&height) else {
                break;
            };
            size += payload.len();
            // The lane may have decided another block than the chain.
            if size > MAX_PAYLOAD
                || block_digest(&Key { height, parent: *parent }, payload) != below
            {
                break;
            }
            merges.push(Merge::decode(payload.clone()).expect("encoded by this validator"));
            below = *parent;
        }
        merges.reverse();
        // Someone else may have sent more.
        let own = Report { asks: false, mark: report.mark.clone(), below, merges };
        Some(if own.merges.len() > report.merges.len() { own } else { report.clone() })
    }

    fn accept_report(&mut self, report: Report) -> Submission {
        if !self.host.reports() {
            return Submission::Invalid;
        }
        let (chain, stage) = (report.mark.chain(), report.mark.stage());
        let (partner, _) = self.stage(chain.other());
        // Nothing to add if the partner is still where the sender thinks.
        self.asked |= report.asks && (partner > stage.0 || partner == stage.0 && !stage.1);
        let known = self.reports[chain as usize].as_ref();
        if known.is_some_and(|(known, _)| {
            (known.mark.stage(), known.merges.len()) >= (stage, report.merges.len())
        }) {
            return Submission::Unneeded;
        }
        let since = known.filter(|(known, _)| known.mark.stage().0 == stage.0).map(|(_, t)| *t);
        let genuine = report.links()
            && verify_mark(&report.mark, &self.verifiers)
            && report.merges.iter().all(|m| allowed(m, true) && verify_merge(m, &self.verifiers));
        if !genuine {
            return Submission::Invalid;
        }
        let since = since.unwrap_or_else(|| (self.host.now)());
        self.reports[chain as usize] = Some((report, since));
        self.drop_owed();
        self.update_connection();
        Submission::New
    }

    fn update_connection(&mut self) {
        let wanted = !self.claims.is_empty() || !self.settled();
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

/// Whether a quorum of its chain signed the mark.
pub(crate) fn verify_mark(mark: &Mark, verifiers: &[Scheme; 2]) -> bool {
    let verifier = &verifiers[mark.chain() as usize];
    mark.header.digest() == mark.finalization.proposal.payload
        && mark.finalization.verify(&mut rand::rng(), verifier, &Sequential)
}

/// Whether chains can decide such a merge, going by whether they only have one way to abort.
fn allowed(merge: &Merge, skips: bool) -> bool {
    match merge {
        Merge::Execute { .. } => true,
        Merge::Abort(_) => !skips,
        Merge::Skip => skips,
    }
}

/// Whether the merge runs the joins with this number. Where chains only abort with [`Merge::Skip`], every merged
/// block closes a join of both, so they all have the same numbers.
pub(crate) fn numbered(merge: &Merge, height: u64) -> bool {
    match merge {
        Merge::Execute { a, b } => a.seq == height && b.seq == height,
        Merge::Abort(claim) => claim.seq == height,
        Merge::Skip => true,
    }
}

/// Whether the rollups made the joins after the merged block `below`. One that has to give up blocks may have
/// finalized a join in them, which must not run in the place of the one that replaces it.
pub(crate) fn builds_on(merge: &Merge, below: Digest) -> bool {
    match merge {
        Merge::Execute { a, b } => [a, b].iter().all(|claim| claim.block.lane_tip == below),
        Merge::Abort(claim) => claim.block.lane_tip == below,
        Merge::Skip => true,
    }
}

/// Whether a merge is well-formed and `valid` accepts its claims.
pub(crate) fn verify_merge_with(merge: &Merge, valid: impl Fn(&Claim) -> bool) -> bool {
    match merge {
        Merge::Execute { a, b } => {
            (a.chain(), b.chain()) == (Asset::A, Asset::B) && valid(a) && valid(b)
        }
        Merge::Abort(claim) => valid(claim),
        Merge::Skip => true,
    }
}

fn verify_merge(merge: &Merge, verifiers: &[Scheme; 2]) -> bool {
    verify_merge_with(merge, |claim| verify_claim(claim, verifiers))
}

/// Runs a verified merge. Pure, so every validator of both chains gets the same result without
/// holding the other chain's state.
pub(crate) fn resolve(merge: &Merge) -> Resolution {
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
            let writes = View::new();
            return Resolution { closes, outcomes, writes, words, calls, skips: false };
        }
        Merge::Skip => {
            let (closes, writes) = ([true; 2], View::new());
            return Resolution { closes, outcomes, writes, words, calls, skips: true };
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
    let words = world.words;
    Resolution { closes: [true; 2], outcomes, writes, words, calls, skips: false }
}

/// Whether the merge closes the next join of every chain that it closes one of, if so many are closed.
/// Any other merge has no effect. It repeats an old one, or a captured chain made its join up.
pub(crate) fn fits(merge: &Merge, closed: &[u64; 2]) -> bool {
    let next = |claim: &Claim| claim.seq == closed[claim.chain() as usize] + 1;
    match merge {
        Merge::Execute { a, b } => next(a) && next(b),
        Merge::Abort(claim) => next(claim),
        Merge::Skip => true,
    }
}

impl Application for Merger {
    fn verify(&self, key: &Key, payload: &[u8]) -> bool {
        let inner = self.lock();
        let (verifiers, skips) = (inner.verifiers.clone(), inner.host.skips);
        let rollups = inner.host.l1.is_some();
        drop(inner);
        payload.len() <= MAX_PAYLOAD
            && Merge::decode(Bytes::copy_from_slice(payload)).is_ok_and(|merge| {
                allowed(&merge, skips)
                    && (!skips || numbered(&merge, key.height))
                    && (!rollups || builds_on(&merge, key.parent))
                    && verify_merge(&merge, &verifiers)
            })
    }

    fn abort(&self) -> Option<Bytes> {
        self.lock().host.skips.then(|| Merge::Skip.encode())
    }

    fn propose(&mut self, key: &Key) -> Option<Bytes> {
        let inner = self.lock();
        let history = inner.histories.iter().find(|h| h.tip(h.height) == Some(key.parent))?;
        if let Some(merge) = inner.host.l1.as_ref().and_then(|l1| l1.merge(key)) {
            return Some(merge);
        }
        let now = (inner.host.now)();
        let [a, b] = [Asset::A, Asset::B].map(|chain| inner.next_claim(history, chain));
        let waited = |since: &SystemTime| {
            now.duration_since(*since).unwrap_or_default() >= inner.host.patience
        };
        if let (Some((a, first)), Some((b, second))) = (a, b) {
            // Executing takes the votes of enough shared validators. If they do not answer, a skip
            // releases the locks. It can come too late, and then nothing else can be decided.
            let stuck = inner.host.skips && waited(first) && waited(second);
            let execute = || Merge::Execute { a: a.clone(), b: b.clone() };
            return Some(if stuck { Merge::Skip } else { execute() }.encode());
        }
        let (claim, since) = a.or(b)?;
        let abort = || if inner.host.skips { Merge::Skip } else { Merge::Abort(claim.clone()) };
        waited(since).then(|| abort().encode())
    }

    fn submit(&mut self, item: Bytes) -> Submission {
        let Some(claim) = Item::claim(&item) else {
            return match Item::decode(item) {
                Ok(Item::Report(report)) => self.lock().accept_report(report),
                _ => Submission::Invalid,
            };
        };
        // Every peer passes on every claim, and decoding the block inside takes long.
        let Ok((chain, seq, below)) = Claim::peek(&claim) else { return Submission::Invalid };
        let mut inner = self.lock();
        let place = inner.place(chain, seq, || below);
        if inner.claims.contains_key(&place) || inner.passed(&place) {
            return Submission::Unneeded;
        }
        let Ok(claim) = Claim::decode(claim) else { return Submission::Invalid };
        if !verify_claim(&claim, &inner.verifiers) {
            return Submission::Invalid;
        }
        let now = (inner.host.now)();
        inner.claims.insert(place, (claim, now));
        inner.update_connection();
        Submission::New
    }

    fn pending(&self) -> Vec<Bytes> {
        self.lock().claims.values().take(4).map(|(claim, _)| claim.item()).collect()
    }

    fn news(&mut self) -> Vec<Bytes> {
        let mut inner = self.lock();
        let (asks, asked) = (!inner.settled(), std::mem::take(&mut inner.asked));
        let report = |chain: Asset| match asked {
            true => inner.full_report(chain),
            // Merged blocks are large, so only those who ask get them.
            false if asks => {
                let (report, _) = inner.reports[chain as usize].as_ref()?;
                Some(Report { merges: vec![], ..report.clone() })
            }
            false => None,
        };
        let reports = [Asset::A, Asset::B].into_iter().filter_map(report);
        reports.map(|report| Item::Report(Report { asks, ..report }).encode()).collect()
    }

    fn agrees(&self, chain: Chain, next: &Key) -> bool {
        let tip = self.lock().histories[chain.index()].tip(next.height - 1);
        tip.is_none_or(|tip| tip == next.parent)
    }

    fn decided(&mut self, block: Decided) {
        let merge = Merge::decode(block.payload.clone()).expect("verified before voting");
        let resolution = resolve(&merge);
        let mut guard = self.lock();
        let history = &guard.histories[block.chain.index()];
        // Joins are large, and only a skip does not have them itself.
        let joined = [Asset::A, Asset::B].map(|chain| {
            let claim = (merge == Merge::Skip).then(|| guard.next_claim(history, chain));
            claim.flatten().map(|(claim, _)| claim.clone())
        });
        let Inner { histories, host, .. } = &mut *guard;
        let height = block.key.height;
        let history = &mut histories[block.chain.index()];
        history.height = height;
        history.tips.insert(height, block.digest);
        if host.skips && !history.exits.contains_key(&height) {
            history.owed.insert(height, (block.key.parent, block.payload));
        }
        if fits(&merge, &history.closed) {
            for (closed, closes) in history.closed.iter_mut().zip(resolution.closes) {
                *closed += u64::from(closes);
            }
            history.miss(&merge, &resolution.outcomes);
            history.absent = match &merge {
                Merge::Execute { .. } => None,
                Merge::Abort(claim) => Some(claim.chain().other()),
                Merge::Skip => {
                    // As far as this validator knows. All of this is only a preference.
                    history.note(joined.iter().flatten().collect(), 0, &resolution.outcomes);
                    match joined {
                        [Some(_), None] => Some(Asset::B),
                        [None, Some(_)] => Some(Asset::A),
                        _ => None,
                    }
                }
            };
            history.resolutions.insert(height, resolution);
        }
        guard.drop_owed();
        guard.drop_closed();
    }

    fn restore(&mut self, chain: Chain, next: &Key, closed: Bytes) {
        let closed =
            <(u64, u64)>::decode_cfg(closed, &((), ())).expect("encoded by this validator");
        let mut inner = self.lock();
        let history = &mut inner.histories[chain.index()];
        history.height = next.height - 1;
        history.tips = BTreeMap::from([(history.height, next.parent)]);
        // The lane may have decided others that the chain does not accept.
        history.resolutions.split_off(&next.height);
        history.closed = closed.into();
        history.missed.clear();
        history.absent = None;
        inner.drop_owed();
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
    use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};
    use std::sync::{
        LazyLock,
        atomic::{AtomicU64, Ordering},
    };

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
        certify_in(block.height + 1, block.digest(), signers)
    }

    pub(crate) fn certify_in(
        view: u64,
        block: Digest,
        signers: &[Scheme],
    ) -> Finalization<Scheme, Digest> {
        let round = Round::new(Epoch::zero(), ConsensusView::new(view));
        let proposal = Proposal::new(round, ConsensusView::new(view - 1), block);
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
            lane_tip: Digest::from([0; 32]),
            yielded: false,
            from_l1: false,
            transfers: vec![],
            calls: vec![],
            ethereum: vec![],
            join: Some(state.join(chain, vec![request.clone()]).unwrap()),
            exit: None,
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
            Merge::Skip => {}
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

    fn prove(chain: Asset, join: Join) -> Claim {
        let block = Block { join: Some(join.clone()), ..block(chain, &request(0)) };
        let finalization = certify(&block, &schemes(chain)[..3]);
        Claim { seq: join.seq, block, headers: vec![], finalization }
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
            skips: false,
            l1: None,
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

    /// A merger whose clock is the number, in seconds.
    fn timed(skips: bool) -> (Merger, Arc<AtomicU64>) {
        let clock = Arc::new(AtomicU64::new(0));
        let time = clock.clone();
        let host = Host {
            now: Box::new(move || {
                SystemTime::UNIX_EPOCH + Duration::from_secs(time.load(Ordering::Relaxed))
            }),
            l1: None,
            connect: Box::new(|_| {}),
            patience: Duration::from_secs(10),
            skips,
        };
        let verifiers = [Asset::A, Asset::B].map(|c| schemes(c).swap_remove(0));
        (Merger::new(host, verifiers, Sha256::hash(&[b"any"])), clock)
    }

    #[test]
    fn chains_with_few_shared_validators_only_skip() {
        let key = Key { height: 1, parent: Sha256::hash(&[b"any"]) };
        let [a, b] = [Asset::A, Asset::B].map(|chain| claim(chain, &request(0)));
        let abort = Merge::Abort(a.clone());
        for skips in [false, true] {
            let (mut merger, clock) = timed(skips);
            // Two ways to abort would let a chain decide both.
            assert_eq!(merger.verify(&key, &Merge::Skip.encode()), skips);
            assert_eq!(merger.verify(&key, &abort.encode()), !skips);
            assert_eq!(merger.abort(), skips.then(|| Merge::Skip.encode()));
            let execute = Merge::Execute { a: a.clone(), b: b.clone() };
            assert!(merger.verify(&key, &execute.encode()));

            let propose = |merger: &mut Merger, time| {
                clock.store(time, Ordering::Relaxed);
                merger.propose(&key).map(|payload| Merge::decode(payload).unwrap())
            };
            let gives_up = if skips { Merge::Skip } else { abort.clone() };
            assert_eq!(propose(&mut merger, 0), None);
            assert_eq!(merger.submit(a.item()), Submission::New);
            assert_eq!(propose(&mut merger, 9), None);
            assert_eq!(propose(&mut merger, 10), Some(gives_up.clone()));
            assert_eq!(merger.submit(b.item()), Submission::New);
            assert_eq!(propose(&mut merger, 19), Some(execute.clone()));
            // Too few shared validators seem to answer.
            let late = if skips { gives_up } else { execute };
            assert_eq!(propose(&mut merger, 20), Some(late));
        }
    }

    #[test]
    fn a_skip_closes_the_next_join_of_both_chains() {
        let (mut merger, _) = timed(true);
        let mut a = State::default();
        for seed in [50, 51] {
            a.balances.insert(Slot::Native(PrivateKey::from_seed(seed).id()), 10);
        }
        let mut b = a.clone();
        let (program, id) = (request(0), request(0).id());
        for height in 1..=3 {
            let join = a.join(Asset::A, vec![program.clone()]).unwrap();
            assert_eq!((join.seq, join.programs[0].last), (height, height == 3));
            for chain in Chain::ALL {
                let (key, payload) = (Key { height, parent: id }, Merge::Skip.encode());
                merger.decided(Decided { chain, key, digest: id, payload, partner_bound: true });
            }
            let history = merger.history(Chain::A);
            assert_eq!((history.closed, history.outcome(&id)), ([height; 2], None));
            assert!(!a.locks.is_empty() && a.settle(Asset::A, &history, height));
            // Only chain A knows that it gives up on the program.
            assert_eq!((a.locks.is_empty(), a.done(&id)), (true, height == 3));
            assert!(a.tries.contains_key(&id) != a.done(&id));
        }
        // Chain B never joined, and may not use those numbers any more.
        assert!(b.settle(Asset::B, &merger.history(Chain::B), 3) && b.idle(Asset::B));
        assert_eq!((b.closed(), b.done(&id)), (a.closed(), false));
        for (state, chain) in [(&mut a, Asset::A), (&mut b, Asset::B)] {
            assert_eq!(state.join(chain, vec![request(1)]).unwrap().seq, 4);
        }
    }

    /// Chains join, learn merged blocks late, and skip at any time.
    #[test]
    fn random_skips_keep_the_chains_in_step() {
        let mut r = StdRng::seed_from_u64(1);
        let (mut ran, mut late, mut unjoined) = (0, 0, 0);
        for _ in 0..60 {
            let (mut merger, _) = timed(true);
            let start = |seeds: [u64; 2]| {
                let mut state = State::default();
                for seed in seeds {
                    state.balances.insert(Slot::Native(PrivateKey::from_seed(seed).id()), 500);
                }
                state
            };
            let mut states = [start([50, 51]), start([50, 51])];
            let mut lane: Vec<Merge> = vec![];
            let mut claims: [Vec<Claim>; 2] = Default::default();
            for _ in 0..100 {
                let c = r.random_range(0..2);
                let (chain, asset) = (Chain::ALL[c], [Asset::A, Asset::B][c]);
                match r.random_range(0..5) {
                    0..=1 => {
                        let seen = states[c].lane_height;
                        // Often the same programs as the partner.
                        let open = (0..12).map(request).filter(|r| !states[c].done(&r.id()));
                        let mut batch: Vec<_> = open.take(r.random_range(1..=3)).collect();
                        batch.sort_by_key(Request::rank);
                        let mut next = states[c].clone();
                        if let Some(join) = next.join(asset, batch) {
                            late += usize::from((seen as usize) < lane.len());
                            states[c] = next;
                            claims[c].push(prove(asset, join));
                        }
                    }
                    2 => {
                        let closed = merger.history(chain).closed;
                        let next = |c: usize| claims[c].iter().find(|j| j.seq == closed[c] + 1);
                        let all = merger.history(chain).height as usize == lane.len();
                        lane.push(match (next(0), next(1)) {
                            (Some(a), Some(b)) if all && r.random_ratio(3, 4) => {
                                Merge::Execute { a: a.clone(), b: b.clone() }
                            }
                            _ if r.random_ratio(1, 3) => Merge::Skip,
                            _ => continue,
                        });
                    }
                    3 => {
                        let height = merger.history(chain).height + 1;
                        let Some(merge) = lane.get(height as usize - 1) else { continue };
                        let digest = Sha256::hash(&[b"any"]);
                        let (key, payload) = (Key { height, parent: digest }, merge.encode());
                        let decided = Decided { chain, key, digest, payload, partner_bound: true };
                        merger.decided(decided);
                    }
                    _ => {
                        let history = merger.history(chain);
                        let to = r.random_range(states[c].lane_height..=history.height);
                        let before = states[c].joined;
                        assert!(states[c].settle(asset, &history, to));
                        unjoined += states[c].joined - before;
                    }
                }
                for (state, asset) in states.iter().zip([Asset::A, Asset::B]) {
                    assert_eq!(state.locks.is_empty(), state.idle(asset));
                    assert!(state.joined - state.closed()[asset as usize] <= 1);
                }
            }
            for (c, asset) in [Asset::A, Asset::B].into_iter().enumerate() {
                let chain = Chain::ALL[c];
                for height in merger.history(chain).height + 1..=lane.len() as u64 {
                    let digest = Sha256::hash(&[b"any"]);
                    let payload = lane[height as usize - 1].encode();
                    let key = Key { height, parent: digest };
                    merger.decided(Decided { chain, key, digest, payload, partner_bound: true });
                }
                let history = merger.history(chain);
                assert!(states[c].settle(asset, &history, history.height));
            }
            let [a, b] = [Chain::A, Chain::B].map(|chain| merger.history(chain));
            assert_eq!((a.closed, states[0].closed()), (b.closed, states[1].closed()));
            assert_eq!(a.closed[0], a.closed[1], "each merge closes one join of both");
            for (state, asset) in states.iter().zip([Asset::A, Asset::B]) {
                let total = state.balances.values().sum::<u64>() + state.get(&Slot::Fees);
                assert_eq!(total, 1000, "chain {asset:?}");
            }
            for id in (0..12).map(|nonce| request(nonce).id()) {
                assert_eq!(a.outcome(&id), b.outcome(&id));
                ran += usize::from(a.outcome(&id) == Some(true));
            }
        }
        assert!(ran > 50 && late > 50 && unjoined > 50, "{ran} {late} {unjoined}");
    }

    fn mark(state: &State, chain: Asset) -> Mark {
        let block = Block {
            lane_height: state.lane_height,
            lane_tip: state.lane_tip,
            yielded: state.yielded,
            from_l1: false,
            join: None,
            ..block(chain, &request(0))
        };
        Mark { header: block.header(), finalization: certify(&block, &schemes(chain)[..3]) }
    }

    fn report(state: &State, chain: Asset) -> Report {
        let mark = mark(state, chain);
        Report { asks: false, below: mark.header.lane_tip, mark, merges: vec![] }
    }

    /// Two chains that joined, with one block each. Chain B may give up its say after 100 ms.
    fn stuck() -> ([State; 2], Merger) {
        let (merger, _) = timed(true);
        let states = [Asset::A, Asset::B].map(|chain| {
            let mut state = State::default();
            state.give_up = 100;
            for seed in [50, 51] {
                state.balances.insert(Slot::Native(PrivateKey::from_seed(seed).id()), 500);
            }
            assert!(state.settle(chain, &merger.history(Chain::ALL[chain as usize]), 0));
            assert!(state.begin(chain, 0));
            state.join(chain, vec![request(0)]).unwrap();
            state
        });
        (states, merger)
    }

    #[test]
    fn chain_a_decides_once_chain_b_gives_up_its_say() {
        let ([mut a, mut b], _) = stuck();
        let abort = |b: &State| Exit::Abort(mark(b, Asset::B));
        let never = |state: &State| {
            let mut state = state.clone();
            state.give_up = 0;
            state
        };
        assert!(!a.clone().exit(Asset::A, &abort(&b), 1000), "chain B may have committed");
        assert!(!a.clone().exit(Asset::A, &Exit::Yield, 1000), "chain B may wait for chain A");
        assert!(!b.clone().exit(Asset::B, &Exit::Yield, 99), "too early");
        assert!(!never(&b).exit(Asset::B, &Exit::Yield, 1000));
        assert!(b.exit(Asset::B, &Exit::Yield, 100));
        assert!(!b.clone().exit(Asset::B, &Exit::Yield, 200), "once is enough");
        assert!(!b.idle(Asset::B) && !b.locks.is_empty(), "chain B only waits");

        // The lane can still tell chain B something, but it does not listen any more.
        let (mut merger, _) = timed(true);
        let (parent, payload) = (Sha256::hash(&[b"any"]), Merge::Skip.encode());
        let key = Key { height: 1, parent };
        let digest = block_digest(&key, &payload);
        for chain in Chain::ALL {
            let payload = payload.clone();
            merger.decided(Decided { chain, key, digest, payload, partner_bound: true });
        }
        assert!(!b.clone().settle(Asset::B, &merger.history(Chain::B), 1));
        assert!(!b.clone().exit(Asset::B, &abort(&b), 1000), "nor does it abort by itself");

        let follow = |mark: &Mark, merges: &[Merge]| Exit::Follow {
            mark: mark.clone(),
            merges: merges.to_vec(),
        };
        let mut ahead = b.clone();
        ahead.lane_height += 1;
        assert!(!a.clone().exit(Asset::A, &abort(&ahead), 1000), "of another merge");
        let mut other = b.clone();
        other.lane_tip = request(1).id();
        assert!(!a.clone().exit(Asset::A, &abort(&other), 1000), "on top of another one");
        assert!(!never(&a).exit(Asset::A, &abort(&b), 1000));
        assert!(a.exit(Asset::A, &abort(&b), 1000));
        assert_eq!((a.lane_height, a.lane_tip), (1, digest), "as if the lane had skipped it");
        assert!(a.idle(Asset::A) && a.locks.is_empty());
        assert!(!a.clone().exit(Asset::A, &abort(&b), 1000), "only once");

        let shown = mark(&a, Asset::A);
        let (skip, execute) = (
            Merge::Skip,
            Merge::Execute { a: claim(Asset::A, &request(0)), b: claim(Asset::B, &request(0)) },
        );
        assert!(!b.clone().exit(Asset::B, &follow(&shown, &[]), 1000));
        assert!(!b.clone().exit(Asset::B, &follow(&shown, &[execute]), 1000), "not what A did");
        assert!(!b.clone().exit(Asset::B, &follow(&shown, &[skip.clone(), skip.clone()]), 1000));
        assert!(b.exit(Asset::B, &follow(&shown, &[skip]), 1000));
        assert!(b.idle(Asset::B) && b.locks.is_empty() && !b.yielded);
        assert_eq!((b.lane_height, b.lane_tip, b.closed()), (1, digest, a.closed()));
    }

    #[test]
    fn blocks_with_an_exit_say_so() {
        let ([_, b], merger) = stuck();
        let history = merger.history(Chain::B);
        let good = Block {
            height: 2,
            time: 100,
            lane_tip: b.lane_tip,
            yielded: true,
            join: None,
            exit: Some(Exit::Yield),
            ..block(Asset::B, &request(0))
        };
        assert_eq!(Block::decode(good.encode()).unwrap(), good);
        let run = |block: &Block| b.clone().execute(Asset::B, &history, block);
        assert!(run(&good).unwrap().yielded);
        for wrong in [
            Block { yielded: false, ..good.clone() },
            Block { exit: None, ..good.clone() },
            Block { lane_height: 1, ..good.clone() },
            Block { lane_tip: request(0).id(), ..good.clone() },
            Block { time: 99, ..good.clone() },
        ] {
            assert!(run(&wrong).is_none(), "{:?}", wrong.header());
            assert_ne!(wrong.digest(), good.digest());
        }
        // The partner has to be able to read a join, and a merged block could make it too large.
        let ([a, mut b], merger) = stuck();
        assert!(b.exit(Asset::B, &Exit::Yield, 100));
        let mut next = a.clone();
        let exit = Exit::Abort(mark(&b, Asset::B));
        assert!(next.exit(Asset::A, &exit, 100) && next.begin(Asset::A, 100));
        let with = |join| Block {
            height: 2,
            time: 100,
            lane_height: 1,
            lane_tip: next.lane_tip,
            join,
            exit: Some(exit.clone()),
            ..block(Asset::A, &request(0))
        };
        let run = |block| a.clone().execute(Asset::A, &merger.history(Chain::A), &block).is_some();
        assert!(run(with(None)));
        assert!(!run(with(next.clone().join(Asset::A, vec![request(1)]))));
    }

    #[test]
    fn only_quorums_can_say_what_a_chain_applied() {
        let ([a, b], _) = stuck();
        let (mut merger, _) = timed(true);
        let good = report(&b, Asset::B);
        let submit = |merger: &mut Merger, report: &Report| {
            merger.submit(Item::Report(report.clone()).encode())
        };
        let mut forged = good.clone();
        forged.mark.header.yielded = true;
        assert_eq!(submit(&mut merger, &forged), Submission::Invalid);
        let mut stolen = good.clone();
        stolen.mark.header.chain = Asset::A;
        stolen.mark.finalization.proposal.payload = stolen.mark.header.digest();
        assert_eq!(submit(&mut merger, &stolen), Submission::Invalid, "signed by chain B");
        assert!(!merger.proves(Chain::A, &Exit::Abort(forged.mark)));
        assert!(merger.proves(Chain::A, &Exit::Abort(good.mark.clone())));
        assert!(!merger.proves(Chain::B, &Exit::Abort(good.mark.clone())), "its own mark");
        let extra = Report { merges: vec![Merge::Skip], ..good.clone() };
        assert_eq!(submit(&mut merger, &extra), Submission::Invalid, "leads somewhere else");

        assert_eq!(submit(&mut timed(false).0, &good), Submission::Invalid, "nobody needs it");
        assert_eq!(submit(&mut merger, &good), Submission::New);
        assert_eq!(submit(&mut merger, &good), Submission::Unneeded);
        assert_eq!(submit(&mut merger, &report(&a, Asset::A)), Submission::New);
        assert!(!merger.connected() && merger.news().is_empty(), "both are at the start");
        let mut yielded = b.clone();
        assert!(yielded.exit(Asset::B, &Exit::Yield, 100));
        assert_eq!(submit(&mut merger, &report(&yielded, Asset::B)), Submission::New);
        assert_eq!(submit(&mut merger, &good), Submission::Unneeded, "that was before");
        assert!(merger.connected());
        assert_eq!(merger.news().len(), 2);
        // A captured partner can say anything.
        let mut far = b.clone();
        far.lane_height = u64::MAX;
        let (mut fresh, _) = timed(true);
        assert_eq!(submit(&mut fresh, &report(&far, Asset::B)), Submission::New);
        assert_eq!(submit(&mut fresh, &report(&a, Asset::A)), Submission::New);
        assert!(fresh.lock().full_report(Asset::A).unwrap().merges.is_empty());
        assert_eq!(fresh.exit(Chain::A, &a, 0), None);
        assert_eq!(merger.exit(Chain::A, &a, 0), Some(Exit::Abort(mark(&yielded, Asset::B))));
        // Joins that nobody certified make a merged block worthless.
        let mut lies = claim(Asset::B, &request(0));
        lies.block.join.as_mut().unwrap().locked[0].1 += 1;
        let merge = Merge::Execute { a: claim(Asset::A, &request(0)), b: lies };
        let follow = |merges| Exit::Follow { mark: good.mark.clone(), merges };
        assert!(!merger.proves(Chain::A, &follow(vec![merge])));
        assert!(
            !merger.proves(Chain::A, &follow(vec![Merge::Abort(claim(Asset::A, &request(0)))]))
        );
        assert!(merger.proves(Chain::A, &follow(vec![Merge::Skip])));
    }

    /// The lane tells the chains what it decided late or never, and they settle the rest themselves.
    #[test]
    fn random_exits_keep_the_chains_in_step() {
        let mut r = StdRng::seed_from_u64(2);
        let mut seen = BTreeMap::<&str, usize>::new();
        for _ in 0..40 {
            let clock = Arc::new(AtomicU64::new(0));
            let mut mergers = [0, 1].map(|_| {
                let (time, merger) = (clock.clone(), timed(true).0);
                merger.lock().host.now = Box::new(move || {
                    SystemTime::UNIX_EPOCH + Duration::from_millis(time.load(Ordering::Relaxed))
                });
                merger.lock().host.patience = Duration::from_millis(50);
                merger
            });
            let mut states = [0, 1].map(|_| {
                let mut state = State::default();
                state.give_up = 100;
                for seed in [50, 51] {
                    state.balances.insert(Slot::Native(PrivateKey::from_seed(seed).id()), 500);
                }
                state
            });
            // What the lane decides after each merged block, and what each chain did.
            let mut lane: BTreeMap<Key, Merge> = BTreeMap::new();
            let mut done: [Vec<Digest>; 2] = Default::default();
            let mut claims: [Vec<Claim>; 2] = Default::default();
            for step in 0..200 {
                let time = clock.fetch_add(10, Ordering::Relaxed) + 10;
                let c = r.random_range(0..2);
                let (chain, asset) = (Chain::ALL[c], [Asset::A, Asset::B][c]);
                match r.random_range(0..4) {
                    // The lane decides, for one chain at first, unless it is stuck.
                    0 => {
                        let history = mergers[c].history(chain);
                        let height = history.height + 1;
                        let key = Key { height, parent: history.tip(height - 1).unwrap() };
                        let stuck = height % 3 == 0 && r.random_ratio(9, 10);
                        let next = |c: usize| {
                            claims[c].iter().find(|claim| claim.seq == history.closed[c] + 1)
                        };
                        if !lane.contains_key(&key) && !stuck {
                            let merge = match (next(0), next(1)) {
                                (Some(a), Some(b)) => Merge::Execute { a: a.clone(), b: b.clone() },
                                (None, None) => continue,
                                _ if r.random_ratio(1, 4) => Merge::Skip,
                                _ => continue,
                            };
                            lane.insert(key, merge);
                        }
                        // Only sometimes tells both.
                        if let Some(merge) = lane.get(&key).filter(|_| !stuck) {
                            let payload = merge.encode();
                            let digest = block_digest(&key, &payload);
                            let decided =
                                Decided { chain, key, digest, payload, partner_bound: true };
                            mergers[c].decided(decided);
                        }
                    }
                    // The chain hears from its partner.
                    1 => {
                        let partner = &mergers[1 - c];
                        let news = partner.lock().full_report(asset.other());
                        if let Some(news) = news {
                            assert!(news.links());
                            mergers[c].submit(Item::Report(news).encode());
                        }
                    }
                    // The chain makes a block.
                    _ => {
                        let (merger, before) = (&mut mergers[c], states[c].clone());
                        let exit = merger.exit(chain, &before, time);
                        let mut state = before.clone();
                        let history = merger.history(chain);
                        let follows = state.lane_height == 0 || history.follows(&state);
                        let to = match follows && exit.is_none() && !state.yielded {
                            true => history.height,
                            false => state.lane_height,
                        };
                        assert!(state.settle(asset, &history, to));
                        let below = state.lane_tip;
                        if let Some(exit) = &exit {
                            *seen
                                .entry(match exit {
                                    Exit::Yield => "yield",
                                    Exit::Abort(_) => "abort",
                                    Exit::Follow { .. } if before.yielded => "follow after yield",
                                    Exit::Follow { .. } => "follow",
                                    Exit::Settled(_) => unreachable!("they have no L1"),
                                })
                                .or_default() += 1;
                            assert!(merger.proves(chain, exit));
                            assert!(state.exit(asset, exit, time));
                            let mut below = below;
                            for (height, merge) in (before.lane_height + 1..).zip(exit.merges()) {
                                let fits = fits(merge, &before.closed());
                                merger.exited(chain, height, below, merge, fits);
                                below =
                                    lane_tip(height, below, std::slice::from_ref(merge)).unwrap();
                                done[c].push(below);
                            }
                            if !exit.merges().is_empty() {
                                let ahead = history.height > before.lane_height;
                                *seen.entry("lane decided otherwise").or_default() +=
                                    usize::from(ahead);
                                let next = Key { height: state.lane_height + 1, parent: below };
                                merger.restore(
                                    chain,
                                    &next,
                                    <(u64, u64)>::from(state.closed()).encode(),
                                );
                            }
                        } else {
                            done[c].extend(
                                (before.lane_height + 1..=to).map(|h| history.tip(h).unwrap()),
                            );
                        }
                        assert!(state.begin(asset, time));
                        let programs = [request(step), request(step / 7 % 20)];
                        let mut batch: Vec<_> =
                            programs.into_iter().filter(|r| state.ready(asset, r)).collect();
                        batch.sort_by_key(Request::rank);
                        batch.dedup();
                        let mut next = state.clone();
                        if exit.is_none()
                            && let Some(join) = next.join(asset, batch)
                        {
                            claims[c].push(prove(asset, join));
                            state = next;
                        }
                        merger.submit(Item::Report(report(&state, asset)).encode());
                        states[c] = state;
                    }
                }
                let both = done[0].len().min(done[1].len());
                assert_eq!(done[0][..both], done[1][..both], "the chains disagree");
                for (state, done) in states.iter().zip(&done) {
                    assert_eq!(state.lane_height as usize, done.len());
                    let total = state.balances.values().sum::<u64>() + state.get(&Slot::Fees);
                    assert_eq!(total, 1000);
                }
            }
            *seen.entry("merges").or_default() += done[0].len();
        }
        for (what, least) in [
            ("yield", 50),
            ("abort", 30),
            ("follow", 20),
            ("follow after yield", 50),
            ("lane decided otherwise", 20),
            ("merges", 200),
        ] {
            assert!(seen.get(what).is_some_and(|times| *times >= least), "{seen:?}");
        }
    }

    #[test]
    fn a_skipped_program_goes_first_in_the_next_join() {
        let (mut merger, _) = timed(true);
        assert_eq!(merger.submit(claim(Asset::A, &request(0)).item()), Submission::New);
        assert!(merger.connected());
        let (parent, chain) = (Sha256::hash(&[b"any"]), Chain::A);
        let (key, payload) = (Key { height: 1, parent }, Merge::Skip.encode());
        merger.decided(Decided { chain, key, digest: parent, payload, partner_bound: true });
        let history = merger.history(Chain::A);
        assert_eq!(history.missed().keys().copied().collect::<Vec<_>>(), [request(0).id()]);
        assert_eq!(history.absent, Some(Asset::B));
        assert!(merger.lock().claims.is_empty(), "it is closed");
        assert!(merger.connected(), "until both chains have applied the merge");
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
            let place = (claim.chain(), claim.seq, claim.block.lane_tip);
            assert_eq!(Claim::peek(&claim.encode()).unwrap(), place);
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
