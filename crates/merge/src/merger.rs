//! The lane application: decides what goes into merged blocks and what they do.
use crate::tx::{Asset, Claim, Merge, Scheme, View};
use bytes::Bytes;
use chimera_lane::{Application, Chain, Decided, Key, Submission};
use commonware_codec::{Decode as _, DecodeExt as _, Encode as _, RangeCfg};
use commonware_consensus::simplex::types::Finalization;
use commonware_cryptography::sha256::Digest;
use commonware_parallel::Sequential;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, hash_map::Entry},
    sync::{Arc, Mutex, MutexGuard},
    time::{Duration, SystemTime},
};

/// Largest merged block or claim.
pub const MAX_PAYLOAD: usize = 256 * 1024;

/// The effect of a merged block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolution {
    /// The request it settles.
    pub request: Digest,
    /// New balances of the locked accounts, or `None` if the merge failed or was aborted.
    pub writes: Option<View>,
}

/// Merged blocks as one chain decided them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct History {
    /// Last decided height.
    pub height: u64,
    /// Merged blocks by height. Old ones are missing.
    tips: BTreeMap<u64, Digest>,
    /// Effects by height. A repeated request has no effect and no entry. Old ones are missing.
    pub resolutions: BTreeMap<u64, Resolution>,
    /// Height that settled each request.
    settled: HashMap<Digest, u64>,
}

impl History {
    /// Whether the request was settled at or below `height`.
    pub fn settled(&self, request: &Digest, height: u64) -> bool {
        self.settled.get(request).is_some_and(|h| *h <= height)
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
    /// Finalized joins of unsettled requests, and when they arrived.
    claims: BTreeMap<(Digest, Asset), (Claim, SystemTime)>,
    connected: bool,
}

/// One validator's lane application. Clones share state with its base chains.
#[derive(Clone)]
pub struct Merger(Arc<Mutex<Inner>>);

impl Merger {
    /// Creates an application with no history.
    pub fn new(host: Host, verifiers: [Scheme; 2], genesis: Digest) -> Self {
        let history = History {
            height: 0,
            tips: BTreeMap::from([(0, genesis)]),
            resolutions: BTreeMap::new(),
            settled: HashMap::new(),
        };
        let histories = [history.clone(), history];
        let claims = BTreeMap::new();
        Self(Arc::new(Mutex::new(Inner { host, verifiers, histories, claims, connected: false })))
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

    /// Forgets what the merged blocks below `height` did, but not which requests they settled.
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
    let chain = claim.chain();
    let complete = |join: &crate::tx::Join| {
        let footprint = join.request.footprint();
        let own = footprint.into_iter().filter(|(other, _)| *other == chain).map(|(_, slot)| slot);
        own.eq(join.locked.iter().map(|(slot, _)| slot.clone()))
    };
    claim.join().is_some_and(|join| complete(join) && join.request.verify())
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
            a.request == b.request
                && (a.chain(), b.chain()) == (Asset::A, Asset::B)
                && valid(a)
                && valid(b)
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
    match merge {
        Merge::Execute { a, b } => {
            let mut view = View::new();
            for claim in [a, b] {
                let join = claim.join().expect("verified");
                view.extend(join.locked.iter().map(|(k, v)| ((claim.chain(), k.clone()), *v)));
            }
            let request = &a.join().expect("verified").request;
            Resolution { request: a.request, writes: request.execute(view) }
        }
        Merge::Abort(claim) => Resolution { request: claim.request, writes: None },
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
        let mut abort = None;
        for ((request, asset), (claim, since)) in &inner.claims {
            if history.settled.contains_key(request) {
                continue;
            }
            let partner = inner.claims.get(&(*request, Asset::B));
            if let (Asset::A, Some((b, _))) = (asset, partner) {
                return Some(Merge::Execute { a: claim.clone(), b: b.clone() }.encode());
            }
            let waited = now.duration_since(*since).unwrap_or_default();
            if waited >= inner.host.patience && abort.is_none() {
                abort = Some(Merge::Abort(claim.clone()).encode());
            }
        }
        abort
    }

    fn submit(&mut self, item: Bytes) -> Submission {
        // Every peer passes on every claim, and decoding the block inside takes long.
        let Ok(key) = Claim::peek(&item) else { return Submission::Invalid };
        let mut inner = self.lock();
        if inner.claims.contains_key(&key)
            || inner.histories.iter().any(|h| h.settled.contains_key(&key.0))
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
        let request = resolution.request;
        if let Entry::Vacant(entry) = history.settled.entry(request) {
            entry.insert(height);
            history.resolutions.insert(height, resolution);
        }
        inner.claims.retain(|(r, _), _| *r != request);
        inner.update_connection();
    }

    fn restore(&mut self, chain: Chain, next: &Key, state: Bytes) {
        let settled = BTreeSet::<Digest>::decode_cfg(state, &(RangeCfg::from(..), ()))
            .expect("encoded by this validator");
        let mut inner = self.lock();
        inner.claims.retain(|(request, _), _| !settled.contains(request));
        let history = &mut inner.histories[chain.index()];
        history.height = next.height - 1;
        history.tips = BTreeMap::from([(history.height, next.parent)]);
        // The exact height no longer matters to anyone.
        let old = settled.into_iter().map(|request| (request, 0));
        history.settled = old.chain(std::mem::take(&mut history.settled)).collect();
        inner.update_connection();
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        market::Slot,
        state::State,
        tx::{Block, Op, Request},
    };
    use commonware_consensus::{
        simplex::types::{Finalize, Proposal},
        types::{Epoch, Round, View as ConsensusView},
    };
    use commonware_cryptography::{Hasher as _, Sha256, Signer as _, ed25519::PrivateKey};
    use commonware_utils::{
        TryCollect as _, non_empty,
        ordered::{BiMap, Set},
    };

    /// Four validators per chain, so a quorum is three.
    pub(crate) fn schemes(chain: Asset) -> Vec<Scheme> {
        let base = 10 * chain as u64;
        let keys: Vec<_> = (base..base + 4).map(PrivateKey::from_seed).collect();
        let set: Set<_> = keys.iter().map(|k| k.public_key()).try_collect().unwrap();
        let namespace = [b'c', chain as u8];
        keys.into_iter()
            .map(|k| Scheme::signer(&namespace, BiMap::from(set.clone()), k).unwrap())
            .collect()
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
            from: from.public_key(),
            to: to.public_key(),
            amount: 7,
        };
        Request::sign(vec![step(Asset::A, &x, &y), step(Asset::B, &y, &x)], nonce, &[&x, &y])
    }

    fn block(chain: Asset, request: &Request) -> Block {
        let mut state = State::default();
        for seed in [50, 51] {
            state.balances.insert(Slot::Native(PrivateKey::from_seed(seed).public_key()), 10);
        }
        Block {
            chain,
            parent: Sha256::hash(&[b"parent"]),
            height: 1,
            lane_height: 0,
            transfers: vec![],
            calls: vec![],
            joins: vec![state.join(chain, request).unwrap()],
            state: None,
        }
    }

    pub(crate) fn claim(chain: Asset, request: &Request) -> Claim {
        let block = block(chain, request);
        let finalization = certify(&block, &schemes(chain)[..3]);
        Claim { request: request.id(), block, headers: vec![], finalization }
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
            assert_eq!(Claim::peek(&claim.encode()).unwrap(), (claim.request, claim.chain()));
        }

        assert!(!ok(&execute(&b, &a)), "sides swapped");
        assert!(!ok(&execute(&a, &a)), "one chain twice");
        assert!(!ok(&execute(&a, &claim(Asset::B, &request(1)))), "different requests");

        let mut richer = a.clone();
        richer.block.joins[0].locked[0].1 += 1;
        assert!(!ok(&execute(&richer, &b)), "balance changed after finalization");

        // Even a real quorum cannot sign for the other chain.
        let mut forged = a.clone();
        forged.finalization = certify(&forged.block, &schemes(Asset::B)[..3]);
        assert!(!ok(&execute(&forged, &b)), "A's join certified by B's validators");

        // A certified join must lock exactly the chain's side of the footprint.
        let mut partial = block(Asset::A, &request(0));
        partial.joins[0].locked.pop();
        let finalization = certify(&partial, &schemes(Asset::A)[..3]);
        let partial = Claim { request: a.request, block: partial, headers: vec![], finalization };
        assert!(!ok(&execute(&partial, &b)), "missing account");

        // A later certificate proves the join only through an unbroken chain of headers.
        let later = |parent| {
            let child = Block { joins: vec![], parent, ..block(Asset::A, &request(0)) };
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
