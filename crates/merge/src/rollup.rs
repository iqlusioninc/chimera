//! Merges between two rollups that settle on the same L1, see `docs/rollups.md`.
//!
//! Both rollups run the chains of this crate. Their validators are the sequencers: each committee finalizes
//! its own blocks, and both decide together about merges in the lane. That **confirms** a merge, and both
//! rollups go on from there at once.
//!
//! The [`Contract`] **decides**. It only believes proofs. It runs a merge once both joins are proven, or skips it if
//! that takes too long, and then accepts proofs of blocks that applied what it decided.
//!
//! There is no real L1 here and no real proof. A [`Proof`] is a value that can only be made by running
//! what it is about. `proofs/Rollup` has a model of the contract, and what is proven about it.
use crate::{
    base,
    merger::{Decisions, History, numbered, resolve, verify_join, verify_merge_with},
    state::State,
    sync,
    tx::{Asset, Block, Header, Merge, Scheme, UserId, WITHDRAWN, lane_tip},
};
use bytes::Bytes;
use chimera_lane::{Chain, Key};
use commonware_codec::{DecodeExt as _, Encode as _};
use commonware_consensus::{simplex::types::Finalization, types::Round};
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
use commonware_parallel::Sequential;
use std::{
    collections::{BTreeMap, VecDeque},
    ops::Deref,
    sync::{Arc, Mutex},
};

const ASSETS: [Asset; 2] = [Asset::A, Asset::B];

/// Stands in for a validity proof of a statement. Only this module can make one, and only by running the
/// computation, so whoever has one can believe it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof<T>(T);

impl<T> Deref for Proof<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

/// Says that some blocks are valid on top of each other, and what they did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transition {
    /// The rollup.
    pub chain: Asset,
    /// Commits to all accounts before them.
    pub before: Digest,
    /// And after them.
    pub after: Digest,
    /// The block that they build on.
    pub parent: Digest,
    /// The last of them.
    pub last: Digest,
    /// Its time.
    pub time: u64,
    /// How many merges the rollup has applied then, and the digest of the last, which commits to all.
    pub merged: (u64, Digest),
    /// Digest of the join that is open then.
    pub open: Option<Digest>,
    /// Whether any of the blocks has a join.
    pub joins: bool,
    /// What users withdrew.
    pub withdrawn: BTreeMap<(Asset, UserId), u64>,
}

impl Proof<Transition> {
    /// Runs the blocks on top of this state, which is after a block with the digest `parent`. `merges` are the
    /// merged blocks that they apply from the lane, whoever confirmed them, and `origin` is what the
    /// first merged block of all builds on. Also returns the state after them, or `None` if a block is invalid.
    pub fn of_blocks(
        chain: Asset,
        origin: Digest,
        parent: Digest,
        state: &State,
        blocks: &[Block],
        merges: &[Merge],
    ) -> Option<(Self, State)> {
        let mut withdrawn = BTreeMap::new();
        let mut withdraw = |(asset, user, amount)| {
            let sum = withdrawn.entry((asset, user)).or_insert(0u64);
            *sum = sum.checked_add(amount)?;
            Some(())
        };
        let formed = |merge: &Merge| verify_merge_with(merge, verify_join);
        if !state.rollup || !merges.iter().all(formed) {
            return None;
        }
        let (mut now, mut below, mut merges) = (state.clone(), parent, merges);
        for block in blocks {
            if block.parent != below || block.height != now.height + 1 {
                return None;
            }
            let mut count = 0;
            if block.exit.is_none() {
                count = usize::try_from(block.lane_height.checked_sub(now.lane_height)?).ok()?;
            } else if !block.exit.iter().flat_map(|exit| exit.merges()).all(formed) {
                return None;
            }
            let (applied, rest) = merges.split_at_checked(count)?;
            let history = History::replay(&now, origin, applied)?;
            now = now.execute(chain, &history, block)?;
            merges = rest;
            below = block.digest();
            let payments = block.transfers.iter().filter(|t| t.to == WITHDRAWN);
            payments.map(|t| (t.asset, t.from, t.amount)).try_for_each(&mut withdraw)?;
            block.calls.iter().filter_map(|c| c.withdrawal()).try_for_each(&mut withdraw)?;
        }
        let transition = Transition {
            chain,
            before: sync::commitment(state),
            after: sync::commitment(&now),
            parent,
            last: below,
            time: now.time,
            merged: (now.lane_height, now.lane_tip),
            open: now.open_join(),
            joins: blocks.iter().any(|block| block.join.is_some()),
            withdrawn,
        };
        (!blocks.is_empty()).then_some((Self(transition), now))
    }
}

/// Says what a merge does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Effect {
    /// Digest of the merge.
    pub merge: Digest,
    /// Digests of the joins of both rollups.
    pub joins: [Digest; 2],
    /// For each rollup, how much of each asset its join locked, and how much is there afterwards.
    pub moves: [[(u64, u64); 2]; 2],
}

impl Proof<Effect> {
    /// Runs the merge. `None` if it is malformed, or runs nothing.
    pub fn of_merge(merge: &Merge) -> Option<Self> {
        let Merge::Execute { a, b } = merge else { return None };
        if !verify_merge_with(merge, verify_join) {
            return None;
        }
        let joins = [a.join()?, b.join()?];
        let writes = resolve(merge).writes;
        let mut moves = [[(0u64, 0u64); 2]; 2];
        for (chain, join) in ASSETS.into_iter().zip(joins) {
            for (slot, old) in &join.locked {
                let Some(asset) = slot.asset(chain) else { continue };
                let (before, after) = &mut moves[chain as usize][asset as usize];
                *before = before.checked_add(*old)?;
                *after = after.checked_add(*writes.get(&(chain, slot.clone()))?)?;
            }
        }
        let digests = joins.map(|join| Sha256::hash(&[join.encode().as_ref()]));
        let merge = Sha256::hash(&[merge.encode().as_ref()]);
        Some(Self(Effect { merge, joins: digests, moves }))
    }
}

/// Shows that both committees agreed on a merge, because one of them went on from it.
#[derive(Clone, Debug)]
pub struct Certificate {
    /// A block of either rollup in which this is the last merge, and which has it from the lane. What a rollup
    /// got from the L1 says nothing about the other one, and the L1 may take it back.
    pub header: Header,
    /// The blocks after it, oldest first, up to the certified one.
    pub later: Vec<Header>,
    /// Certificate for the last block.
    pub finalization: Finalization<Scheme, Digest>,
}

impl Certificate {
    /// Whether a quorum signed it.
    fn verify(&self, committees: &[Scheme; 2]) -> bool {
        let chain = self.header.chain;
        let tip = self.later.iter().try_fold(self.header.digest(), |below, header| {
            (header.chain == chain && header.parent == below).then(|| header.digest())
        });
        tip == Some(self.finalization.proposal.payload)
            && self.finalization.verify(&mut rand::rng(), &committees[chain as usize], &Sequential)
    }
}

/// Why the contract does not accept something.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The users of this rollup are leaving it.
    Left,
    /// It does not start where the last one ended.
    Unlinked,
    /// The committee did not sign it, or signed something newer.
    Uncertified,
    /// The rollup did not post the block.
    Unposted,
    /// The rollup applied a merge that is not decided yet.
    Undecided,
    /// The rollup applied something else than what was decided.
    Contradicts,
    /// A join that the merge needs is not proven, or not open.
    NotJoined,
    /// The merge is not well-formed, or the proof is about another one.
    Malformed,
    /// The rollup is not dead.
    Alive,
    /// Nothing is owed.
    Nothing,
}

/// What the contract knows of a rollup.
#[derive(Clone, Debug)]
struct Account {
    /// Commits to all accounts after the last proven block.
    state: Digest,
    /// The last proven block.
    block: Digest,
    merged: u64,
    open: Option<Digest>,
    /// The blocks after that, each with the round of its certificate.
    posted: Vec<(Digest, Round)>,
    /// When something was proven last.
    heard: u64,
    /// What its users can withdraw of each asset.
    bridge: [u64; 2],
    owed: BTreeMap<(Asset, UserId), u64>,
    left: bool,
}

/// The contract on the L1. Anybody can call any method at any time.
#[derive(Clone)]
pub struct Contract {
    committees: [Scheme; 2],
    /// How long after the first proven join a merge can still run, in milliseconds.
    wait: u64,
    /// How long after its last proof a rollup counts as dead, in milliseconds.
    patience: u64,
    time: u64,
    /// What the first merge builds on.
    origin: Digest,
    /// All merges, and the digest of each merged block. A real contract would keep the digests, and the
    /// merges would be in blobs.
    decided: Vec<(Bytes, Digest)>,
    /// When the next merge is skipped, if a rollup proved its join.
    deadline: Option<u64>,
    rollups: [Account; 2],
}

impl Contract {
    /// Starts with two new rollups. `committees` check the certificates of each, and `origin` is what the first merged
    /// block builds on. See [`Self::decision`] for `wait`, and [`Self::leave`] for `patience`, both in
    /// milliseconds.
    ///
    /// # Panics
    ///
    /// If `wait` is zero, or if there is more than `u64::MAX` of an asset.
    pub fn new(
        committees: [Scheme; 2],
        origin: Digest,
        states: &[State; 2],
        wait: u64,
        patience: u64,
    ) -> Self {
        assert!(wait > 0, "nothing could ever run");
        let rollups = [Chain::A, Chain::B].map(|chain| {
            let state = &states[chain.index()];
            let holds = |asset| u64::try_from(state.holdings(chain.into(), asset));
            Account {
                state: sync::commitment(state),
                block: base::genesis(chain),
                merged: 0,
                open: None,
                posted: Vec::new(),
                heard: 0,
                bridge: ASSETS.map(|asset| holds(asset).expect("the supply fits")),
                owed: BTreeMap::new(),
                left: false,
            }
        });
        let (time, decided, deadline) = (0, Vec::new(), None);
        Self { committees, wait, patience, time, origin, decided, deadline, rollups }
    }

    /// The next L1 block begins, at this time in milliseconds since 1970.
    pub fn block(&mut self, time: u64) {
        self.time = self.time.max(time);
        if self.deadline.is_some_and(|deadline| deadline <= self.time) {
            self.decide(&Merge::Skip);
        }
    }

    /// The time of this L1 block.
    pub fn time(&self) -> u64 {
        self.time
    }

    /// Digest of the merge at this place, or what the first one builds on.
    fn tip(&self, height: u64) -> Option<Digest> {
        match height.checked_sub(1) {
            None => Some(self.origin),
            Some(i) => self.decided.get(usize::try_from(i).ok()?).map(|(_, tip)| *tip),
        }
    }

    fn next(&self) -> Key {
        let decided = self.decided();
        Key { height: decided + 1, parent: self.tip(decided).expect("it is decided") }
    }

    fn decide(&mut self, merge: &Merge) {
        let key = self.next();
        let tip = lane_tip(key.height, key.parent, std::slice::from_ref(merge));
        self.decided.push((merge.encode(), tip.expect("above zero")));
        self.deadline = None;
    }

    /// What the first merge builds on.
    pub fn origin(&self) -> Digest {
        self.origin
    }

    /// Number of merges that ran or were skipped.
    pub fn decided(&self) -> u64 {
        self.decided.len() as u64
    }

    /// When the next merge is skipped. Unknown until a rollup has proven its join.
    pub fn deadline(&self) -> Option<u64> {
        self.deadline
    }

    /// What became of the merge at this place, if that is decided. Never changes on the same L1 chain.
    pub fn decision(&self, key: &Key) -> Option<&Bytes> {
        let below = key.height.checked_sub(1)?;
        let (merge, _) = self.decided.get(usize::try_from(below).ok()?)?;
        (self.tip(below) == Some(key.parent)).then_some(merge)
    }

    /// The last proven block of a rollup.
    pub fn proven(&self, chain: Asset) -> Digest {
        self.rollups[chain as usize].block
    }

    /// Whether the rollup posted this block after the last proven one, and did not replace it.
    pub fn posted(&self, chain: Asset, block: &Digest) -> bool {
        self.rollups[chain as usize].posted.iter().any(|(posted, _)| posted == block)
    }

    /// How many blocks the rollup posted after the last proven one.
    #[cfg(test)]
    pub(crate) fn count_posted(&self, chain: Asset) -> usize {
        self.rollups[chain as usize].posted.len()
    }

    /// What the bridge of a rollup has of an asset.
    pub fn bridge(&self, chain: Asset, asset: Asset) -> u64 {
        self.rollups[chain as usize].bridge[asset as usize]
    }

    /// What a rollup's users have withdrawn of an asset, according to proofs, and did not collect yet.
    pub fn owed(&self, chain: Asset, asset: Asset) -> u128 {
        let owed = &self.rollups[chain as usize].owed;
        owed.iter().filter(|((of, _), _)| *of == asset).map(|(_, x)| u128::from(*x)).sum()
    }

    /// A rollup publishes finalized blocks. If they build on an earlier one than the last, they replace all after
    /// that, which must have an older certificate and cannot be proven yet.
    pub fn post(
        &mut self,
        chain: Asset,
        blocks: &[Block],
        finalization: &Finalization<Scheme, Digest>,
    ) -> Result<(), Refusal> {
        let account = &mut self.rollups[chain as usize];
        if account.left {
            return Err(Refusal::Left);
        }
        let first = blocks.first().ok_or(Refusal::Unlinked)?;
        let kept = match account.posted.iter().position(|(digest, _)| *digest == first.parent) {
            Some(i) => i + 1,
            None if first.parent == account.block => 0,
            None => return Err(Refusal::Unlinked),
        };
        let mut tip = first.parent;
        for block in blocks {
            if (block.chain, block.parent) != (chain, tip) {
                return Err(Refusal::Unlinked);
            }
            tip = block.digest();
        }
        let round = finalization.round();
        if finalization.proposal.payload != tip
            || account.posted.last().is_some_and(|(_, last)| *last >= round)
            || !finalization.verify(&mut rand::rng(), &self.committees[chain as usize], &Sequential)
        {
            return Err(Refusal::Uncertified);
        }
        account.posted.truncate(kept);
        account.posted.extend(blocks.iter().map(|block| (block.digest(), round)));
        Ok(())
    }

    /// Whether the rollup went on from the last proven block, and applied what this contract decided.
    fn check(&self, proof: &Transition) -> Result<(), Refusal> {
        let account = &self.rollups[proof.chain as usize];
        if (proof.parent, proof.before) != (account.block, account.state) {
            return Err(Refusal::Unlinked);
        }
        let (merged, tip) = proof.merged;
        // This commits to all earlier merges, too. At the start, it says where the first one belongs.
        match self.tip(merged) {
            None => Err(Refusal::Undecided),
            Some(decided) if decided != tip => Err(Refusal::Contradicts),
            Some(_) => Ok(()),
        }
    }

    fn advance(&mut self, proof: &Transition) {
        let account = &mut self.rollups[proof.chain as usize];
        (account.state, account.block) = (proof.after, proof.last);
        (account.merged, account.open) = (proof.merged.0, proof.open);
        for (key, amount) in &proof.withdrawn {
            // There is not more of any asset.
            *account.owed.entry(*key).or_default() += amount;
        }
        if account.open.is_some() && account.merged == self.decided.len() as u64 {
            self.deadline.get_or_insert(self.time.saturating_add(self.wait));
        }
    }

    /// Accepts a proof of posted blocks, up to any of them. The first proven join starts the clock of its merge.
    pub fn prove(&mut self, proof: &Proof<Transition>) -> Result<(), Refusal> {
        let account = &self.rollups[proof.chain as usize];
        if account.left {
            return Err(Refusal::Left);
        }
        let posted = account.posted.iter().position(|(digest, _)| *digest == proof.last);
        let posted = posted.ok_or(Refusal::Unposted)?;
        self.check(proof)?;
        let account = &mut self.rollups[proof.chain as usize];
        account.posted.drain(..=posted);
        account.heard = self.time;
        self.advance(proof);
        Ok(())
    }

    /// Runs or skips the next merge, as the committees agreed. `effect` is not needed for a skip.
    pub fn settle(
        &mut self,
        merge: &Merge,
        effect: Option<&Proof<Effect>>,
        certificate: &Certificate,
    ) -> Result<(), Refusal> {
        let (key, header) = (self.next(), &certificate.header);
        if header.from_l1
            || header.lane_height != key.height
            || lane_tip(key.height, key.parent, std::slice::from_ref(merge))
                != Some(header.lane_tip)
            || !certificate.verify(&self.committees)
        {
            return Err(Refusal::Uncertified);
        }
        if *merge != Merge::Skip {
            let effect = effect.ok_or(Refusal::Malformed)?;
            if effect.merge != Sha256::hash(&[merge.encode().as_ref()])
                || !numbered(merge, key.height)
            {
                return Err(Refusal::Malformed);
            }
            let open = |(account, join): (&Account, &Digest)| {
                account.merged + 1 == key.height && account.open == Some(*join)
            };
            // Then there is a deadline, and it has not passed.
            if !self.rollups.iter().zip(&effect.joins).all(open) {
                return Err(Refusal::NotJoined);
            }
            let mut bridges = self.rollups.each_ref().map(|account| account.bridge);
            for asset in 0..2 {
                let sum = |pick: fn(&(u64, u64)) -> u64| -> u128 {
                    effect.moves.iter().map(|moves| u128::from(pick(&moves[asset]))).sum()
                };
                if sum(|(old, _)| *old) != sum(|(_, new)| *new) {
                    return Err(Refusal::Malformed);
                }
                for (bridge, moves) in bridges.iter_mut().zip(&effect.moves) {
                    let (old, new) = moves[asset];
                    let left = bridge[asset].checked_sub(old).ok_or(Refusal::Malformed)?;
                    bridge[asset] = left.checked_add(new).ok_or(Refusal::Malformed)?;
                }
            }
            for (account, bridge) in self.rollups.iter_mut().zip(bridges) {
                account.bridge = bridge;
            }
        }
        self.decide(merge);
        Ok(())
    }

    /// Pays a user what they withdrew from a rollup. Returns how much.
    pub fn pay(&mut self, chain: Asset, asset: Asset, user: UserId) -> Result<u64, Refusal> {
        let account = &mut self.rollups[chain as usize];
        let amount = *account.owed.get(&(asset, user)).ok_or(Refusal::Nothing)?;
        let bridge = &mut account.bridge[asset as usize];
        *bridge = bridge.checked_sub(amount).expect("bridges can pay what is proven");
        account.owed.remove(&(asset, user));
        Ok(amount)
    }

    /// Lets users act for a rollup from which no proof came for `patience`. They make blocks themselves, which
    /// nobody has to certify. These settle a merge as this contract decided, and withdraw. They cannot join merges.
    /// The rollup never comes back.
    pub fn leave(&mut self, proof: &Proof<Transition>) -> Result<(), Refusal> {
        let account = &self.rollups[proof.chain as usize];
        // A later block would make what users signed expire.
        if !account.left && self.time.saturating_sub(account.heard) < self.patience
            || proof.time > self.time
        {
            return Err(Refusal::Alive);
        }
        if proof.joins {
            return Err(Refusal::Malformed);
        }
        self.check(proof)?;
        let account = &mut self.rollups[proof.chain as usize];
        account.posted.clear();
        account.left = true;
        self.advance(proof);
        Ok(())
    }
}

/// The contract, as shared by everyone who reads the L1.
#[derive(Clone)]
pub struct L1(Arc<Mutex<Option<Contract>>>);

impl Default for L1 {
    fn default() -> Self {
        Self::new()
    }
}

impl L1 {
    /// An L1 without the contract.
    pub fn new() -> Self {
        Self(Arc::new(Mutex::new(None)))
    }

    /// Puts the contract there.
    pub fn deploy(&self, contract: Contract) {
        *self.0.lock().expect("no panics while held") = Some(contract);
    }

    /// Calls the contract.
    ///
    /// # Panics
    ///
    /// If there is none.
    pub fn call<T>(&self, call: impl FnOnce(&mut Contract) -> T) -> T {
        call(self.0.lock().expect("no panics while held").as_mut().expect("the contract is there"))
    }
}

impl Decisions for L1 {
    fn merge(&self, key: &Key) -> Option<Bytes> {
        let contract = self.0.lock().expect("no panics while held");
        contract.as_ref()?.decision(key).cloned()
    }

    fn tip(&self, height: u64) -> Option<Digest> {
        self.0.lock().expect("no panics while held").as_ref()?.tip(height)
    }
}

/// Finalized blocks of a chain that nobody took yet.
#[derive(Default)]
pub struct Feed {
    /// The blocks, oldest first.
    pub blocks: Vec<Block>,
    /// Proves the last one.
    pub finalization: Option<Finalization<Scheme, Digest>>,
}

/// Posts and proves the blocks of one rollup, and brings merges to the L1. Anybody can be one who has the blocks.
pub struct Operator {
    chain: Asset,
    origin: Digest,
    /// After the last proven block.
    state: State,
    block: Digest,
    /// The blocks after it.
    blocks: VecDeque<Block>,
    /// The newest certificate, and the blocks that are not posted yet.
    newest: Option<Finalization<Scheme, Digest>>,
    unposted: Vec<Block>,
    /// The blocks since the last one that applied a merge which the L1 did not decide.
    headers: Vec<Header>,
    /// Confirmed merges, by height.
    merges: BTreeMap<u64, Merge>,
}

impl Operator {
    /// Starts with a new rollup. See [`Contract::new`] for `origin`.
    pub fn new(chain: Asset, origin: Digest, state: State) -> Self {
        Self {
            chain,
            origin,
            state,
            block: base::genesis(Chain::ALL[chain as usize]),
            blocks: VecDeque::new(),
            newest: None,
            unposted: Vec::new(),
            headers: Vec::new(),
            merges: BTreeMap::new(),
        }
    }

    /// Takes in finalized blocks, and merges that were confirmed, by height. A block that builds on an earlier one
    /// than the last replaces all after that.
    pub fn learn(&mut self, feed: Feed, merges: impl IntoIterator<Item = (u64, Merge)>) {
        for block in feed.blocks {
            let last = self.blocks.back().map_or(self.block, Block::digest);
            if block.parent != last {
                self.undo(block.parent);
            }
            self.headers.push(block.header());
            self.unposted.push(block.clone());
            self.blocks.push_back(block);
        }
        self.newest = feed.finalization.or(self.newest.take());
        self.merges.extend(merges);
    }

    /// Forgets all blocks after this one. The contract drops those that are posted when others replace them.
    fn undo(&mut self, to: Digest) {
        let kept = |found: Option<usize>| found.map_or(0, |i| i + 1);
        self.blocks.truncate(kept(self.blocks.iter().position(|block| block.digest() == to)));
        self.unposted.truncate(kept(self.unposted.iter().position(|block| block.digest() == to)));
        self.headers.truncate(kept(self.headers.iter().position(|header| header.digest() == to)));
        self.merges.clear();
    }

    /// Posts what is new.
    pub fn post(&mut self, contract: &mut Contract) -> Result<(), Refusal> {
        if let Some(finalization) = self.newest.as_ref().filter(|_| !self.unposted.is_empty()) {
            contract.post(self.chain, &self.unposted, finalization)?;
            self.unposted.clear();
        }
        Ok(())
    }

    /// Proves as many posted blocks as the contract accepts now. Returns how many.
    pub fn prove(&mut self, contract: &mut Contract) -> Result<usize, Refusal> {
        // The rollup gives up those that applied something else than what the contract decided.
        let ready = self.blocks.iter().take_while(|block| {
            contract.tip(block.lane_height) == Some(block.lane_tip)
                && contract.posted(self.chain, &block.digest())
        });
        let blocks: Vec<_> = ready.cloned().collect();
        let Some(last) = blocks.last() else { return Ok(0) };
        // Those that blocks settle themselves are not from the lane.
        let mut height = self.state.lane_height;
        let mut merges = Vec::new();
        for block in &blocks {
            for (height, (merge, _)) in (1u64..).zip(&contract.decided).skip(height as usize) {
                if height > block.lane_height {
                    break;
                }
                if block.exit.is_none() {
                    merges.push(Merge::decode(merge.clone()).expect("encoded by the contract"));
                }
            }
            height = block.lane_height;
        }
        let (proof, state) =
            Proof::of_blocks(self.chain, self.origin, self.block, &self.state, &blocks, &merges)
                .ok_or(Refusal::Malformed)?;
        contract.prove(&proof)?;
        (self.state, self.block) = (state, last.digest());
        self.blocks.drain(..blocks.len());
        Ok(blocks.len())
    }

    /// Brings the next merge to the L1, if this rollup has gone on from it. Returns whether that decided it.
    /// If not, both joins may just not be proven yet.
    pub fn settle(&mut self, contract: &mut Contract) -> Result<bool, Refusal> {
        let next = contract.decided() + 1;
        self.merges.retain(|height, _| *height >= next);
        let first = self.headers.iter().position(|header| header.lane_height >= next);
        self.headers.drain(..first.unwrap_or(self.headers.len()));
        let (Some(header), Some(merge)) = (self.headers.first(), self.merges.get(&next)) else {
            return Ok(false);
        };
        let Key { height, parent } = contract.next();
        let builds = lane_tip(height, parent, std::slice::from_ref(merge)) == Some(header.lane_tip);
        // Otherwise the rollup has to give up this block.
        if header.lane_height > next || header.from_l1 || !builds {
            return Ok(false);
        }
        let finalization = self.newest.clone().expect("proves the last block");
        let (header, later) = (header.clone(), self.headers[1..].to_vec());
        let effect = Proof::of_merge(merge);
        let certificate = Certificate { header, later, finalization };
        match contract.settle(merge, effect.as_ref(), &certificate) {
            Ok(()) => Ok(true),
            Err(Refusal::NotJoined) => Ok(false),
            Err(refusal) => Err(refusal),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        merger::tests::{certify_in, schemes},
        tx::{Claim, Exit, MAX_EXPIRY, Op, Request, Transfer, User as _},
    };
    use chimera_lane::keys::PrivateKey;
    use commonware_cryptography::Signer as _;

    fn key(seed: u64) -> PrivateKey {
        PrivateKey::from_seed(seed)
    }

    fn origin() -> Digest {
        Sha256::hash(&[b"origin"])
    }

    /// Alice (1) has 100 A on rollup A.
    fn start() -> (Contract, [State; 2]) {
        let accounts = [[(key(1).id(), 100)].into(), BTreeMap::new()];
        let mut states = crate::market::genesis(&accounts, &Default::default()).unwrap();
        states.iter_mut().for_each(|state| state.rollup = true);
        let committees = ASSETS.map(|chain| schemes(chain).swap_remove(0));
        (Contract::new(committees, origin(), &states, 10, 20), states)
    }

    /// The next block of rollup A, with these payments.
    fn next(state: &State, parent: Digest, transfers: Vec<Transfer>) -> Block {
        Block {
            chain: Asset::A,
            parent,
            height: state.height + 1,
            time: 0,
            lane_height: 0,
            lane_tip: origin(),
            yielded: false,
            from_l1: false,
            transfers,
            calls: vec![],
            ethereum: vec![],
            join: None,
            exit: None,
            state: None,
        }
    }

    fn proof(state: &State, block: &Block) -> Option<(Proof<Transition>, State)> {
        let blocks = std::slice::from_ref(block);
        Proof::of_blocks(Asset::A, origin(), block.parent, state, blocks, &[])
    }

    fn withdraw(amount: u64, nonce: u64) -> Transfer {
        Transfer::sign(&key(1), Asset::A, &WITHDRAWN, amount, nonce)
    }

    #[test]
    fn a_batch_needs_the_newest_certificate_of_its_committee() {
        let (mut contract, [state, _]) = start();
        let genesis = base::genesis(Chain::A);
        let first = next(&state, genesis, vec![]);
        let other = next(&state, genesis, vec![withdraw(1, 0)]);
        let [ours, theirs] = ASSETS.map(schemes);
        let signed = |view, block: &Block| certify_in(view, block.digest(), &ours[..3]);
        let post = |contract: &mut Contract, blocks: &[Block], finalization: &_| {
            contract.post(Asset::A, blocks, finalization)
        };
        let blocks = [first.clone()];
        let foreign = certify_in(5, first.digest(), &theirs[..3]);
        assert_eq!(post(&mut contract, &blocks, &foreign), Err(Refusal::Uncertified));
        // For another block.
        assert_eq!(post(&mut contract, &blocks, &signed(5, &other)), Err(Refusal::Uncertified));
        assert_eq!(post(&mut contract, &[], &signed(5, &first)), Err(Refusal::Unlinked));
        let apart = next(&state, origin(), vec![]);
        let finalization = signed(5, &apart);
        assert_eq!(post(&mut contract, &[apart], &finalization), Err(Refusal::Unlinked));
        assert_eq!(
            contract.post(Asset::B, &blocks, &signed(5, &first)),
            Err(Refusal::Unlinked),
            "of another rollup"
        );

        assert_eq!(post(&mut contract, &blocks, &signed(5, &first)), Ok(()));
        // A block that the committee gave up cannot come back.
        let old = signed(4, &other);
        assert_eq!(
            post(&mut contract, std::slice::from_ref(&other), &old),
            Err(Refusal::Uncertified)
        );
        assert!(contract.posted(Asset::A, &first.digest()));
        assert_eq!(post(&mut contract, std::slice::from_ref(&other), &signed(6, &other)), Ok(()));
        assert!(!contract.posted(Asset::A, &first.digest()));
        // Only what is posted can be proven, and only once.
        let (stale, _) = proof(&state, &first).unwrap();
        assert_eq!(contract.prove(&stale), Err(Refusal::Unposted));
        let (good, _) = proof(&state, &other).unwrap();
        assert_eq!(contract.prove(&good), Ok(()));
        assert_eq!(contract.prove(&good), Err(Refusal::Unposted));
        let user = key(1).id();
        assert_eq!(contract.pay(Asset::A, Asset::A, user), Ok(1));
        assert_eq!(contract.pay(Asset::A, Asset::A, user), Err(Refusal::Nothing));
        assert_eq!(contract.bridge(Asset::A, Asset::A), 99);
    }

    #[test]
    fn users_leave_a_dead_rollup_and_cannot_break_it() {
        let (mut contract, [state, _]) = start();
        let genesis = base::genesis(Chain::A);
        let good = next(&state, genesis, vec![withdraw(40, 0)]);
        let (leave, after) = proof(&state, &good).unwrap();
        contract.block(19);
        assert_eq!(contract.leave(&leave), Err(Refusal::Alive));
        contract.block(20);
        // Merges would never fit to this rollup again.
        let wrong = Sha256::hash(&[b"wrong"]);
        let mut forged = good.clone();
        forged.lane_tip = wrong;
        let blocks = [forged];
        let (bad, _) = Proof::of_blocks(Asset::A, wrong, genesis, &state, &blocks, &[]).unwrap();
        assert_eq!(contract.leave(&bad), Err(Refusal::Contradicts));
        // Nor would anything that users signed until then.
        let mut late = good.clone();
        late.time = 21;
        assert_eq!(contract.leave(&proof(&state, &late).unwrap().0), Err(Refusal::Alive));

        assert_eq!(contract.leave(&leave), Ok(()));
        assert_eq!(contract.leave(&leave), Err(Refusal::Unlinked), "not twice");
        // The next one does not have to wait again. The committee is out.
        let rest = next(&after, good.digest(), vec![withdraw(60, 1)]);
        let finalization = certify_in(9, rest.digest(), &schemes(Asset::A)[..3]);
        let blocks = [rest.clone()];
        assert_eq!(contract.post(Asset::A, &blocks, &finalization), Err(Refusal::Left));
        let (rest, _) = proof(&after, &rest).unwrap();
        assert_eq!(contract.prove(&rest), Err(Refusal::Left));
        assert_eq!(contract.leave(&rest), Ok(()));
        assert_eq!(contract.pay(Asset::A, Asset::A, key(1).id()), Ok(100));
        assert_eq!(contract.bridge(Asset::A, Asset::A), 0);
    }

    #[test]
    fn only_valid_blocks_have_proofs() {
        let (_, [state, _]) = start();
        let genesis = base::genesis(Chain::A);
        assert!(proof(&state, &next(&state, genesis, vec![withdraw(100, 0)])).is_some());
        assert!(proof(&state, &next(&state, genesis, vec![withdraw(101, 0)])).is_none());
        let mut high = next(&state, genesis, vec![]);
        high.height += 1;
        assert!(proof(&state, &high).is_none());
        assert!(Proof::of_blocks(Asset::A, origin(), genesis, &state, &[], &[]).is_none());
        // Other chains have no L1 to withdraw to, or to follow.
        let mut chain = state.clone();
        chain.rollup = false;
        assert!(!chain.transfer(Asset::A, &withdraw(1, 0)));
        assert!(!chain.exit(Asset::A, &Exit::Settled(Box::new(Merge::Skip)), 0));
        assert!(proof(&chain, &next(&chain, genesis, vec![])).is_none());
        let from = key(1).id();
        let op = Op::Move { chain: Asset::A, asset: Asset::A, from, to: WITHDRAWN, amount: 1 };
        let sign = |ops| Request::sign(ops, 0, MAX_EXPIRY, &[&key(1)]);
        let single = sign(vec![op.clone()]);
        assert_eq!(single.withdrawal(), Some((Asset::A, from, 1)));
        assert!(!chain.call(Asset::A, &single));
        assert!(state.clone().call(Asset::A, &single));
        assert!(!state.clone().call(Asset::A, &sign(vec![op.clone(), op.clone()])));
        // Merges cannot, because the L1 would not know whose it is.
        assert!(!single.merges());
    }

    /// The committee of a rollup that follows the L1 did not agree with the other one. After a reorg, the L1 may not have
    /// decided that any more.
    #[test]
    fn what_a_rollup_has_from_the_l1_is_no_certificate() {
        let (mut contract, [state, _]) = start();
        let genesis = base::genesis(Chain::A);
        let signers = schemes(Asset::A);
        let certificate = |from_l1| {
            let lane_tip = lane_tip(1, origin(), &[Merge::Skip]).unwrap();
            let block =
                Block { lane_height: 1, lane_tip, from_l1, ..next(&state, genesis, vec![]) };
            let finalization = certify_in(1, block.digest(), &signers[..3]);
            Certificate { header: block.header(), later: vec![], finalization }
        };
        let settle = |contract: &mut Contract, from_l1| {
            contract.settle(&Merge::Skip, None, &certificate(from_l1))
        };
        assert_eq!(settle(&mut contract, true), Err(Refusal::Uncertified));
        assert_eq!(contract.decided(), 0);
        assert_eq!(settle(&mut contract, false), Ok(()));
        assert_eq!(settle(&mut contract, false), Err(Refusal::Uncertified), "not twice");
        assert_eq!(contract.decided(), 1);
    }

    /// Otherwise, a peer could send one that fills the stack.
    #[test]
    fn exits_are_not_inside_of_others() {
        let (_, [state, _]) = start();
        let mut block = next(&state, origin(), vec![]);
        block.exit = Some(Exit::Settled(Box::new(Merge::Skip)));
        assert_eq!(Block::decode(block.encode()).unwrap(), block);
        let finalization = certify_in(1, block.digest(), &schemes(Asset::A)[..3]);
        let claim = |block: &Block| Claim {
            seq: 1,
            block: block.clone(),
            headers: vec![],
            finalization: finalization.clone(),
        };
        let plain = next(&state, origin(), vec![]);
        for (inner, valid) in [(&plain, true), (&block, false)] {
            let merge = Merge::Execute { a: claim(inner), b: claim(&plain) };
            let outer = Block { exit: Some(Exit::Settled(Box::new(merge))), ..plain.clone() };
            assert_eq!(Block::decode(outer.encode()).is_ok(), valid);
        }
        // That one failed does not matter to the next.
        assert!(Block::decode(block.encode()).is_ok());
    }

    #[test]
    fn there_is_a_block_for_each_merge() {
        let (_, [state, _]) = start();
        let merges = [Merge::Skip, Merge::Skip];
        let history = History::replay(&state, origin(), &merges).unwrap();
        let settle = |mut state: State, to| state.settle(Asset::A, &history, to).then_some(state);
        assert!(settle(state.clone(), 2).is_none());
        let one = settle(state.clone(), 1).unwrap();
        assert!(settle(one, 2).is_some());
        let mut chain = state;
        chain.rollup = false;
        assert!(settle(chain, 2).is_some());
    }
}
