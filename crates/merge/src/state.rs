//! Accounts of a base chain and how blocks change them.
use crate::{
    market::Slot,
    merger::History,
    sync,
    tx::{Asset, Block, Join, Request, Transfer, View},
};
use bytes::BufMut;
use commonware_codec::{
    Buf, EncodeSize, Error, FixedSize as _, RangeCfg, Read, ReadExt as _, Write,
};
use commonware_cryptography::{ed25519::PublicKey, sha256::Digest};
use std::collections::{BTreeMap, BTreeSet};

/// Accounts after some block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    /// Users' balances and what contracts hold. Zero if missing.
    pub balances: BTreeMap<Slot, u64>,
    /// Slots frozen by a merge, and the request that froze them.
    pub locks: BTreeMap<Slot, Digest>,
    /// Merged blocks up to this lane height have been applied.
    pub lane_height: u64,
    /// Number of blocks applied.
    pub height: u64,
    /// Requests that this chain joined or ran.
    joined: BTreeSet<Digest>,
    nonces: BTreeMap<PublicKey, u64>,
    /// The merged block at `lane_height`.
    pub(crate) lane_tip: Digest,
    /// Requests that those merged blocks settled.
    pub(crate) settled: BTreeSet<Digest>,
    /// Who may set prices. Never changes.
    pub(crate) oracle: Option<PublicKey>,
}

/// Why a program cannot run now.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It ran before.
    Repeated,
    /// A merge has locked something it needs.
    Locked,
    /// A step fails, or it is not for this chain.
    Failed,
}

impl Default for State {
    fn default() -> Self {
        Self {
            balances: BTreeMap::new(),
            locks: BTreeMap::new(),
            lane_height: 0,
            height: 0,
            joined: BTreeSet::new(),
            nonces: BTreeMap::new(),
            lane_tip: Digest::from([0; Digest::SIZE]),
            settled: BTreeSet::new(),
            oracle: None,
        }
    }
}

impl Write for State {
    fn write(&self, buf: &mut impl BufMut) {
        self.balances.write(buf);
        self.locks.write(buf);
        self.lane_height.write(buf);
        self.height.write(buf);
        self.joined.write(buf);
        self.nonces.write(buf);
        self.lane_tip.write(buf);
        self.settled.write(buf);
        self.oracle.write(buf);
    }
}

impl EncodeSize for State {
    fn encode_size(&self) -> usize {
        self.balances.encode_size()
            + self.locks.encode_size()
            + self.lane_height.encode_size()
            + self.height.encode_size()
            + self.joined.encode_size()
            + self.nonces.encode_size()
            + self.lane_tip.encode_size()
            + self.settled.encode_size()
            + self.oracle.encode_size()
    }
}

/// Only for states that a quorum vouched for, so it sets no limits.
impl Read for State {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let any = RangeCfg::from(..);
        Ok(Self {
            balances: BTreeMap::read_cfg(buf, &(any, ((), ())))?,
            locks: BTreeMap::read_cfg(buf, &(any, ((), ())))?,
            lane_height: u64::read(buf)?,
            height: u64::read(buf)?,
            joined: BTreeSet::read_cfg(buf, &(any, ()))?,
            nonces: BTreeMap::read_cfg(buf, &(any, ((), ())))?,
            lane_tip: Digest::read(buf)?,
            settled: BTreeSet::read_cfg(buf, &(any, ()))?,
            oracle: Option::read(buf)?,
        })
    }
}

impl State {
    /// A chain without contracts, before its first block. See also
    /// [`genesis`](crate::market::genesis).
    pub fn new(balances: BTreeMap<PublicKey, u64>) -> Self {
        let balances = balances.into_iter().map(|(user, x)| (Slot::Native(user), x)).collect();
        Self { balances, ..Self::default() }
    }

    /// A user's balance of the chain's own asset.
    pub fn balance(&self, account: &PublicKey) -> u64 {
        self.get(&Slot::Native(account.clone()))
    }

    /// The number in a slot.
    pub fn get(&self, slot: &Slot) -> u64 {
        self.balances.get(slot).copied().unwrap_or(0)
    }

    /// Units of an asset on this chain, wherever they are. For its own asset, this leaves out what
    /// is on the partner chain, see [`Slot::Abroad`].
    pub fn holdings(&self, chain: Asset, asset: Asset) -> u128 {
        let counts = |slot: &Slot| match slot {
            Slot::Native(_) | Slot::Collateral(_) => asset == chain,
            Slot::Bridged(_) | Slot::Cash => asset != chain,
            Slot::Reserve(of) => *of == asset,
            Slot::Debt(_) | Slot::Price | Slot::Abroad => false,
        };
        let held = self.balances.iter().filter(|(slot, _)| counts(slot));
        held.map(|(_, amount)| u128::from(*amount)).sum()
    }

    /// Whether the chain joined or ran this request.
    pub fn done(&self, request: &Digest) -> bool {
        self.joined.contains(request)
    }

    /// Nonce of the account's next payment.
    pub fn nonce(&self, account: &PublicKey) -> u64 {
        self.nonces.get(account).copied().unwrap_or(0)
    }

    /// Applies a payment, or changes nothing if it is invalid.
    pub fn transfer(&mut self, asset: Asset, t: &Transfer) -> bool {
        let nonce = self.nonce(&t.from);
        let (from, to) = (self.balance(&t.from), self.balance(&t.to));
        let [payer, payee] = [&t.from, &t.to].map(|user| Slot::Native(user.clone()));
        let locked = self.locks.contains_key(&payer) || self.locks.contains_key(&payee);
        if t.asset != asset || t.nonce != nonce || locked || from < t.amount || !t.verify() {
            return false;
        }
        let Some(to) = to.checked_add(t.amount) else { return false };
        self.nonces.insert(t.from.clone(), nonce + 1);
        if t.from != t.to {
            self.balances.insert(payer, from - t.amount);
            self.balances.insert(payee, to);
        }
        true
    }

    /// What a program would change if this chain ran it now. Does not check signatures.
    pub fn preview(&self, asset: Asset, request: &Request) -> Result<View, Refusal> {
        let footprint = request.footprint();
        if self.joined.contains(&request.id()) {
            Err(Refusal::Repeated)
        } else if footprint.iter().any(|(chain, _)| *chain != asset)
            || request.oracles().any(|oracle| Some(oracle) != self.oracle.as_ref())
        {
            Err(Refusal::Failed)
        } else if footprint.iter().any(|(_, slot)| self.locks.contains_key(slot)) {
            Err(Refusal::Locked)
        } else {
            let view = footprint.into_iter().map(|key| (key.clone(), self.get(&key.1))).collect();
            request.execute(view).ok_or(Refusal::Failed)
        }
    }

    /// Runs a program that only concerns this chain, or changes nothing if it fails.
    pub fn call(&mut self, asset: Asset, request: &Request) -> bool {
        let Ok(view) = self.preview(asset, request) else { return false };
        if !request.verify_local(asset) {
            return false;
        }
        self.joined.insert(request.id());
        self.balances.extend(view.into_iter().map(|((_, slot), value)| (slot, value)));
        true
    }

    /// Whether the chain has not joined this merge, and nothing it needs here is locked.
    pub fn available(&self, asset: Asset, request: &Request) -> bool {
        let footprint = request.footprint();
        let mut own = footprint.iter().filter(|(chain, _)| *chain == asset);
        !self.joined.contains(&request.id()) && own.all(|(_, slot)| !self.locks.contains_key(slot))
    }

    /// Commits to a merge, locking this chain's side of its footprint.
    pub fn join(&mut self, asset: Asset, request: &Request) -> Option<Join> {
        let id = request.id();
        let own: Vec<Slot> = request
            .footprint()
            .into_iter()
            .filter(|(a, _)| *a == asset)
            .map(|(_, slot)| slot)
            .collect();
        if !self.available(asset, request) || !request.verify() {
            return None;
        }
        self.joined.insert(id);
        self.locks.extend(own.iter().map(|a| (a.clone(), id)));
        let locked = own.into_iter().map(|a| (a.clone(), self.get(&a))).collect();
        Some(Join { request: request.clone(), locked })
    }

    /// Applies this chain's half of the merged blocks up to lane height `to`, and unlocks.
    /// Returns whether the local history reaches that far.
    pub(crate) fn settle(&mut self, asset: Asset, history: &History, to: u64) -> bool {
        if to < self.lane_height || to > history.height {
            return false;
        }
        let Some(tip) = history.tip(to) else { return false };
        self.lane_tip = tip;
        for (_, resolution) in history.resolutions.range(self.lane_height + 1..to + 1) {
            self.settled.insert(resolution.request);
            let Self { balances, locks, .. } = self;
            locks.retain(|slot, request| {
                if *request != resolution.request {
                    return true;
                }
                if let Some(writes) = &resolution.writes {
                    balances.insert(slot.clone(), writes[&(asset, slot.clone())]);
                }
                false
            });
        }
        self.lane_height = to;
        true
    }

    /// Applies a block whose lane height the local history has reached. Returns `None` if the
    /// block is invalid.
    pub(crate) fn execute(
        mut self,
        asset: Asset,
        history: &History,
        block: &Block,
    ) -> Option<Self> {
        if block.chain != asset || !self.settle(asset, history, block.lane_height) {
            return None;
        }
        self.height += 1;
        let valid = block.transfers.iter().all(|t| self.transfer(asset, t))
            && block.calls.iter().all(|call| self.call(asset, call))
            && block.joins.iter().all(|join| {
                // Joining after the merge was settled would lock the accounts forever.
                !history.settled(&join.request.id(), block.lane_height)
                    && self.join(asset, &join.request).as_ref() == Some(join)
            });
        valid.then_some(self)
    }

    /// What the block at this height has to say about the state after it.
    pub(crate) fn commitment(&self, checkpoint: u64) -> Option<Digest> {
        self.height.is_multiple_of(checkpoint).then(|| sync::commitment(self))
    }
}
