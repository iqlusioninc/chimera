//! Accounts of a base chain and how blocks change them.
use crate::{
    merger::History,
    sync,
    tx::{Asset, Block, Join, Request, Transfer},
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
    /// Balances.
    pub balances: BTreeMap<PublicKey, u64>,
    /// Accounts frozen by a merge, and the request that froze them.
    pub locks: BTreeMap<PublicKey, Digest>,
    /// Merged blocks up to this lane height have been applied.
    pub lane_height: u64,
    /// Number of blocks applied.
    pub height: u64,
    joined: BTreeSet<Digest>,
    nonces: BTreeMap<PublicKey, u64>,
    /// The merged block at `lane_height`.
    pub(crate) lane_tip: Digest,
    /// Requests that those merged blocks settled.
    pub(crate) settled: BTreeSet<Digest>,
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
        })
    }
}

impl State {
    /// Accounts at the start of a chain.
    pub fn new(balances: BTreeMap<PublicKey, u64>) -> Self {
        Self { balances, ..Self::default() }
    }

    /// Balance of `account`.
    pub fn balance(&self, account: &PublicKey) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    /// Nonce of the account's next payment.
    pub fn nonce(&self, account: &PublicKey) -> u64 {
        self.nonces.get(account).copied().unwrap_or(0)
    }

    /// Applies a payment, or changes nothing if it is invalid.
    pub fn transfer(&mut self, asset: Asset, t: &Transfer) -> bool {
        let nonce = self.nonce(&t.from);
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
            locks.retain(|account, request| {
                if *request != resolution.request {
                    return true;
                }
                if let Some(writes) = &resolution.writes {
                    balances.insert(account.clone(), writes[&(asset, account.clone())]);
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
