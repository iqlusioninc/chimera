//! Accounts of a base chain and how blocks change them.
use crate::{
    calls::{self, Budget, Place},
    demand::Demand,
    eth::Transaction,
    evm::Evm,
    market::Slot,
    merger::{History, Resolution, fits, resolve},
    simulate::{Found, Need},
    sync,
    tx::{
        Asset, Block, Exit, Join, Keys, MAX_TRIES, Program, Request, Role, TRANSIT, Transfer,
        UserId, View, WITHDRAWN, lane_tip,
    },
};
use bytes::BufMut;
use commonware_codec::{
    Buf, Encode as _, EncodeSize, Error, FixedSize as _, RangeCfg, Read, ReadExt as _, Write,
};
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
};

/// How long a chain remembers that a program ran after it expired, in milliseconds. It could forget it at
/// once, but its owner may still want to know.
pub const KEEP_SPENT: u64 = 60_000;

/// Accounts after some block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    /// Users' balances and what contracts hold, unless the chain has an EVM. Zero if missing.
    pub balances: BTreeMap<Slot, u64>,
    /// Where they are otherwise.
    pub evm: Option<Evm>,
    /// What the open join has locked.
    pub locks: BTreeSet<Slot>,
    /// Words of contracts that it has locked.
    pub words: BTreeSet<Place>,
    /// Merged blocks up to this lane height have been applied.
    pub lane_height: u64,
    /// Number of blocks applied.
    pub height: u64,
    /// Time of the last block, in milliseconds since 1970.
    pub time: u64,
    /// Number of joins that this chain made.
    pub(crate) joined: u64,
    /// Number of joins of each chain that those merged blocks closed.
    pub(crate) closed: [u64; 2],
    /// How often this chain joined programs that are not settled yet, and when they expire. They have
    /// paid.
    pub(crate) tries: BTreeMap<Digest, (u8, u64)>,
    /// Requests that ran or failed, and when they expire. Those that expired are forgotten after
    /// [`KEEP_SPENT`].
    pub(crate) spent: BTreeMap<Digest, u64>,
    nonces: BTreeMap<UserId, u64>,
    /// Public keys of everyone who signed something that this chain accepted.
    keys: Keys,
    /// The merged block at `lane_height`.
    pub(crate) lane_tip: Digest,
    /// Who may set prices. Never changes.
    pub(crate) oracle: Option<UserId>,
    /// Who may withdraw fees. Never changes.
    pub(crate) treasurer: Option<UserId>,
    /// Least bid for each slot, whatever the demand. Never changes.
    pub(crate) min_bid: u64,
    /// What joins cost on top of that.
    pub(crate) demand: Demand,
    /// Least fee for a payment. Never changes.
    pub(crate) min_fee: u64,
    /// What it costs to add a user's key to `keys`. Never changes.
    pub(crate) key_fee: u64,
    /// What merges pay both chains for each unit of gas. Never changes.
    pub(crate) merge_gas_price: u64,
    /// When the chain made its last join.
    pub(crate) joined_at: u64,
    /// Whether it has given up its say on the next merged block, see [`Exit`].
    pub(crate) yielded: bool,
    /// How long after a join chain B may do that, in milliseconds. Never changes. 0 if the chains share
    /// enough validators to do without.
    pub(crate) give_up: u64,
    /// Whether the chain is a [rollup](crate::rollup). Never changes.
    pub(crate) rollup: bool,
    /// Whether the last merged block came from the L1 and not from the lane.
    pub(crate) from_l1: bool,
    /// Digest of the open join of a rollup.
    pub(crate) open: Option<Digest>,
}

/// Why a program cannot run now.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It ran before.
    Repeated,
    /// A merge has locked something it needs.
    Locked,
    /// It is too late for it.
    Expired,
    /// It expires more than [`MAX_EXPIRY`](crate::tx::MAX_EXPIRY) after now.
    Early,
    /// The block has no room for the gas that it may need.
    Full,
    /// A step fails, or it is not for this chain.
    Failed,
}

impl Default for State {
    fn default() -> Self {
        Self {
            balances: BTreeMap::new(),
            evm: None,
            locks: BTreeSet::new(),
            words: BTreeSet::new(),
            lane_height: 0,
            height: 0,
            time: 0,
            joined: 0,
            closed: [0; 2],
            tries: BTreeMap::new(),
            spent: BTreeMap::new(),
            nonces: BTreeMap::new(),
            keys: Keys::default(),
            lane_tip: Digest::from([0; Digest::SIZE]),
            oracle: None,
            treasurer: None,
            min_bid: 0,
            demand: Demand::NONE,
            min_fee: 0,
            key_fee: 0,
            merge_gas_price: 0,
            joined_at: 0,
            yielded: false,
            give_up: 0,
            rollup: false,
            from_l1: false,
            open: None,
        }
    }
}

impl Write for State {
    fn write(&self, buf: &mut impl BufMut) {
        self.balances.write(buf);
        self.evm.write(buf);
        self.locks.write(buf);
        self.words.write(buf);
        self.lane_height.write(buf);
        self.height.write(buf);
        self.time.write(buf);
        self.joined.write(buf);
        (self.closed[0], self.closed[1]).write(buf);
        self.tries.write(buf);
        self.spent.write(buf);
        self.nonces.write(buf);
        self.keys.write(buf);
        self.lane_tip.write(buf);
        self.oracle.write(buf);
        self.treasurer.write(buf);
        self.min_bid.write(buf);
        self.demand.write(buf);
        self.min_fee.write(buf);
        self.key_fee.write(buf);
        self.merge_gas_price.write(buf);
        self.joined_at.write(buf);
        self.yielded.write(buf);
        self.give_up.write(buf);
        self.rollup.write(buf);
        self.from_l1.write(buf);
        self.open.write(buf);
    }
}

impl EncodeSize for State {
    fn encode_size(&self) -> usize {
        self.balances.encode_size()
            + self.evm.encode_size()
            + self.locks.encode_size()
            + self.words.encode_size()
            + self.lane_height.encode_size()
            + self.height.encode_size()
            + self.time.encode_size()
            + self.joined.encode_size()
            + (self.closed[0], self.closed[1]).encode_size()
            + self.tries.encode_size()
            + self.spent.encode_size()
            + self.nonces.encode_size()
            + self.keys.encode_size()
            + self.lane_tip.encode_size()
            + self.oracle.encode_size()
            + self.treasurer.encode_size()
            + self.min_bid.encode_size()
            + self.demand.encode_size()
            + self.min_fee.encode_size()
            + self.key_fee.encode_size()
            + self.merge_gas_price.encode_size()
            + self.joined_at.encode_size()
            + self.yielded.encode_size()
            + self.give_up.encode_size()
            + self.rollup.encode_size()
            + self.from_l1.encode_size()
            + self.open.encode_size()
    }
}

impl Read for State {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let any = RangeCfg::from(..);
        Ok(Self {
            balances: BTreeMap::read_cfg(buf, &(any, ((), ())))?,
            evm: Option::read(buf)?,
            locks: BTreeSet::read_cfg(buf, &(any, ()))?,
            words: BTreeSet::read_cfg(buf, &(any, ((), ())))?,
            lane_height: u64::read(buf)?,
            height: u64::read(buf)?,
            time: u64::read(buf)?,
            joined: u64::read(buf)?,
            closed: <(u64, u64)>::read_cfg(buf, &((), ()))?.into(),
            tries: BTreeMap::read_cfg(buf, &(any, ((), ((), ()))))?,
            spent: BTreeMap::read_cfg(buf, &(any, ((), ())))?,
            nonces: BTreeMap::read_cfg(buf, &(any, ((), ())))?,
            keys: Keys::read(buf)?,
            lane_tip: Digest::read(buf)?,
            oracle: Option::read(buf)?,
            treasurer: Option::read(buf)?,
            min_bid: u64::read(buf)?,
            demand: Demand::read_cfg(buf, &())?,
            min_fee: u64::read(buf)?,
            key_fee: u64::read(buf)?,
            merge_gas_price: u64::read(buf)?,
            joined_at: u64::read(buf)?,
            yielded: bool::read(buf)?,
            give_up: u64::read(buf)?,
            rollup: bool::read(buf)?,
            from_l1: bool::read(buf)?,
            open: Option::read(buf)?,
        })
    }
}

impl State {
    /// A chain without contracts, before its first block. See also
    /// [`genesis`](crate::market::genesis).
    pub fn new(balances: BTreeMap<UserId, u64>) -> Self {
        let balances = balances.into_iter().map(|(user, x)| (Slot::Native(user), x)).collect();
        Self { balances, ..Self::default() }
    }

    /// A user's balance of the chain's own asset.
    pub fn balance(&self, account: &UserId) -> u64 {
        self.get(&Slot::Native(*account))
    }

    /// The number in a slot.
    pub fn get(&self, slot: &Slot) -> u64 {
        match &self.evm {
            Some(evm) => evm.get(slot),
            None => self.balances.get(slot).copied().unwrap_or(0),
        }
    }

    /// Changes the numbers in these slots, whose users have to fit.
    pub(crate) fn set(&mut self, slots: impl IntoIterator<Item = (Slot, u64)>) {
        match &mut self.evm {
            Some(evm) => slots.into_iter().for_each(|(slot, number)| evm.set(&slot, number)),
            None => self.balances.extend(slots),
        }
    }

    /// Whether the chain can tell all users of these slots apart, see [`evm`](crate::evm).
    pub(crate) fn fits<'a>(&self, slots: impl Iterator<Item = &'a Slot>) -> bool {
        self.evm.as_ref().is_none_or(|evm| evm.fits(slots.filter_map(Slot::user)))
    }

    /// Keeps these users apart from others from now on, if they fit.
    pub(crate) fn claim(&mut self, users: impl Iterator<Item = UserId>) {
        if let Some(evm) = &mut self.evm {
            evm.claim(users);
        }
    }

    fn claim_all(&mut self, asset: Asset, request: &Request) {
        let users: Vec<_> = request.slots(asset).filter_map(|slot| slot.user().copied()).collect();
        self.claim(request.owners().into_iter().chain(users));
    }

    /// Whether the chain can tell everyone apart whom the program is about.
    fn known_apart(&self, asset: Asset, request: &Request) -> bool {
        let owners: Vec<_> = request.owners().into_iter().map(Slot::Native).collect();
        self.evm.is_none()
            || self.fits(owners.iter().chain(&request.slots(asset).collect::<Vec<_>>()))
    }

    /// Everyone who had something here.
    pub fn users(&self) -> BTreeSet<&UserId> {
        let evm = self.evm.iter().flat_map(Evm::users);
        self.balances.keys().filter_map(Slot::user).chain(evm).collect()
    }

    /// Units of an asset on this chain, wherever they are. For its own asset, this leaves out what
    /// is on the partner chain, see [`Slot::Abroad`].
    pub fn holdings(&self, chain: Asset, asset: Asset) -> u128 {
        if let Some(evm) = &self.evm {
            return evm.holdings(asset);
        }
        let held = self.balances.iter().filter(|(slot, _)| slot.asset(chain) == Some(asset));
        held.map(|(_, amount)| u128::from(*amount)).sum()
    }

    /// Whether this request ran or failed. It then never runs again. Also `false` if it expired more
    /// than [`KEEP_SPENT`] ago.
    pub fn done(&self, request: &Digest) -> bool {
        self.spent.contains_key(request)
    }

    /// The users' keys that this chain has seen.
    pub fn keys(&self) -> &Keys {
        &self.keys
    }

    /// Nonce of the account's next payment.
    pub fn nonce(&self, account: &UserId) -> u64 {
        self.nonces.get(account).copied().unwrap_or(0)
    }

    /// What it costs to remember the keys of these users. Those that are known are free.
    fn key_fees(&self, users: &[UserId]) -> Option<u64> {
        let new = users.iter().filter(|user| !self.keys.contains(user)).count();
        self.key_fee.checked_mul(new as u64)
    }

    /// What the chain gets for a payment, including for a new key.
    fn charge(&self, t: &Transfer) -> Option<u64> {
        t.fee.checked_add(self.key_fees(&[t.from])?)
    }

    /// Whether the payment offers enough, and the payer has enough for it now.
    pub(crate) fn affords(&self, t: &Transfer) -> bool {
        let cost = self.charge(t).and_then(|charge| charge.checked_add(t.amount));
        t.fee >= self.min_fee && cost.is_some_and(|cost| cost <= self.balance(&t.from))
    }

    /// Whether a payment can be next, except for its signature and what the payee has.
    pub(crate) fn expects(&self, asset: Asset, t: &Transfer) -> bool {
        let locked = [&t.from, &t.to].iter().any(|user| self.locks.contains(&Slot::Native(**user)));
        let slots = [t.from, t.to].map(Slot::Native);
        t.asset == asset
            && t.to != TRANSIT
            && (self.rollup || t.to != WITHDRAWN)
            && t.nonce == self.nonce(&t.from)
            && !locked
            && self.affords(t)
            && self.fits(slots.iter())
    }

    /// Applies a payment, or changes nothing if it is invalid.
    pub fn transfer(&mut self, asset: Asset, t: &Transfer) -> bool {
        if !self.expects(asset, t) {
            return false;
        }
        let charge = self.charge(t).expect("affordable");
        let left = self.balance(&t.from) - t.amount - charge;
        let has = if t.from == t.to { left } else { self.balance(&t.to) };
        let fees = self.get(&Slot::Fees).checked_add(charge);
        let (Some(to), Some(fees)) = (has.checked_add(t.amount), fees) else { return false };
        if !t.verify_with(&self.keys) {
            return false;
        }
        self.claim([t.from, t.to].into_iter());
        self.nonces.insert(t.from, t.nonce + 1);
        self.keys.learn_payer(t);
        self.set([(Slot::Native(t.from), left), (Slot::Native(t.to), to)]);
        if charge > 0 {
            self.set([(Slot::Fees, fees)]);
        }
        true
    }

    /// What a program pays the chain: its bid for everything that it uses there, the gas of all its calls, and for
    /// keys that are new. `None` if that is more than any balance.
    pub fn price(&self, asset: Asset, request: &Request) -> Option<u64> {
        let gas = request.gas().checked_mul(self.merge_gas_price)?;
        request.cost(asset)?.checked_add(gas)?.checked_add(self.key_fees(&request.signers())?)
    }

    /// Least bid that a new join should have for each slot. It rises while joins are full, and then falls
    /// again, see [`demand`](crate::demand).
    pub fn current_bid(&self) -> u64 {
        self.demand.bid.max(self.min_bid)
    }

    /// Least bid that a join can have. Also accepts what was enough in the last period, because the
    /// partner may have joined then.
    pub(crate) fn accepted_bid(&self) -> u64 {
        self.current_bid().min(self.demand.before).max(self.min_bid)
    }

    /// Whether a chain that joins first should pick the program, going by its bid. If others agree on chain, but
    /// none of them here, the partner has to go first. Only it knows if they did, and here the program would
    /// pay for nothing.
    pub(crate) fn asks_for(&self, asset: Asset, request: &Request) -> bool {
        let tried = self.tries.contains_key(&request.id());
        let pays = |user: &UserId| {
            request.bid(asset) > 0 && request.fee.as_ref().is_some_and(|fee| fee.payer == *user)
        };
        let owned = request.owned();
        let knows = request.asked.is_empty()
            || request.asked.iter().any(|user| pays(user) || owned.contains(&(asset, *user)));
        tried || knows && request.bid(asset) >= self.current_bid()
    }

    /// Whether everyone who has to agree to a merge did, as far as this chain can tell. It checks all
    /// signatures. Of those who agree on chain, it only knows the ones whose accounts are here, or who pay
    /// here. The partner answers for the others: it can only do that for accounts of its own.
    pub fn accepts(&self, asset: Asset, request: &Request) -> bool {
        let id = request.id();
        let free = self.price(asset, request) == Some(0);
        let pays =
            |user: &UserId| !free && request.fee.as_ref().is_some_and(|fee| fee.payer == *user);
        let owned = request.owned();
        let mut here =
            request.asked.iter().filter(|user| pays(user) || owned.contains(&(asset, **user)));
        request.verify_with(&self.keys)
            && here.all(|user| self.evm.as_ref().is_some_and(|evm| evm.agreed(&id, user)))
    }

    /// What paying for the program would change, or `None` if it bids less than `least` or the payer
    /// does not have enough.
    fn pay(&self, asset: Asset, request: &Request, least: u64) -> Option<Vec<(Slot, u64)>> {
        (request.bid(asset) >= least).then_some(())?;
        let cost = self.price(asset, request)?;
        if cost == 0 {
            return Some(vec![]);
        }
        let payer = Slot::Native(request.fee.as_ref()?.payer);
        let left = self.get(&payer).checked_sub(cost)?;
        Some(vec![(payer, left), (Slot::Fees, self.get(&Slot::Fees).checked_add(cost)?)])
    }

    /// What a program would change if this chain ran it now. Does not check signatures.
    pub fn preview(&self, asset: Asset, request: &Request) -> Result<View, Refusal> {
        let footprint = request.footprint();
        if self.done(&request.id()) {
            return Err(Refusal::Repeated);
        }
        if request.expired(self.time) {
            return Err(Refusal::Expired);
        }
        if request.early(self.time) {
            return Err(Refusal::Early);
        }
        if footprint.iter().any(|(chain, _)| *chain != asset)
            || !self.rollup && request.withdrawal().is_some()
            || request.officials().any(|(role, user)| {
                let holder = match role {
                    Role::Oracle => &self.oracle,
                    Role::Treasurer => &self.treasurer,
                };
                holder.as_ref() != Some(user)
            })
        {
            return Err(Refusal::Failed);
        }
        // It locks nothing, and an oracle has to get through when many wait. So demand does not matter.
        let paid = self.pay(asset, request, self.min_bid).ok_or(Refusal::Failed)?;
        let mut used = footprint.iter().map(|(_, slot)| slot).chain(paid.iter().map(|(s, _)| s));
        if used.any(|slot| self.locks.contains(slot)) {
            return Err(Refusal::Locked);
        }
        if !self.known_apart(asset, request) {
            return Err(Refusal::Failed);
        }
        if let Some(call) = request.evm() {
            // Whether it works, and what it touches, only shows when it runs.
            let evm = self.evm.as_ref().ok_or(Refusal::Failed)?;
            if !evm.affords(&call, evm.rules.gas_price) {
                return Err(Refusal::Failed);
            }
            if !evm.has_room(&call) {
                return Err(Refusal::Full);
            }
            return Ok(paid.into_iter().map(|(slot, value)| ((asset, slot), value)).collect());
        }
        let mut view: View =
            footprint.into_iter().map(|key| (key.clone(), self.get(&key.1))).collect();
        view.extend(paid.into_iter().map(|(slot, value)| ((asset, slot), value)));
        request.execute(view).map_err(|_| Refusal::Failed)
    }

    /// Runs a program that only concerns this chain, or changes nothing if it fails.
    pub fn call(&mut self, asset: Asset, request: &Request) -> bool {
        let Ok(view) = self.preview(asset, request) else { return false };
        if !request.verify_local(asset, &self.keys) {
            return false;
        }
        let before: Vec<_> = view.keys().map(|(_, slot)| (slot.clone(), self.get(slot))).collect();
        self.set(view.into_iter().map(|((_, slot), value)| (slot, value)));
        if let (Some(call), Some(evm)) = (request.evm(), &mut self.evm) {
            let (id, price, when) = (request.id(), evm.rules.gas_price, (self.height, self.time));
            if evm.run(id, &call, price, (&self.locks, &self.words), when).is_err() {
                self.set(before);
                return false;
            }
            evm.keep_receipt();
        }
        self.claim_all(asset, request);
        self.keys.learn_owners(request);
        self.spent.insert(request.id(), request.expires);
        true
    }

    /// Runs a transaction that a wallet signed, or changes nothing if it cannot run now.
    pub fn ethereum(&mut self, tx: &Transaction) -> Result<(), Refusal> {
        let evm = self.evm.as_mut().filter(|evm| evm.rules.wallets).ok_or(Refusal::Failed)?;
        if tx.chain_id != evm.rules.chain_id {
            return Err(Refusal::Failed);
        }
        let price = tx.price(evm.rules.gas_price).ok_or(Refusal::Failed)?;
        let from = tx.sender().ok_or(Refusal::Failed)?;
        match tx.nonce.cmp(&evm.nonce(&from)) {
            Ordering::Less => return Err(Refusal::Repeated),
            Ordering::Greater => return Err(Refusal::Early),
            Ordering::Equal => {}
        }
        let locks = (&self.locks, &self.words);
        evm.run(tx.hash, &tx.call(from), price, locks, (self.height, self.time))?;
        self.claim([UserId::wallet(from)].into_iter());
        Ok(())
    }

    /// Digest of the open join, if this is a rollup that has one.
    pub(crate) fn open_join(&self) -> Option<Digest> {
        self.open
    }

    /// Whether the L1 decided the last merge, and not the lane.
    pub fn from_l1(&self) -> bool {
        self.from_l1
    }

    /// Number of joins of each chain that are closed.
    pub fn closed(&self) -> [u64; 2] {
        self.closed
    }

    /// Whether the chain has given up its say on the next merged block, see [`Exit`].
    pub fn yielded(&self) -> bool {
        self.yielded
    }

    /// Whether no join is open, so that the chain can make the next one.
    pub fn idle(&self, asset: Asset) -> bool {
        self.joined == self.closed[asset as usize]
    }

    /// Whether a block with the time of the last one may run or join the program.
    fn timely(&self, request: &Request) -> bool {
        !request.expired(self.time) && !request.early(self.time)
    }

    /// Whether the next join may contain this program, as far as this chain is concerned.
    pub fn ready(&self, asset: Asset, request: &Request) -> bool {
        self.ready_at(asset, request, self.accepted_bid())
    }

    /// Whether a later join may contain it, once the minimum bid is low enough.
    pub(crate) fn may_wait(&self, asset: Asset, request: &Request) -> bool {
        self.ready_at(asset, request, self.min_bid)
    }

    fn ready_at(&self, asset: Asset, request: &Request, least: u64) -> bool {
        let id = request.id();
        !self.done(&id)
            && self.timely(request)
            && self.lists(asset, request)
            && (self.tries.contains_key(&id)
                || self.known_apart(asset, request) && self.pay(asset, request, least).is_some())
    }

    /// Whether the chain has everything on this chain's part of the program's list, and may lock it.
    fn lists(&self, asset: Asset, request: &Request) -> bool {
        match &self.evm {
            Some(evm) => evm.lists(request),
            None => request.calls().all(|(_, call)| call.chain != asset),
        }
    }

    /// What a program would find here now, see [`crate::simulate`].
    pub fn find(&self, need: &Need) -> Found {
        let evm = self.evm.as_ref();
        let wanted = need.contracts.iter().map(|(a, words)| (*a, words.iter().copied().collect()));
        let wanted: BTreeMap<_, _> = wanted.collect();
        let open = wanted.keys().map(|address| evm.is_some_and(|evm| evm.is_open(address)));
        Found {
            version: calls::VERSION,
            chain_id: evm.map_or(0, |evm| evm.rules.chain_id),
            height: self.height,
            time: self.time,
            numbers: need.slots.iter().map(|slot| self.get(slot)).collect(),
            open: open.collect(),
            contracts: evm.map(|evm| evm.load(wanted)).unwrap_or_default(),
        }
    }

    /// Charges a program for the next join. If the other chain left it out before, it has paid.
    pub(crate) fn admit(&mut self, asset: Asset, request: &Request) -> Option<Program> {
        let id = request.id();
        if self.done(&id)
            || !self.timely(request)
            || !self.known_apart(asset, request)
            || !self.accepts(asset, request)
            || !self.lists(asset, request)
        {
            return None;
        }
        let tries = match self.tries.get(&id) {
            Some((tries, _)) => tries + 1,
            None => {
                let paid = self.pay(asset, request, self.accepted_bid())?;
                self.set(paid);
                self.claim_all(asset, request);
                self.keys.learn_owners(request);
                1
            }
        };
        self.tries.insert(id, (tries, request.expires));
        Some(Program { request: request.clone(), last: tries >= MAX_TRIES })
    }

    /// Locks everything that these programs touch on this chain.
    pub(crate) fn lock(&mut self, asset: Asset, programs: Vec<Program>) -> Join {
        self.joined += 1;
        self.joined_at = self.time;
        self.demand.joined(programs.iter().map(|program| &program.request));
        self.locks = programs.iter().flat_map(|p| p.request.slots(asset)).collect();
        let wanted = calls::wanted(programs.iter().map(|p| &p.request), asset);
        let words =
            wanted.iter().flat_map(|(address, places)| places.iter().map(|p| (*address, *p)));
        self.words = words.collect();
        let (mut contracts, mut chain_id) = (Vec::new(), 0);
        if let Some(evm) = &mut self.evm {
            (contracts, chain_id) = (evm.load(wanted), evm.rules.chain_id);
            evm.show_locks(&self.locks, &self.words, true);
        }
        let version = calls::VERSION;
        let locked = self.locks.iter().map(|slot| (slot.clone(), self.get(slot))).collect();
        let (asks, period) = (self.current_bid(), self.demand.period);
        let seq = self.joined;
        let join = Join { seq, programs, locked, contracts, version, chain_id, asks, period };
        if self.rollup {
            self.open = Some(Sha256::hash(&[join.encode().as_ref()]));
        }
        join
    }

    /// Commits to running these programs in the next merged block, best bid first. If this returns
    /// `None`, the state must not be used any more.
    pub fn join(&mut self, asset: Asset, requests: Vec<Request>) -> Option<Join> {
        if !self.idle(asset)
            || requests.is_empty()
            || !requests.is_sorted_by(|a, b| a.rank() < b.rank())
            || !Budget::all_fit(requests.iter())
        {
            return None;
        }
        let programs = requests.iter().map(|r| self.admit(asset, r)).collect::<Option<_>>()?;
        Some(self.lock(asset, programs))
    }

    /// Applies this chain's half of the merged blocks up to lane height `to`, and unlocks.
    /// Returns whether the local history reaches that far.
    pub(crate) fn settle(&mut self, asset: Asset, history: &History, to: u64) -> bool {
        if self.lane_height == 0 {
            self.lane_tip = history.origin();
        }
        if let Some(evm) = &mut self.evm {
            evm.clear();
        }
        if to == self.lane_height {
            return true;
        }
        if to < self.lane_height || to > history.height || self.yielded || !history.follows(self) {
            return false;
        }
        // So that there is a block for each merge that shows that the lane decided it.
        if self.rollup && to > self.lane_height + 1 {
            return false;
        }
        let Some(tip) = history.tip(to) else { return false };
        self.lane_tip = tip;
        for (_, resolution) in history.resolutions.range(self.lane_height + 1..to + 1) {
            self.apply(asset, resolution);
        }
        self.lane_height = to;
        self.from_l1 = false;
        true
    }

    /// Applies this chain's half of the next merged block.
    fn apply(&mut self, asset: Asset, resolution: &Resolution) {
        for (id, outcome) in &resolution.outcomes {
            self.tries.remove(id);
            self.spent.insert(*id, outcome.expires);
            if let Some(evm) = &mut self.evm {
                evm.settled(id, outcome.ran);
            }
        }
        if resolution.skips {
            self.skip(asset);
        }
        for (closed, closes) in self.closed.iter_mut().zip(resolution.closes) {
            *closed += u64::from(closes);
        }
        if resolution.closes[asset as usize] {
            self.open = None;
            let locks = std::mem::take(&mut self.locks);
            let words = std::mem::take(&mut self.words);
            if let Some(evm) = &mut self.evm {
                evm.show_locks(&locks, &words, false);
                for (address, place) in words {
                    if let Some(word) = resolution.words.get(&(asset, address, place)) {
                        evm.set_word((address, place), *word);
                    }
                }
                let calls = resolution.calls.iter().filter(|called| called.chain == asset);
                calls.for_each(|called| evm.note_call(called));
            }
            let locks = locks.into_iter();
            let value = |slot: &Slot| resolution.writes.get(&(asset, slot.clone())).copied();
            self.set(locks.filter_map(|slot| value(&slot).map(|value| (slot, value))));
        }
    }

    /// Whether this chain may give up its say in a block with this time. If both chains could, both might
    /// wait for each other.
    pub(crate) fn may_yield(&self, asset: Asset, time: u64) -> bool {
        asset == Asset::B
            && self.give_up > 0
            && !self.yielded
            && !self.idle(asset)
            && time >= self.joined_at.saturating_add(self.give_up)
    }

    /// Settles merges as a block with this time says, after [`Self::settle`] and before [`Self::begin`].
    /// Returns whether it may. Does not check signatures.
    pub(crate) fn exit(&mut self, asset: Asset, exit: &Exit, time: u64) -> bool {
        match exit {
            Exit::Yield => {
                let may = self.may_yield(asset, time);
                self.yielded |= may;
                return may;
            }
            // From now on, the partner only does what this chain finalizes.
            Exit::Abort(mark) => {
                let header = &mark.header;
                if self.give_up == 0
                    || asset != Asset::A
                    || !header.yielded
                    || (header.lane_height, header.lane_tip) != (self.lane_height, self.lane_tip)
                {
                    return false;
                }
            }
            Exit::Follow { mark, merges } => {
                let height = self.lane_height + merges.len() as u64;
                if self.give_up == 0
                    || merges.is_empty()
                    || mark.header.lane_height != height
                    || lane_tip(height, self.lane_tip, merges) != Some(mark.header.lane_tip)
                {
                    return false;
                }
            }
            Exit::Settled(_) => {
                if !self.rollup {
                    return false;
                }
            }
        }
        for merge in exit.merges() {
            let height = self.lane_height + 1;
            let tip = lane_tip(height, self.lane_tip, std::slice::from_ref(merge));
            if fits(merge, &self.closed) {
                self.apply(asset, &resolve(merge));
            }
            (self.lane_height, self.lane_tip) = (height, tip.expect("above zero"));
        }
        self.yielded = false;
        self.from_l1 = matches!(exit, Exit::Settled(_));
        true
    }

    /// Whether the lane has told this validator enough to execute a block on top of this state.
    pub(crate) fn has_lane(&self, history: &History, block: &Block) -> bool {
        let same = block.lane_height <= self.lane_height;
        let known = || history.tip(block.lane_height) == Some(block.lane_tip);
        // At the start, the chain has not noted what the lane builds on.
        let follows = || self.height == 0 || history.follows(self);
        block.exit.is_some()
            || self.yielded
            || same
            || block.lane_height <= history.height && known() && follows()
    }

    /// Prepares for a merged block that closes this chain's next join without knowing it.
    fn skip(&mut self, asset: Asset) {
        if self.idle(asset) {
            self.joined += 1; // Nobody can use this number any more.
            return;
        }
        // Only the open join can contain a program on its last try.
        let last = |_: &Digest, (tries, _): &mut (u8, u64)| *tries >= MAX_TRIES;
        for (id, (_, expires)) in self.tries.extract_if(.., last) {
            self.spent.insert(id, expires);
            if let Some(evm) = &mut self.evm {
                evm.settled(&id, false);
            }
        }
    }

    /// Starts the next block, after [`Self::settle`]. Returns whether its time is possible.
    pub(crate) fn begin(&mut self, asset: Asset, time: u64) -> bool {
        if time < self.time {
            return false;
        }
        self.time = time;
        self.height += 1;
        self.demand.advance(self.min_bid, time);
        // This chain never runs or joins expired programs again. An open join may still settle its own.
        let idle = self.idle(asset);
        if idle {
            self.tries.retain(|_, (_, expires)| *expires >= time);
        }
        self.spent.retain(|_, expires| *expires >= time.saturating_sub(KEEP_SPENT));
        if let Some(evm) = &mut self.evm {
            evm.begin(|program| self.spent.contains_key(program));
            // Nothing is locked then, so none of these has to wait.
            if idle {
                evm.tell((self.height, time));
            }
        }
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
        let to = if block.exit.is_some() { self.lane_height } else { block.lane_height };
        if block.chain != asset || !self.settle(asset, history, to) {
            return None;
        }
        // An exit and a join can both be large, and the partner has to be able to read the join.
        if let Some(exit) = &block.exit
            && (block.join.is_some() || !self.exit(asset, exit, block.time))
        {
            return None;
        }
        if !self.begin(asset, block.time) {
            return None;
        }
        let lane = (block.lane_height, block.lane_tip, block.yielded, block.from_l1);
        if lane != (self.lane_height, self.lane_tip, self.yielded, self.from_l1) {
            return None;
        }
        let valid = block.transfers.iter().all(|t| self.transfer(asset, t))
            && block.calls.iter().all(|call| self.call(asset, call))
            && block.ethereum.iter().all(|tx| self.ethereum(tx).is_ok())
            && block.join.as_ref().is_none_or(|join| {
                let requests = join.programs.iter().map(|p| p.request.clone()).collect();
                self.join(asset, requests).as_ref() == Some(join)
            });
        valid.then_some(self)
    }

    /// What the block at this height has to say about the state after it.
    pub(crate) fn commitment(&self, checkpoint: u64) -> Option<Digest> {
        self.height.is_multiple_of(checkpoint).then(|| sync::commitment(self))
    }
}
