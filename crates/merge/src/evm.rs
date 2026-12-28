//! Lets a chain that runs an EVM take part in merged blocks.
//!
//! The partner knows nothing about this. It only sees [`Slot`]s with numbers in them, and both chains run
//! a merged program over those by the same rules. This module says where each slot is in the EVM:
//!
//! - [`Slot::Native`] is the ether of the user's account, and [`Slot::Fees`] that of [`FEES`].
//! - All others are numbers in the storage of one contract, [`MARKET`] (`contracts/Market.sol`), which
//!   also keeps the ether that they stand for.
//!
//! Slots are read and written directly, not by calling the contract, because the result of a merge has to
//! be applied whatever happens. In between, users send ordinary transactions to any contract. A
//! transaction that would change a locked slot does not get into a block, whichever contract does it.
use crate::{
    calls::{Called, Loaded, Place},
    market::Slot,
    tx::{Asset, Op, Request, UserId, record},
};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, RangeCfg, Read, Write};
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
use revm::{
    Context, Database, ExecuteEvm as _, MainBuilder as _, MainContext as _,
    bytecode::Bytecode,
    context::{
        BlockEnv, TxEnv,
        result::ExecutionResult,
        transaction::{AccessList as RevmAccessList, AccessListItem},
    },
    primitives::{Address as RevmAddress, B256, TxKind, U256, hardfork::SpecId, keccak256},
    state::{AccountInfo, EvmState},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    convert::Infallible,
};

/// Names an account of the EVM.
pub type Address = [u8; 20];
/// Addresses and storage that a transaction announces, see EIP-2930.
pub type AccessList = Vec<(Address, Vec<[u8; 32]>)>;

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

/// The contract that holds everything besides users' own ether.
pub const MARKET: Address = *b"chimera-merge-market";
/// The contract by which others agree to merges, `contracts/System.sol`.
pub const SYSTEM: Address = *b"chimera-merge-system";
/// The account from which the chain tells that contract how merges ended.
pub const RELAY: Address = *b"chimera-merge-relay-";
/// The account that collects fees.
pub const FEES: Address = *b"chimera-merge-fees--";
/// Most gas that the transactions of a block can ask for.
pub const BLOCK_GAS: u64 = 10_000_000;
/// Most bytes that a transaction can carry. Enough to create the largest contracts.
pub(crate) const MAX_DATA: usize = 64 * 1024;
/// The rules never change, or validators would disagree about old blocks.
pub(crate) const RULES: SpecId = SpecId::PRAGUE;

/// Runtime code of `contracts/Market.sol`, from `contracts/build.sh`.
const CODE: &str = include_str!("../contracts/Market.hex");
/// The same for `contracts/System.sol`.
const SYSTEM_CODE: &str = include_str!("../contracts/System.hex");
/// Gas for `settle` in that contract, besides what the caller of `request` gets.
const SETTLE_GAS: u64 = 60_000;

/// Input of a transaction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Data(pub Bytes);

impl Write for Data {
    fn write(&self, buf: &mut impl BufMut) {
        self.0.write(buf);
    }
}

impl EncodeSize for Data {
    fn encode_size(&self) -> usize {
        self.0.encode_size()
    }
}

impl Read for Data {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Self(Bytes::read_cfg(buf, &RangeCfg::from(..=MAX_DATA))?))
    }
}

/// A transaction for the EVM. Whoever sends it pays for its gas with their ether.
#[derive(Clone, Debug)]
pub struct Call {
    /// Who sends it.
    pub from: UserId,
    /// The account to call, or `None` to create a contract.
    pub to: Option<Address>,
    /// Ether to send along.
    pub value: u64,
    /// Most gas that it can use.
    pub gas: u64,
    /// Input, or the code that creates the contract.
    pub data: Bytes,
    /// What it announces to use.
    pub access: AccessList,
}

record!(
    /// How a chain runs its EVM. Never changes.
    #[derive(Copy)]
    Rules {
        /// What a unit of gas costs, in the chain's own asset.
        gas_price: u64 = (),
        /// Tells the chain from all others, so that nobody can repeat a wallet's transactions elsewhere.
        chain_id: u64 = (),
        /// Whether the chain takes transactions from Ethereum wallets, see [`eth`](crate::eth). Their
        /// signatures are not safe from quantum computers.
        wallets: bool = (),
    }
);

record!(
    /// What a transaction did.
    Receipt {
        /// Whether it succeeded. Otherwise it only paid for its gas.
        ran: bool = (),
        /// Gas that it used.
        gas: u64 = (),
        /// The contract that it created.
        created: Option<Address> = (),
    }
);

record!(
    /// An event that a contract reported.
    Log {
        /// The contract.
        address: Address = (),
        /// What to find it by.
        topics: Vec<[u8; 32]> = (RangeCfg::from(..=4), ()),
        /// The rest.
        data: Bytes = RangeCfg::from(..),
    }
);

record!(
    /// A transaction in the last block.
    Done {
        /// Id of the program, or hash of the wallet's transaction.
        id: Digest = (),
        /// Who sent it.
        from: Address = (),
        /// How many the sender's account had sent before.
        nonce: u64 = (),
        /// What it paid for a unit of gas.
        price: u64 = (),
        /// What it did.
        receipt: Receipt = (),
        /// What contracts reported.
        logs: Vec<Log> = (RangeCfg::from(..), ()),
    }
);

record!(
    /// An account of the EVM. Users' accounts have no code.
    Account {
        /// Its ether.
        balance: u64 = (),
        /// How many transactions it sent, or contracts it created.
        nonce: u64 = (),
        /// Its runtime code.
        code: Bytes = RangeCfg::from(..),
        /// Never contains zeros, because the EVM cannot tell them from missing ones.
        storage: BTreeMap<[u8; 32], [u8; 32]> = (RangeCfg::from(..), ((), ())),
    }
);

impl From<&revm::primitives::Log> for Log {
    fn from(log: &revm::primitives::Log) -> Self {
        Self {
            address: log.address.into_array(),
            topics: log.topics().iter().map(|topic| topic.0).collect(),
            data: log.data.data.0.clone(),
        }
    }
}

impl Account {
    const EMPTY: Self = Self { balance: 0, nonce: 0, code: Bytes::new(), storage: BTreeMap::new() };
}

record!(
    /// An account that agreed to a program, by the system contract.
    Asked {
        /// Gas that it wants for hearing of the result.
        gas: u64 = (),
        /// When the program expires, or 0 if the chain refused it.
        expires: u64 = (),
        /// The result, if the program is settled.
        ran: Option<bool> = (),
    }
);

record!(
    /// The accounts of a chain with an EVM.
    Evm {
        /// The chain. Its own asset is the ether.
        home: Asset = (),
        /// How it runs.
        rules: Rules = (),
        /// Gas that the transactions of this block asked for.
        gas: u64 = (),
        /// Without empty ones.
        accounts: BTreeMap<Address, Account> = (RangeCfg::from(..), ((), ())),
        /// The user of each address. Addresses are shorter than ids, so two users could have the same one.
        /// Then only the first who signs something or gets paid by name can use it.
        users: BTreeMap<Address, UserId> = (RangeCfg::from(..), ((), ())),
        /// What the transactions of recent programs did, by the program's id.
        receipts: BTreeMap<Digest, Receipt> = (RangeCfg::from(..), ((), ())),
        /// Who agreed to which programs, until they hear of the result.
        asked: BTreeMap<(Digest, Address), Asked> = (RangeCfg::from(..), (((), ()), ())),
        /// The transactions of this block. The calls of merges come first.
        results: Vec<Done> = (RangeCfg::from(..), ()),
        /// The calls of merges that this block applies.
        merged: Vec<Op> = (RangeCfg::from(..), ()),
    }
);

/// The user's account.
pub fn address(user: &UserId) -> Address {
    user.as_ref()[12..].try_into().expect("20 bytes")
}

/// The numbers of the contract that are only there to agree with others.
const SUPPLY: u8 = 9;

fn word(bytes: &[u8]) -> [u8; 32] {
    U256::from_be_slice(bytes).to_be_bytes()
}

/// Where Solidity has `map[key]`, if `map` is there.
fn entry(map: [u8; 32], key: &[u8]) -> [u8; 32] {
    keccak256([word(key), map].concat()).0
}

/// Where the contract has `held[kind][user]`.
fn place(kind: u8, user: Address) -> [u8; 32] {
    entry(entry(word(&[0]), &[kind]), &user)
}

/// Where [`MARKET`] has the allowance of this spender.
pub(crate) fn allowance(owner: Address, spender: Address) -> [u8; 32] {
    entry(entry(word(&[1]), &owner), &spender)
}

/// The numbers by which contracts know a slot of this chain, or `None` for the fees, which merges never lock.
fn kind(home: Asset, slot: &Slot) -> Option<(u8, Address)> {
    Some(match slot {
        Slot::Fees => return None,
        Slot::Native(user) => (0, address(user)),
        Slot::Bridged(user) => (1, address(user)),
        Slot::Reserve(asset) => (if *asset == home { 2 } else { 3 }, [0; 20]),
        Slot::Cash => (4, [0; 20]),
        Slot::Collateral(user) => (5, address(user)),
        Slot::Debt(user) => (6, address(user)),
        Slot::Price => (7, [0; 20]),
        Slot::Abroad => (8, [0; 20]),
    })
}

/// Where [`MARKET`] has the slot on this chain, or `None` for ether of an account.
pub(crate) fn stored(home: Asset, slot: &Slot) -> Option<[u8; 32]> {
    let (kind, user) = kind(home, slot)?;
    (kind > 0).then(|| place(kind, user))
}

/// What contracts see of every block, besides its height and time.
pub(crate) fn block() -> BlockEnv {
    BlockEnv { gas_limit: BLOCK_GAS, basefee: 0, ..BlockEnv::default() }
}

fn whole(number: U256) -> u64 {
    number.try_into().expect("there are at most u64::MAX units of each asset")
}

impl Evm {
    /// A chain where nobody has anything.
    pub(crate) fn new(home: Asset, rules: Rules) -> Self {
        let contract = |code: &str| {
            let code = commonware_formatting::from_hex(code.trim()).expect("built from a contract");
            Account { nonce: 1, code: code.into(), ..Account::EMPTY }
        };
        let mut system = contract(SYSTEM_CODE);
        if rules.gas_price > 0 {
            // The second variable.
            let place = U256::from(1).to_be_bytes();
            system.storage.insert(place, U256::from(rules.gas_price).to_be_bytes());
        }
        let accounts = BTreeMap::from([(MARKET, contract(CODE)), (SYSTEM, system)]);
        Self {
            home,
            rules,
            gas: 0,
            accounts,
            users: BTreeMap::new(),
            receipts: BTreeMap::new(),
            asked: BTreeMap::new(),
            results: Vec::new(),
            merged: Vec::new(),
        }
    }

    /// Where the contract has the slot, or `None` for ether of an account.
    fn stored(&self, slot: &Slot) -> Option<[u8; 32]> {
        stored(self.home, slot)
    }

    /// Lets contracts see that these slots and words are locked, or not any more.
    pub(crate) fn show_locks(
        &mut self,
        locks: &BTreeSet<Slot>,
        words: &BTreeSet<Place>,
        locked: bool,
    ) {
        let slots = locks.iter().filter_map(|slot| kind(self.home, slot));
        let slots = slots.map(|(kind, user)| place(kind, user));
        let words = words.iter().map(|(contract, w)| entry(entry(word(&[4]), contract), w));
        let storage = &mut self.accounts.get_mut(&SYSTEM).expect("never removed").storage;
        for place in slots.chain(words) {
            if locked {
                storage.insert(place, word(&[1]));
            } else {
                storage.remove(&place);
            }
        }
    }

    /// Whether the contract lets merges lock its storage and ether, by `open` of the system contract.
    pub fn is_open(&self, contract: &Address) -> bool {
        *contract == MARKET || self.storage(&SYSTEM, &entry(word(&[3]), contract)) != [0; 32]
    }

    /// Whether everything on the program's list is here as it says, and may be locked.
    pub(crate) fn lists(&self, request: &Request) -> bool {
        let called = request.calls().any(|(_, call)| call.chain == self.home);
        let listed: BTreeSet<_> = request.list.on(self.home).map(|c| c.address).collect();
        // The partner would take a contract for a user, whom calls can pay without running any code.
        let hidden = |slot: &Slot| match slot {
            Slot::Native(user) => {
                let address = address(user);
                self.code(&address).is_some() && !listed.contains(&address)
            }
            _ => false,
        };
        request.list.on(self.home).all(|contract| {
            self.code(&contract.address).is_some_and(|code| contract.matches(code))
                && (!contract.locks() || self.is_open(&contract.address))
        }) && !(called && request.slots(self.home).any(|slot| hidden(&slot)))
    }

    /// The contracts with these words, for a join.
    pub(crate) fn load(&self, wanted: BTreeMap<Address, BTreeSet<[u8; 32]>>) -> Vec<Loaded> {
        let load = |(address, places): (Address, BTreeSet<[u8; 32]>)| Loaded {
            address,
            code: self.code(&address).cloned().unwrap_or_default(),
            words: places.into_iter().map(|p| (p, self.storage(&address, &p))).collect(),
        };
        wanted.into_iter().map(load).collect()
    }

    /// Writes a word that a merge had locked.
    pub(crate) fn set_word(&mut self, (address, place): Place, word: [u8; 32]) {
        let Some(account) = self.accounts.get_mut(&address) else { return };
        if word == [0; 32] {
            account.storage.remove(&place);
        } else {
            account.storage.insert(place, word);
        }
    }

    /// Notes a call of a merge, for the block that applies it.
    pub(crate) fn note_call(&mut self, called: &Called) {
        let nonce = self.nonce(&called.done.from);
        self.merged.push(called.op.clone());
        self.results.push(Done { nonce, ..called.done.clone() });
    }

    /// Whether the user agreed to this program by the system contract.
    pub(crate) fn agreed(&self, program: &Digest, user: &UserId) -> bool {
        let asked = self.asked.get(&(*program, address(user)));
        self.fits([user].into_iter()) && asked.is_some_and(|asked| asked.expires > 0)
    }

    /// Writes what `request` of the system contract would.
    #[cfg(test)]
    pub(crate) fn pretend_asked(&mut self, program: &Digest, user: Address, gas: u64) {
        let word = |bytes: &[u8]| U256::from_be_slice(bytes).to_be_bytes::<32>();
        let outer = keccak256([word(program), word(&[2])].concat());
        let place = keccak256([word(&user), outer.0].concat()).0;
        let storage = &mut self.accounts.get_mut(&SYSTEM).unwrap().storage;
        storage.insert(place, U256::from(gas + 1).to_be_bytes());
    }

    /// As if this user had agreed to the program.
    #[cfg(test)]
    pub(crate) fn pretend_agreed(&mut self, program: &Request, user: Address) {
        self.pretend_asked(&program.id(), user, 0);
        let asked = Asked { gas: 0, expires: program.expires, ran: None };
        self.asked.insert((program.id(), user), asked);
    }

    /// As if someone had created this contract, which is open, with this much ether.
    #[cfg(test)]
    pub(crate) fn pretend_contract(&mut self, address: Address, code: Bytes, balance: u64) {
        let account = Account { balance, nonce: 1, code, storage: BTreeMap::new() };
        self.accounts.insert(address, account);
        self.set_word((SYSTEM, entry(word(&[3]), &address)), word(&[1]));
    }

    /// Notes how a program ended.
    pub(crate) fn settled(&mut self, program: &Digest, ran: bool) {
        let users = (*program, [0; 20])..=(*program, [u8::MAX; 20]);
        self.asked.range_mut(users).for_each(|(_, asked)| asked.ran = Some(ran));
    }

    /// The programs that the transactions of this block asked for.
    pub(crate) fn requests(&self) -> impl Iterator<Item = Request> {
        let logs = self.results.iter().flat_map(|done| &done.logs);
        logs.filter_map(asks).filter_map(|(.., program)| Request::parse_program(&program))
    }

    /// Notes who agreed to what in a transaction.
    fn note(&mut self, logs: &[Log], time: u64) {
        for (id, user, gas, program) in logs.iter().filter_map(asks) {
            let request = Request::parse_program(&program).filter(|request| {
                let mut asked = request.asked.iter().filter(|asked| address(asked) == user);
                let pays =
                    |user: &UserId| request.fee.as_ref().is_some_and(|fee| fee.payer == *user);
                request.merges() && !request.early(time) && {
                    let owned = request.owned();
                    asked.any(|user| pays(user) || owned.contains(&(self.home, *user)))
                }
            });
            // Hears that it did not run if the chain cannot do anything with it, or if it is too late already.
            let expires = request.map_or(0, |request| request.expires);
            self.asked.insert((id, user), Asked { gas, expires, ran: None });
        }
    }

    /// Tells those who agreed to programs how they ended, as far as the block has room. They paid for that
    /// when they asked. No join can be open, or a program that expired could still run.
    pub(crate) fn tell(&mut self, when: (u64, u64)) {
        let over = |((id, user), asked): (&(Digest, Address), &Asked)| {
            let expired = asked.expires < when.1;
            Some((*id, *user, asked.gas, asked.ran.or(expired.then_some(false))?))
        };
        let over: Vec<_> = self.asked.iter().filter_map(over).collect();
        for (program, user, gas, ran) in over {
            let call = settle(&program, user, gas, ran);
            if self.gas + call.gas > BLOCK_GAS / 2 {
                break;
            }
            self.asked.remove(&(program, user));
            let id = Sha256::hash(&[b"chimera-settled", program.as_ref(), &user]);
            let ran = self.simulate(&call, when.0, when.1, 0).expect("a valid transaction");
            self.apply(id, &call, 0, ran, when.1);
        }
    }

    /// An account's ether.
    pub fn balance(&self, address: &Address) -> u64 {
        self.accounts.get(address).map_or(0, |account| account.balance)
    }

    /// How many transactions an account sent, or contracts it created.
    pub fn nonce(&self, address: &Address) -> u64 {
        self.accounts.get(address).map_or(0, |account| account.nonce)
    }

    /// A word of a contract's storage.
    pub fn storage(&self, address: &Address, place: &[u8; 32]) -> [u8; 32] {
        let word = self.accounts.get(address).and_then(|account| account.storage.get(place));
        word.copied().unwrap_or_default()
    }

    fn word(&self, place: &[u8; 32]) -> u64 {
        let word = self.accounts.get(&MARKET).and_then(|market| market.storage.get(place));
        word.map_or(0, |word| whole(U256::from_be_bytes(*word)))
    }

    fn put(&mut self, place: [u8; 32], number: u64) {
        let storage = &mut self.accounts.get_mut(&MARKET).expect("never removed").storage;
        if number == 0 {
            storage.remove(&place);
        } else {
            storage.insert(place, U256::from(number).to_be_bytes());
        }
    }

    /// The number in a slot.
    pub(crate) fn get(&self, slot: &Slot) -> u64 {
        let taken = |user: &UserId| self.users.get(&address(user)).is_some_and(|u| u != user);
        if slot.user().is_some_and(taken) {
            return 0;
        }
        match (self.stored(slot), slot) {
            (Some(place), _) => self.word(&place),
            (None, Slot::Native(user)) => self.balance(&address(user)),
            (None, _) => self.balance(&FEES),
        }
    }

    /// Whether these users have addresses of their own. Those of the market and the fees are not theirs.
    pub(crate) fn fits<'a>(&self, users: impl Iterator<Item = &'a UserId>) -> bool {
        let mut new = BTreeMap::new();
        users.into_iter().all(|user| {
            let address = address(user);
            ![MARKET, SYSTEM, RELAY, FEES].contains(&address)
                && *self.users.get(&address).unwrap_or_else(|| new.entry(address).or_insert(user))
                    == *user
        })
    }

    /// Keeps their addresses for these users, who fit.
    pub(crate) fn claim(&mut self, users: impl Iterator<Item = UserId>) {
        for user in users {
            self.users.entry(address(&user)).or_insert(user);
        }
    }

    /// Writes a slot of a user that fits. The contract gets or gives up the ether behind them.
    pub(crate) fn set(&mut self, slot: &Slot, number: u64) {
        let old = self.get(slot);
        match self.stored(slot) {
            None => {
                let account = if let Slot::Native(user) = slot { address(user) } else { FEES };
                self.accounts.entry(account).or_insert(Account::EMPTY).balance = number;
                self.drop_empty(&account);
            }
            Some(place) => {
                self.put(place, number);
                match slot {
                    Slot::Collateral(_) | Slot::Abroad => self.back(old, number),
                    Slot::Reserve(asset) if *asset == self.home => self.back(old, number),
                    Slot::Bridged(_) | Slot::Cash | Slot::Reserve(_) => {
                        let supply = place_of_supply();
                        self.put(supply, swing(self.word(&supply), old, number));
                    }
                    _ => {}
                }
            }
        }
    }

    /// Changes the contract's ether along with a number that stands for some of it.
    fn back(&mut self, old: u64, new: u64) {
        let market = self.accounts.get_mut(&MARKET).expect("never removed");
        market.balance = swing(market.balance, old, new);
    }

    fn drop_empty(&mut self, address: &Address) {
        if self.accounts.get(address) == Some(&Account::EMPTY) {
            self.accounts.remove(address);
        }
    }

    /// Everyone who has an address.
    pub(crate) fn users(&self) -> impl Iterator<Item = &UserId> {
        self.users.values()
    }

    /// Units of an asset on this chain, except for its own asset on the partner chain.
    pub(crate) fn holdings(&self, asset: Asset) -> u128 {
        if asset != self.home {
            return self.word(&place_of_supply()).into();
        }
        let ether = self.accounts.values().map(|account| u128::from(account.balance)).sum::<u128>();
        ether - u128::from(self.get(&Slot::Abroad))
    }

    /// An account's code, or `None` if it has none.
    pub fn code(&self, address: &Address) -> Option<&Bytes> {
        self.accounts.get(address).map(|account| &account.code).filter(|code| !code.is_empty())
    }

    /// Forgets what the last block did.
    pub(crate) fn clear(&mut self) {
        self.results.clear();
        self.merged.clear();
    }

    /// Starts the next block. Forgets receipts of programs that are not `recent`.
    pub(crate) fn begin(&mut self, recent: impl Fn(&Digest) -> bool) {
        self.gas = 0;
        self.results.truncate(self.merged.len());
        self.receipts.retain(|id, _| recent(id));
    }

    /// What the transaction of a program did, unless that was long ago.
    pub fn receipt(&self, program: &Digest) -> Option<&Receipt> {
        self.receipts.get(program)
    }

    /// Keeps the receipt of the last transaction for the program that asked for it.
    pub(crate) fn keep_receipt(&mut self) {
        if let Some(done) = self.results.last() {
            self.receipts.insert(done.id, done.receipt.clone());
        }
    }

    /// Whether this block has room for the transaction.
    pub(crate) fn has_room(&self, call: &Call) -> bool {
        self.gas.checked_add(call.gas).is_some_and(|gas| gas <= BLOCK_GAS)
    }

    /// Whether the sender can pay this price for the transaction's gas, and some block has room for it.
    pub(crate) fn affords(&self, call: &Call, price: u64) -> bool {
        let cost = call.gas.checked_mul(price).and_then(|c| c.checked_add(call.value));
        call.gas <= BLOCK_GAS && cost.is_some_and(|cost| cost <= self.get(&Slot::Native(call.from)))
    }

    /// Runs a transaction in a block with this height and time in milliseconds, or changes nothing. That is
    /// if the sender cannot pay, the block is full, or it would change a slot that is locked.
    pub(crate) fn run(
        &mut self,
        id: Digest,
        call: &Call,
        price: u64,
        (locks, words): (&BTreeSet<Slot>, &BTreeSet<Place>),
        (height, time): (u64, u64),
    ) -> Result<(), Refusal> {
        if !self.fits([call.from].iter()) || !self.affords(call, price) {
            return Err(Refusal::Failed);
        }
        if !self.has_room(call) {
            return Err(Refusal::Full);
        }
        let ran = self.simulate(call, height, time, price).ok_or(Refusal::Failed)?;
        if self.breaks(&ran.changes, locks) || breaks_word(&ran.changes, words) {
            return Err(Refusal::Locked);
        }
        self.apply(id, call, price, ran, time);
        Ok(())
    }

    fn apply(&mut self, id: Digest, call: &Call, price: u64, ran: Ran, time: u64) {
        let Ran { receipt, logs, changes, .. } = ran;
        self.note(&logs, time);
        let from = address(&call.from);
        self.results.push(Done { id, from, nonce: self.nonce(&from), price, receipt, logs });
        self.gas += call.gas;
        for (address, account) in changes {
            let address = address.into_array();
            if !account.is_touched() {
                continue;
            }
            if account.is_selfdestructed() {
                self.accounts.remove(&address);
                continue;
            }
            let ours = self.accounts.entry(address).or_insert(Account::EMPTY);
            ours.balance = whole(account.info.balance);
            ours.nonce = account.info.nonce;
            if let Some(code) = &account.info.code
                && ours.code.is_empty()
            {
                ours.code = code.original_bytes().0;
            }
            for (place, word) in &account.storage {
                let (place, word) = (place.to_be_bytes(), word.present_value);
                if word.is_zero() {
                    ours.storage.remove(&place);
                } else {
                    ours.storage.insert(place, word.to_be_bytes());
                }
            }
            self.drop_empty(&address);
        }
    }

    /// Whether some block could run the transaction, if its sender can pay for it, whatever comes of it.
    /// Otherwise it has too little gas for its input, for example.
    pub(crate) fn can_run(&self, call: &Call, height: u64, time: u64) -> bool {
        call.gas <= BLOCK_GAS && self.simulate(call, height, time, 0).is_some()
    }

    /// What a call would return after the last block. Costs nothing and changes nothing.
    pub fn view(&self, call: &Call, height: u64, time: u64) -> Option<(Receipt, Bytes)> {
        (call.gas <= BLOCK_GAS).then_some(())?;
        self.simulate(call, height, time, 0).map(|ran| (ran.receipt, ran.output))
    }

    fn simulate(&self, call: &Call, height: u64, time: u64, gas_price: u64) -> Option<Ran> {
        let caller = address(&call.from);
        let block = BlockEnv {
            number: U256::from(height),
            timestamp: U256::from(time / 1000),
            beneficiary: FEES.into(),
            ..block()
        };
        let access = call.access.iter().map(|(address, places)| AccessListItem {
            address: (*address).into(),
            storage_keys: places.iter().map(|place| B256::from(*place)).collect(),
        });
        let tx = TxEnv {
            // Only those that announce something differ, by what their gas costs.
            tx_type: u8::from(!call.access.is_empty()),
            access_list: RevmAccessList(access.collect()),
            caller: caller.into(),
            gas_limit: call.gas,
            gas_price: gas_price.into(),
            kind: call.to.map_or(TxKind::Create, |to| TxKind::Call(to.into())),
            value: U256::from(call.value),
            data: call.data.clone().into(),
            // Programs have ids instead, which run only once. For wallets, the caller checks it.
            nonce: self.nonce(&caller),
            chain_id: Some(self.rules.chain_id),
            ..TxEnv::default()
        };
        let context = Context::mainnet().with_db(Reader(self)).with_block(block);
        let context = context.modify_cfg_chained(|cfg| {
            cfg.set_spec_and_mainnet_gas_params(RULES);
            cfg.chain_id = self.rules.chain_id;
        });
        let done = context.build_mainnet().transact(tx).ok()?;
        let gas = done.result.tx_gas_used();
        let logs = done.result.logs().iter().map(Log::from).collect(); // None if it failed.
        let (ran, output, created) = match done.result {
            ExecutionResult::Success { output, .. } => {
                (true, output.data().0.clone(), output.address().map(|a| a.into_array()))
            }
            ExecutionResult::Revert { output, .. } => (false, output.0, None),
            ExecutionResult::Halt { .. } => (false, Bytes::new(), None),
        };
        let receipt = Receipt { ran, gas, created };
        Some(Ran { receipt, output, logs, changes: done.state })
    }

    /// Whether the changes affect a locked slot.
    fn breaks(&self, changes: &EvmState, locks: &BTreeSet<Slot>) -> bool {
        let ether = |address: Address| {
            let after = changes.get(&RevmAddress::from(address));
            after.is_some_and(|after| after.info.balance != U256::from(self.balance(&address)))
        };
        let market = changes.get(&RevmAddress::from(MARKET));
        locks.iter().any(|slot| match (self.stored(slot), slot) {
            (Some(place), _) => market.is_some_and(|market| {
                let word = market.storage.get(&U256::from_be_bytes(place));
                word.is_some_and(|word| word.is_changed())
            }),
            (None, Slot::Native(user)) => ether(address(user)),
            (None, _) => ether(FEES),
        })
    }
}

/// Whether the changes affect a word that is locked.
fn breaks_word(changes: &EvmState, words: &BTreeSet<Place>) -> bool {
    words.iter().any(|(contract, place)| {
        let contract = changes.get(&RevmAddress::from(*contract));
        let word = contract.and_then(|c| c.storage.get(&U256::from_be_bytes(*place)));
        word.is_some_and(|word| word.is_changed())
    })
}

/// Reads the system contract's event for a new request: the program's id, who agreed, how much gas they want
/// for hearing of the result, and the program.
fn asks(log: &Log) -> Option<(Digest, Address, u64, Bytes)> {
    let [kind, id, user] = log.topics.as_slice() else { return None };
    let event = keccak256(b"Requested(bytes32,address,uint256,bytes)");
    (log.address == SYSTEM && *kind == event.0).then_some(())?;
    // The gas, where the program starts, how long it is, and the program.
    let word = |i: usize| U256::from_be_slice(&log.data[32 * i..32 * (i + 1)]).to::<usize>();
    let program = log.data.slice(96..96 + word(2));
    Some((Digest::from(*id), user[12..].try_into().ok()?, word(0) as u64, program))
}

/// How the chain tells the system contract that a program ended.
fn settle(program: &Digest, user: Address, gas: u64, ran: bool) -> Call {
    let mut data = keccak256(b"settle(bytes32,address,bool)")[..4].to_vec();
    data.extend_from_slice(program);
    data.extend([0; 12]);
    data.extend(user);
    data.extend(U256::from(ran).to_be_bytes::<32>());
    Call {
        from: UserId::wallet(RELAY),
        to: Some(SYSTEM),
        value: 0,
        gas: SETTLE_GAS + gas + gas / 16,
        data: data.into(),
        access: AccessList::new(),
    }
}

/// The transaction by which the chain told someone about a program, from what it did.
pub(crate) fn told(done: &Done) -> Option<Call> {
    let log = done.logs.last().filter(|log| done.from == RELAY && log.address == SYSTEM)?;
    let [_, program, user] = log.topics.as_slice() else { return None };
    let ran = *log.data.get(31)? == 1;
    Some(settle(&Digest::from(*program), user[12..].try_into().ok()?, 0, ran))
}

/// A total after one part of it changed. It only fits again once all parts have.
fn swing(total: u64, old: u64, new: u64) -> u64 {
    total.wrapping_sub(old).wrapping_add(new)
}

fn place_of_supply() -> [u8; 32] {
    place(SUPPLY, [0; 20])
}

/// The effect of a transaction that is not applied yet.
struct Ran {
    receipt: Receipt,
    output: Bytes,
    logs: Vec<Log>,
    changes: EvmState,
}

struct Reader<'a>(&'a Evm);

impl Reader<'_> {
    fn account(&self, address: RevmAddress) -> Option<&Account> {
        self.0.accounts.get(&address.into_array())
    }
}

impl Database for Reader<'_> {
    type Error = Infallible;

    fn basic(&mut self, address: RevmAddress) -> Result<Option<AccountInfo>, Infallible> {
        Ok(self.account(address).map(|account| {
            let code = Bytecode::new_raw(account.code.clone().into());
            let info = AccountInfo::from_bytecode(code);
            info.with_balance(U256::from(account.balance)).with_nonce(account.nonce)
        }))
    }

    fn code_by_hash(&mut self, _: B256) -> Result<Bytecode, Infallible> {
        unreachable!("accounts come with their code")
    }

    fn storage(&mut self, address: RevmAddress, place: U256) -> Result<U256, Infallible> {
        let word = self.account(address).and_then(|a| a.storage.get(&place.to_be_bytes::<32>()));
        Ok(word.map_or(U256::ZERO, |word| U256::from_be_bytes(*word)))
    }

    /// Contracts cannot see old blocks.
    fn block_hash(&mut self, _: u64) -> Result<B256, Infallible> {
        Ok(B256::ZERO)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        market::{Contracts, genesis},
        state::{Refusal, State},
        tx::{Fee, MAX_EXPIRY, Op, Request, Transfer, User as _},
    };
    use chimera_lane::keys::PrivateKey;
    use commonware_codec::{Decode as _, DecodeExt as _, Encode as _};
    use commonware_cryptography::Signer as _;
    use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};

    const GAS: u64 = 200_000;

    fn key(seed: u64) -> PrivateKey {
        PrivateKey::from_seed(seed)
    }

    fn user(seed: u64) -> UserId {
        key(seed).id()
    }

    /// Chain B, where users 1 to 3 have 100,000 of each asset. User 9 is the oracle.
    fn chain(evm: Option<u64>) -> State {
        let evm = evm.map(|gas_price| Rules { gas_price, chain_id: 1, wallets: false });
        let purse = || (1..4).map(|seed| (user(seed), 100_000)).collect::<BTreeMap<_, _>>();
        let contracts = Contracts {
            bridged: purse(),
            reserves: [1_000_000, 844_000],
            cash: 50_000,
            price: 1_100_000,
            oracle: Some(user(9)),
            evm,
            ..Contracts::default()
        };
        let [_, b] = genesis(&[purse(), purse()], &[Contracts::default(), contracts]).unwrap();
        b
    }

    fn evm(state: &State) -> &Evm {
        state.evm.as_ref().unwrap()
    }

    fn input(function: &str, words: &[U256]) -> Bytes {
        let selector = &keccak256(function.as_bytes())[..4];
        let words = words.iter().flat_map(|word| word.to_be_bytes::<32>());
        selector.iter().copied().chain(words).collect::<Vec<_>>().into()
    }

    fn number(x: u64) -> U256 {
        U256::from(x)
    }

    fn account(user: &UserId) -> U256 {
        U256::from_be_slice(&address(user))
    }

    fn view(state: &State, function: &str, words: &[U256]) -> Vec<u64> {
        let data = input(function, words);
        let call =
            Call { from: user(1), to: Some(MARKET), value: 0, gas: GAS, data, access: vec![] };
        let (receipt, output) = evm(state).view(&call, 1, 0).unwrap();
        assert!(receipt.ran, "{function}");
        output.chunks(32).map(|word| whole(U256::from_be_slice(word))).collect()
    }

    /// A program that sends one transaction.
    fn send(from: u64, nonce: u64, to: Option<Address>, value: u64, data: Bytes) -> Request {
        let op =
            Op::Evm { chain: Asset::B, from: user(from), to, value, gas: GAS, data: Data(data) };
        Request::sign(vec![op], nonce, MAX_EXPIRY, &[&key(from)])
    }

    fn ran(state: &State, request: &Request) -> bool {
        evm(state).receipt(&request.id()).unwrap().ran
    }

    fn all_slots() -> Vec<Slot> {
        let users = (1..6).map(user).flat_map(|user| {
            [Slot::Native(user), Slot::Bridged(user), Slot::Collateral(user), Slot::Debt(user)]
        });
        let shared = [Slot::Reserve(Asset::A), Slot::Reserve(Asset::B)];
        users.chain(shared).chain([Slot::Cash, Slot::Price, Slot::Abroad, Slot::Fees]).collect()
    }

    fn consistent(state: &State) {
        let evm = evm(state);
        let parts =
            |slots: &mut dyn Iterator<Item = Slot>| slots.map(|s| state.get(&s)).sum::<u64>();
        let users = || (1..6).map(user);
        let ether = [Slot::Reserve(Asset::B), Slot::Abroad].into_iter();
        let pledged = users().map(Slot::Collateral);
        assert_eq!(evm.balance(&MARKET), parts(&mut ether.chain(pledged)));
        let tokens = [Slot::Reserve(Asset::A), Slot::Cash];
        // Contracts can have some, too.
        let accounts = evm.accounts.keys().copied().chain(users().map(|user| address(&user)));
        let holders: BTreeSet<Address> = accounts.collect();
        let held = holders.into_iter().map(|holder| evm.word(&place(1, holder))).sum::<u64>();
        assert_eq!(view(state, "totalSupply()", &[]), [parts(&mut tokens.into_iter()) + held]);
        assert_eq!(State::decode_cfg(state.encode(), &()).unwrap(), *state);
    }

    #[test]
    fn the_contract_has_the_slots_where_we_look() {
        let mut state = chain(Some(0));
        for (number, slot) in (1000..).zip(all_slots()) {
            state.set([(slot.clone(), number)]);
            assert_eq!(state.get(&slot), number, "{slot:?}");
        }
        consistent(&state);
        for user in (1..6).map(user) {
            let (get, who) = (|slot| state.get(&slot), account(&user));
            assert_eq!(evm(&state).balance(&address(&user)), get(Slot::Native(user)));
            assert_eq!(view(&state, "balanceOf(address)", &[who]), [get(Slot::Bridged(user))]);
            let loan = [Slot::Collateral(user), Slot::Debt(user)].map(get);
            assert_eq!(view(&state, "loan(address)", &[who]), loan);
        }
        let get = |slot| state.get(&slot);
        let reserves = [Asset::B, Asset::A].map(|asset| get(Slot::Reserve(asset)));
        assert_eq!(view(&state, "reserves()", &[]), reserves);
        assert_eq!(view(&state, "price()", &[]), [get(Slot::Price)]);
        assert_eq!(view(&state, "abroad()", &[]), [get(Slot::Abroad)]);
        let contract = U256::from_be_slice(&MARKET);
        let held = get(Slot::Cash) + get(Slot::Reserve(Asset::A));
        assert_eq!(view(&state, "balanceOf(address)", &[contract]), [held]);
        assert_eq!(evm(&state).balance(&FEES), get(Slot::Fees));
        // Zeros leave nothing behind.
        for slot in all_slots() {
            state.set([(slot, 0)]);
        }
        let left = &evm(&state).accounts;
        assert!(left.keys().eq([&MARKET, &SYSTEM]));
        assert!(left.values().all(|account| account.storage.is_empty()));
    }

    /// The partner cannot tell the difference, so there must not be one.
    #[test]
    fn programs_do_the_same_with_and_without_an_evm() {
        let mut r = StdRng::seed_from_u64(1);
        let (mut plain, mut evm) = (chain(None), chain(Some(0)));
        let (mut ran, mut settled) = ([0; 2], 0);
        for nonce in 0..1500 {
            let chain = Asset::B;
            let [account, other] = [(); 2].map(|()| user(r.random_range(1..5)));
            let mut amount = || r.random_range(0..3000);
            let [amount, second, price] = [amount(), amount(), amount() * 1000];
            let asset = [Asset::A, Asset::B][r.random_range(0..2)];
            let op = match r.random_range(0..8) {
                0 => Op::Move { chain, asset, from: account, to: other, amount },
                1 => Op::Require { chain, asset, account, at_least: amount },
                2 => Op::Swap { chain, account, pays: asset, amount, at_least: second / 4 },
                3 => Op::Borrow { chain, account, amount, collateral: second },
                4 => Op::Repay { chain, account, amount, collateral: second },
                5 => {
                    Op::Liquidate { chain, borrower: other, account, repay: amount, seize: second }
                }
                6 => Op::SetPrice { chain, oracle: user(9), price },
                _ => Op::Flash { chain, account, amount },
            };
            let keys: Vec<_> = (1..10).map(key).collect();
            let request =
                Request::sign(vec![op], nonce, MAX_EXPIRY, &keys.iter().collect::<Vec<_>>());
            // As if a merged block had done it, or by itself.
            if r.random_ratio(1, 2)
                && let Ok(view) = plain.preview(chain, &request)
            {
                assert_eq!(evm.preview(chain, &request).as_ref(), Ok(&view));
                let writes: Vec<_> = view.into_iter().map(|((_, slot), x)| (slot, x)).collect();
                plain.set(writes.clone());
                evm.set(writes);
                settled += 1;
            } else {
                let did = plain.call(chain, &request);
                assert_eq!(evm.call(chain, &request), did);
                ran[usize::from(did)] += 1;
            }
            for slot in all_slots() {
                assert_eq!(plain.get(&slot), evm.get(&slot), "{slot:?} after {:?}", request.ops);
            }
            for asset in [Asset::A, Asset::B] {
                assert_eq!(plain.holdings(chain, asset), evm.holdings(chain, asset));
            }
            if nonce % 50 == 0 {
                consistent(&evm);
            }
        }
        assert!(ran.iter().all(|n| *n > 100) && settled > 100, "{ran:?} {settled}");
    }

    #[test]
    fn the_contract_swaps_at_the_same_price() {
        let mut state = chain(Some(0));
        let mut same = state.clone();
        for (nonce, amount) in [1, 7, 1000, 33_333].into_iter().enumerate() {
            let nonce = nonce as u64;
            for pays in [Asset::B, Asset::A] {
                let account = user(1);
                let op = Op::Swap { chain: Asset::B, account, pays, amount, at_least: 0 };
                let nonce = 2 * nonce + pays as u64;
                assert!(
                    same.call(Asset::B, &Request::sign(vec![op], nonce, MAX_EXPIRY, &[&key(1)]))
                );
                let (value, data) = match pays {
                    Asset::B => (amount, input("sellEther(uint256)", &[number(0)])),
                    Asset::A => {
                        (0, input("sellToken(uint256,uint256)", &[number(amount), number(0)]))
                    }
                };
                let request = send(1, nonce, Some(MARKET), value, data);
                assert!(state.call(Asset::B, &request) && ran(&state, &request));
                for slot in all_slots() {
                    assert_eq!(state.get(&slot), same.get(&slot), "{slot:?}");
                }
                consistent(&state);
            }
        }
        // It keeps to the limit, and cannot sell what the user does not have.
        let greedy = input("sellEther(uint256)", &[number(2000)]);
        let missing = input("sellToken(uint256,uint256)", &[number(500_000), number(0)]);
        for (nonce, value, data) in [(100, 1000, greedy), (101, 0, missing)] {
            let request = send(1, nonce, Some(MARKET), value, data);
            assert!(state.call(Asset::B, &request) && !ran(&state, &request));
        }
        for slot in all_slots() {
            assert_eq!(state.get(&slot), same.get(&slot), "a failure changes nothing");
        }
    }

    #[test]
    fn nothing_changes_what_a_merge_has_locked() {
        let state = chain(Some(0));
        let transfer = |to: u64, amount| {
            input("transfer(address,uint256)", &[account(&user(to)), number(amount)])
        };
        let sell = || input("sellEther(uint256)", &[number(0)]);
        // Forwards its input and ether to the market. So the sender is not who changes the slot.
        let mut code = vec![0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x34, 0x73];
        code.extend(MARKET);
        code.extend([0x5a, 0xf1, 0x00]);
        let mut create = vec![0x60, code.len() as u8, 0x80, 0x60, 0x09, 0x5f, 0x39, 0x5f, 0xf3];
        create.extend(code);
        let mut state = state;
        let request = send(3, 0, None, 0, create.into());
        assert!(state.call(Asset::B, &request) && ran(&state, &request));
        let forwarder = evm(&state).receipt(&request.id()).unwrap().created.unwrap();
        assert!(evm(&state).code(&forwarder).is_some());

        let pool = || Slot::Reserve(Asset::B);
        let cases = [
            (pool(), send(1, 1, Some(MARKET), 100, sell()), true),
            (pool(), send(1, 2, Some(forwarder), 100, sell()), true),
            (pool(), send(1, 3, Some(MARKET), 0, transfer(2, 5)), false),
            (Slot::Bridged(user(2)), send(1, 4, Some(MARKET), 0, transfer(2, 5)), true),
            (Slot::Bridged(user(3)), send(1, 5, Some(MARKET), 0, transfer(2, 5)), false),
            (Slot::Native(user(2)), send(1, 6, Some(address(&user(2))), 5, Bytes::new()), true),
            (Slot::Native(user(1)), send(1, 7, Some(address(&user(2))), 5, Bytes::new()), true),
            (Slot::Native(user(3)), send(1, 8, Some(address(&user(2))), 5, Bytes::new()), false),
            // It moves nothing in the end.
            (Slot::Bridged(user(2)), send(1, 9, Some(MARKET), 0, transfer(2, 0)), false),
        ];
        for (i, (slot, request, waits)) in cases.into_iter().enumerate() {
            let mut locked = state.clone();
            locked.locks.insert(slot);
            let before = locked.clone();
            assert_eq!(locked.call(Asset::B, &request), !waits, "case {i}");
            if waits {
                assert_eq!(locked, before, "case {i}");
                locked.locks.clear();
                assert!(locked.call(Asset::B, &request), "case {i} can run later");
            }
            assert!(ran(&locked, &request), "case {i}");
            consistent(&locked);
        }
    }

    #[test]
    fn gas_costs_ether_even_if_it_was_for_nothing() {
        let mut state = chain(Some(0));
        state.evm.as_mut().unwrap().rules.gas_price = 1;
        state.set([(Slot::Native(user(1)), GAS + 5)]);
        let total = state.holdings(Asset::B, Asset::B);
        let bad = send(1, 1, Some(MARKET), 0, Bytes::from_static(&[1, 2, 3, 4]));
        assert!(state.call(Asset::B, &bad) && !ran(&state, &bad));
        let gas = evm(&state).receipt(&bad.id()).unwrap().gas;
        assert!(gas > 21_000 && gas < GAS);
        assert_eq!(state.get(&Slot::Native(user(1))), GAS + 5 - gas);
        assert_eq!(state.get(&Slot::Fees), gas);
        assert_eq!(state.holdings(Asset::B, Asset::B), total);
        assert_eq!(state.preview(Asset::B, &bad), Err(Refusal::Repeated));
        let again = send(1, 2, Some(MARKET), 0, Bytes::new());
        assert_eq!(state.preview(Asset::B, &again), Err(Refusal::Failed), "cannot pay");
        assert!(!state.call(Asset::B, &again));
        // The receipt goes when the program is forgotten.
        assert!(state.begin(Asset::B, MAX_EXPIRY + crate::state::KEEP_SPENT));
        assert!(evm(&state).receipt(&bad.id()).is_some());
        assert!(state.begin(Asset::B, MAX_EXPIRY + crate::state::KEEP_SPENT + 1));
        assert!(evm(&state).receipt(&bad.id()).is_none());
    }

    #[test]
    fn a_transaction_that_has_to_wait_pays_nothing() {
        let mut state = chain(Some(0));
        let fee = Some(Fee { payer: user(1), bid_a: 0, bid_b: 2 });
        let ops = send(1, 1, Some(address(&user(2))), 1, Bytes::new()).ops;
        let request = Request::sign_paid(ops, 1, fee, MAX_EXPIRY, &[&key(1)]);
        state.locks.insert(Slot::Native(user(2)));
        let before = state.clone();
        assert!(state.preview(Asset::B, &request).is_ok(), "only shows when it runs");
        assert!(!state.call(Asset::B, &request));
        assert_eq!(state, before);
        state.locks.clear();
        assert!(state.call(Asset::B, &request) && ran(&state, &request));
        assert!(state.get(&Slot::Fees) > before.get(&Slot::Fees));
    }

    #[test]
    fn what_a_transaction_clears_leaves_nothing_behind() {
        let mut state = chain(Some(0));
        let before = evm(&state).accounts[&MARKET].storage.clone();
        for (nonce, amount) in [(1, 5), (2, 0)] {
            let data = input("approve(address,uint256)", &[account(&user(2)), number(amount)]);
            let approve = send(1, nonce, Some(MARKET), 0, data);
            assert!(state.call(Asset::B, &approve) && ran(&state, &approve));
            assert_eq!(evm(&state).accounts[&MARKET].storage == before, amount == 0);
        }
    }

    #[test]
    fn blocks_have_room_for_so_much_gas() {
        let mut state = chain(Some(0));
        let fit = BLOCK_GAS / GAS;
        let request = |nonce| send(1, nonce, Some(address(&user(2))), 1, Bytes::new());
        for nonce in 0..fit {
            assert!(state.call(Asset::B, &request(nonce)));
        }
        assert_eq!(state.preview(Asset::B, &request(fit)), Err(Refusal::Full));
        assert!(!state.call(Asset::B, &request(fit)));
        assert!(state.begin(Asset::B, 1));
        assert!(state.call(Asset::B, &request(fit)));
        assert_eq!(state.get(&Slot::Native(user(2))), 100_000 + fit + 1);
    }

    #[test]
    fn transactions_only_run_alone_and_where_there_is_an_evm() {
        let call = |nonce| send(1, nonce, Some(address(&user(2))), 1, Bytes::new());
        assert_eq!(chain(None).preview(Asset::B, &call(0)), Err(Refusal::Failed));
        assert!(!chain(None).call(Asset::B, &call(0)));
        let one = call(0).ops.remove(0);
        let twice = Request::sign(vec![one.clone(); 2], 0, MAX_EXPIRY, &[&key(1)]);
        assert_eq!(chain(Some(0)).preview(Asset::B, &twice), Err(Refusal::Failed));
        let on_a =
            Op::Move { chain: Asset::A, asset: Asset::A, from: user(1), to: user(2), amount: 1 };
        let both = Request::sign(vec![one, on_a], 0, MAX_EXPIRY, &[&key(1), &key(2)]);
        assert!(!both.merges() && !both.verify());
        assert!(chain(Some(0)).join(Asset::B, vec![both]).is_none());
        // Someone else's transaction.
        let mut stolen = call(0);
        stolen.signatures = Request::sign(call(0).ops, 1, MAX_EXPIRY, &[&key(1)]).signatures;
        assert!(!chain(Some(0)).call(Asset::B, &stolen));
        assert_eq!(Request::decode(call(0).encode()).unwrap(), call(0));
    }

    /// Two ids with one address. Else a merge that locks both would write the account twice.
    #[test]
    fn users_with_the_same_address_are_kept_apart() {
        let real = user(1);
        let mut bytes = real.encode().to_vec();
        bytes[0] ^= 1;
        let twin = UserId::decode(Bytes::from(bytes)).unwrap();
        assert!(twin != real && address(&twin) == address(&real));
        for evm in [None, Some(0)] {
            let mut state = chain(evm);
            assert_eq!(state.get(&Slot::Native(twin)), 0);
            let pay = Transfer::sign(&key(2), Asset::B, &twin, 5, 0);
            assert_eq!(state.transfer(Asset::B, &pay), evm.is_none());
            assert_eq!(state.get(&Slot::Native(real)), 100_000);
            // Whether it may lock the twin's account. It does not get as far as the signatures.
            let ops = [Asset::A, Asset::B].map(|chain| Op::Move {
                chain,
                asset: chain,
                from: real,
                to: twin,
                amount: 5,
            });
            let (nonce, expires) = (0, MAX_EXPIRY);
            let request = Request {
                ops: ops.into(),
                nonce,
                fee: None,
                expires,
                asked: vec![],
                list: Default::default(),
                fills: vec![],
                signatures: vec![],
            };
            assert_eq!(state.ready(Asset::B, &request), evm.is_none());
        }
        let accounts = [BTreeMap::new(), [(real, 1), (twin, 1)].into()];
        let with = |evm| [Contracts::default(), Contracts { evm, ..Contracts::default() }];
        assert!(genesis(&accounts, &with(None)).is_some());
        let rules = Rules { gas_price: 0, chain_id: 1, wallets: false };
        assert!(genesis(&accounts, &with(Some(rules))).is_none());
    }
}
