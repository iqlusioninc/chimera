//! Calls to contracts in merged programs.
//!
//! Both chains run these calls, but only one of them has the contract. So a program lists what its calls
//! use, see [`List`]. The join of the chain that has it brings the code and the values, see [`Loaded`], and
//! locks the values. A call that uses anything else fails, and the program with it. So what a call does only
//! depends on what is in the merged block.
//!
//! Numbers that the chains know by name, such as reserves and users' balances, keep their names: programs list
//! them as [`Slot`]s, and this module says where contracts see them. If one number had two names, two
//! programs could change two copies of it.
use crate::{
    base::JOIN_BODY,
    evm::{
        self, Address, Done, FEES, Log, MARKET, RELAY, Receipt, SYSTEM, address, allowance, stored,
    },
    market::Slot,
    tx::{Asset, MAX_SLOTS, Op, Request, UserId, View, record},
};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, RangeCfg, Read, Write};
use commonware_cryptography::{Hasher as _, Sha256};
use revm::{
    Context, Database, ExecuteEvm as _, Journal, MainBuilder as _, MainContext as _,
    bytecode::{Bytecode, opcode},
    context::{BlockEnv, CfgEnv, TxEnv, result::EVMError, result::ExecutionResult},
    database_interface::DBErrorMarker,
    interpreter::{
        Instruction, InstructionContext, InstructionResult, instructions::contract,
        instructions::host, interpreter::EthInterpreter, interpreter_types::InputsTr as _,
    },
    primitives::{Address as RevmAddress, B256, TxKind, U256, keccak256},
    state::AccountInfo,
};
use std::collections::{BTreeMap, BTreeSet};

/// Most gas that the calls of one join can ask for, on both chains together. Every validator of both chains has to
/// run it before it can go on, and some instructions are slow for their gas, see `examples/gas.rs`.
pub const JOIN_GAS: u64 = 2_000_000;
/// Most bytes of code that one join can bring.
pub const JOIN_CODE: usize = 256 * 1024;
/// Largest code of a contract. An EVM does not create larger ones.
pub const MAX_CODE: usize = 24_576;
/// Names the rules of the EVM. If two joins have different ones, all programs with calls fail.
pub(crate) const VERSION: u8 = 1;
/// Most contracts that a program can list.
const MAX_CONTRACTS: usize = 64;

/// A word of a contract's storage.
pub type Place = (Address, [u8; 32]);
/// Words of storage on both chains.
pub type Words = BTreeMap<(Asset, Address, [u8; 32]), [u8; 32]>;

record!(
    /// A contract that a program uses.
    Contract {
        /// Its chain.
        chain: Asset = (),
        /// Where it is.
        address: Address = (),
        /// Keccak-256 hash of its code. The program fails if the contract gets other code.
        hash: [u8; 32] = (),
        /// Size of its code.
        size: u32 = (),
        /// Whether calls can use its ether, and what it has in the market if that is on the list. Otherwise they can
        /// only run its code and use its words.
        ether: bool = (),
        /// The storage that calls can use. Empty for [`MARKET`], whose numbers have names.
        words: Vec<[u8; 32]> = (RangeCfg::from(..=MAX_SLOTS), ()),
        /// Owners and spenders of the partner's asset, whose allowances calls can use. Only for [`MARKET`].
        allowances: Vec<(Address, Address)> = (RangeCfg::from(..=MAX_SLOTS), ((), ())),
    }
);

record!(
    /// What the calls of a program use, besides what its other steps do. In order, and without repetitions.
    #[derive(Default)]
    List {
        /// Every contract whose code runs, or that has storage or ether which they use.
        contracts: Vec<Contract> = (RangeCfg::from(..=MAX_CONTRACTS), ()),
        /// Numbers with names. Users have to agree if it is about their balances, but not contracts whose ether is listed.
        slots: Vec<(Asset, Slot)> = (RangeCfg::from(..=MAX_SLOTS), ((), ())),
    }
);

record!(
    /// A contract in a join.
    Loaded {
        /// Where it is.
        address: Address = (),
        /// What it runs.
        code: Bytes = RangeCfg::from(..=MAX_CODE),
        /// Storage that programs use, and what it had when the chain joined.
        words: Vec<([u8; 32], [u8; 32])> = (RangeCfg::from(..=MAX_SLOTS), ((), ())),
    }
);

impl Contract {
    /// The words of its storage that calls can use. Those of numbers with names are missing.
    pub fn places(&self) -> impl Iterator<Item = [u8; 32]> {
        let allowances = self.allowances.iter().map(|(owner, spender)| allowance(*owner, *spender));
        self.words.iter().copied().chain(allowances)
    }

    /// Whether calls can change anything of it, so that a merge has to lock that.
    pub(crate) fn locks(&self) -> bool {
        self.ether || !self.words.is_empty() || !self.allowances.is_empty()
    }

    /// Whether this is the code that the program expects, and code that an EVM could have created. Those with
    /// this first byte mean something else, and revm panics if they are malformed. A captured chain could
    /// bring one.
    pub(crate) fn matches(&self, code: &[u8]) -> bool {
        let possible = code.first() != Some(&0xef);
        possible && code.len() == self.size as usize && keccak256(code).0 == self.hash
    }

    fn valid(&self) -> bool {
        let sorted = self.words.is_sorted_by(|a, b| a < b)
            && self.allowances.is_sorted_by(|a, b| a < b)
            && (1..=MAX_CODE).contains(&(self.size as usize));
        let market = self.address == MARKET;
        let named =
            if market { !self.ether && self.words.is_empty() } else { self.allowances.is_empty() };
        // These have other rules, and their state changes outside of transactions.
        sorted && named && ![SYSTEM, RELAY, FEES].contains(&self.address)
    }
}

impl List {
    /// The slots that it locks.
    pub(crate) fn slots(&self) -> impl Iterator<Item = (Asset, Slot)> {
        let ether = self.contracts.iter().filter(|contract| contract.ether);
        let ether = ether.map(|c| (c.chain, Slot::Native(UserId::wallet(c.address))));
        self.slots.iter().cloned().chain(ether)
    }

    /// The contracts on a chain.
    pub(crate) fn on(&self, chain: Asset) -> impl Iterator<Item = &Contract> {
        self.contracts.iter().filter(move |contract| contract.chain == chain)
    }

    /// Whether the program has a list that both chains can work with, and room for it.
    pub(crate) fn fits(request: &Request) -> bool {
        let list = &request.list;
        let called: BTreeSet<_> = request.calls().map(|(_, call)| call.chain).collect();
        let mut chains = list.contracts.iter().map(|c| c.chain);
        let mut others = list.slots.iter().map(|(chain, _)| *chain);
        chains.all(|chain| called.contains(&chain))
            && others.all(|chain| called.contains(&chain))
            && list.contracts.iter().all(Contract::valid)
            && list.contracts.is_sorted_by(|a, b| (a.chain, a.address) < (b.chain, b.address))
            && list.slots.is_sorted_by(|a, b| a < b)
            && list.slots.iter().all(|(_, slot)| *slot != Slot::Fees)
            && (called.is_empty() || request.room() <= JOIN_BODY)
            && Budget::default().has_room(request)
    }
}

/// A step that calls a contract, see [`Op::Call`].
pub(crate) struct Call<'a> {
    pub(crate) chain: Asset,
    pub(crate) from: &'a UserId,
    pub(crate) to: &'a Address,
    value: u64,
    pub(crate) gas: u64,
    pub(crate) data: &'a Bytes,
}

impl<'a> Call<'a> {
    pub(crate) fn new(op: &'a Op) -> Option<Self> {
        let Op::Call { chain, from, to, value, gas, data } = op else { return None };
        Some(Self { chain: *chain, from, to, value: *value, gas: *gas, data: &data.0 })
    }
}

/// What the programs of a join use. Both chains count both joins, although neither knows the other's
/// contracts, or else they would pick different programs.
#[derive(Clone, Debug, Default)]
pub(crate) struct Budget {
    gas: u64,
    slots: BTreeSet<(Asset, Slot)>,
    words: BTreeSet<(Asset, Address, [u8; 32])>,
    codes: BTreeSet<(Asset, Address, u32)>,
    /// Slots and words on each chain.
    used: [usize; 2],
    /// Bytes of code on each chain.
    code: [usize; 2],
}

impl Budget {
    /// Whether a join has room for this program, too.
    pub(crate) fn has_room(&self, request: &Request) -> bool {
        let (mut used, mut code) = (self.used, self.code);
        for slot in request.footprint().iter().filter(|slot| !self.slots.contains(slot)) {
            used[slot.0 as usize] += 1;
        }
        for contract in &request.list.contracts {
            let (chain, address) = (contract.chain, contract.address);
            let new = contract.places().filter(|p| !self.words.contains(&(chain, address, *p)));
            used[chain as usize] += new.count();
            if !self.codes.contains(&(chain, address, contract.size)) {
                code[chain as usize] += contract.size as usize;
            }
        }
        self.gas.saturating_add(request.gas()) <= JOIN_GAS
            && used.iter().all(|used| *used <= MAX_SLOTS)
            && code.iter().all(|code| *code <= JOIN_CODE)
    }

    /// Adds a program if there is room for it.
    pub(crate) fn add(&mut self, request: &Request) -> bool {
        if !self.has_room(request) {
            return false;
        }
        self.gas += request.gas();
        for slot in request.footprint() {
            let chain = slot.0 as usize;
            self.used[chain] += usize::from(self.slots.insert(slot));
        }
        for contract in &request.list.contracts {
            let (chain, address) = (contract.chain, contract.address);
            for place in contract.places() {
                self.used[chain as usize] +=
                    usize::from(self.words.insert((chain, address, place)));
            }
            if self.codes.insert((chain, address, contract.size)) {
                self.code[chain as usize] += contract.size as usize;
            }
        }
        true
    }

    /// Whether one join has room for all of these.
    pub(crate) fn all_fit<'a>(mut requests: impl Iterator<Item = &'a Request>) -> bool {
        let mut budget = Self::default();
        requests.all(|request| budget.add(request))
    }
}

/// What the contracts on this chain need that these programs list: their addresses and words.
pub(crate) fn wanted<'a>(
    requests: impl Iterator<Item = &'a Request>,
    chain: Asset,
) -> BTreeMap<Address, BTreeSet<[u8; 32]>> {
    let mut wanted = BTreeMap::<_, BTreeSet<_>>::new();
    for contract in requests.flat_map(|request| request.list.on(chain)) {
        wanted.entry(contract.address).or_default().extend(contract.places());
    }
    wanted
}

/// Whether a join of this chain brings what its programs list, and nothing else.
pub(crate) fn brings<'a>(
    loaded: &[Loaded],
    requests: impl Iterator<Item = &'a Request> + Clone,
    chain: Asset,
) -> bool {
    let has = loaded.iter().map(|l| (l.address, l.words.iter().map(|(place, _)| *place)));
    let codes: BTreeMap<_, _> = loaded.iter().map(|l| (l.address, &l.code)).collect();
    let wanted = wanted(requests.clone(), chain);
    has.map(|(address, places)| (address, places.collect::<Vec<_>>()))
        .eq(wanted.into_iter().map(|(address, places)| (address, places.into_iter().collect())))
        && requests
            .flat_map(|request| request.list.on(chain))
            .all(|contract| contract.matches(codes[&contract.address]))
}

/// Why a program had no effect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failure {
    /// The step that failed, counted from 0. One more than there are if all ran, but a flash loan was not paid
    /// back, or the transit account was left with something.
    pub step: usize,
    /// What happened.
    pub why: Why,
}

/// Why a step failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// Someone has too little, or a rule of the pool or market forbids it.
    Refused,
    /// The contract undid its changes and stopped.
    Reverted,
    /// The contract ran out of gas or did something that the EVM does not allow.
    Halted,
    /// The call used an account that is not on the program's list, or its ether.
    Account(Address),
    /// The call used a word of a contract's storage that is not on the list.
    Word(Address, [u8; 32]),
    /// The call created or destroyed a contract.
    Creates,
    /// The numbers do not add up after the call.
    Unbalanced,
    /// The chains have different rules for calls.
    Rules,
    /// The step needs a result that an earlier one does not have, or one that is too large for an amount.
    Result,
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use commonware_formatting::hex;
        write!(f, "step {}: ", self.step + 1)?;
        match &self.why {
            Why::Refused => write!(f, "someone has too little, or a rule forbids it"),
            Why::Reverted => write!(f, "the contract reverted"),
            Why::Halted => write!(f, "the contract ran out of gas or broke a rule of the EVM"),
            Why::Account(account) => write!(f, "0x{} or its ether is not listed", hex(account)),
            Why::Word(contract, word) => {
                write!(f, "word 0x{} of 0x{} is not listed", hex(word), hex(contract))
            }
            Why::Creates => write!(f, "the call created or destroyed a contract"),
            Why::Unbalanced => write!(f, "the numbers do not add up after the call"),
            Why::Result => {
                write!(f, "an earlier step has no such result, or it is too large for an amount")
            }
            Why::Rules => write!(f, "the chains have different rules for calls"),
        }
    }
}

/// A call that took effect.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Called {
    /// Its chain.
    pub chain: Asset,
    /// The step.
    pub op: Op,
    /// What it did.
    pub(crate) done: Done,
}

/// What calls see of a chain besides the numbers and words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Site {
    pub(crate) version: u8,
    pub(crate) chain_id: u64,
    pub(crate) height: u64,
    pub(crate) time: u64,
}

/// Everything that two joins bring for the calls of their programs.
#[derive(Clone, Debug)]
pub(crate) struct World {
    pub(crate) chains: [Site; 2],
    pub(crate) words: Words,
    pub(crate) codes: BTreeMap<(Asset, Address), Bytes>,
}

/// The calls of a program while it runs.
pub(crate) struct Calls<'a> {
    world: &'a World,
    request: &'a Request,
    /// The listed words.
    pub(crate) words: Words,
    /// The calls so far.
    pub(crate) done: Vec<Called>,
}

impl<'a> Calls<'a> {
    pub(crate) fn new(world: &'a World, request: &'a Request) -> Self {
        let words = request.list.contracts.iter().flat_map(|contract| {
            contract.places().map(|place| (contract.chain, contract.address, place))
        });
        let words = words.map(|key| (key, world.words[&key])).collect();
        Self { world, request, words, done: Vec::new() }
    }

    /// Runs a call on these numbers and returns what the contract does, or leaves some of its changes behind if it
    /// fails.
    pub(crate) fn call(&mut self, op: &Op, step: usize, view: &mut View) -> Result<Bytes, Why> {
        let call = Call::new(op).expect("a call");
        let chain = call.chain;
        let place = self.world.chains[chain as usize];
        if self.world.chains.iter().any(|chain| chain.version != VERSION) {
            return Err(Why::Rules);
        }
        // Two users with one address would share their ether. An honest chain only lets one of them take part.
        let natives = view.keys().filter_map(|(c, slot)| match slot {
            Slot::Native(user) if *c == chain => Some(address(user)),
            _ => None,
        });
        let mut seen = BTreeSet::new();
        if !natives.into_iter().all(|address| seen.insert(address)) {
            return Err(Why::Refused);
        }
        let part = Part::new(self, view, chain);
        let (ether, before) = (part.ether.clone(), part.total());
        let from = address(call.from);
        let known = Known { ether: ether.keys().copied().collect(), fault: None };
        let coded = part.codes.contains_key(&from);
        let tx = TxEnv {
            caller: from.into(),
            gas_limit: call.gas,
            kind: TxKind::Call((*call.to).into()),
            value: U256::from(call.value),
            data: call.data.clone().into(),
            nonce: u64::from(coded),
            chain_id: Some(place.chain_id),
            ..TxEnv::default()
        };
        let context = Context::mainnet().with_db(part).with_chain(known);
        let context = context.with_block(BlockEnv {
            number: U256::from(place.height),
            timestamp: U256::from(place.time / 1000),
            ..evm::block()
        });
        let context = context.modify_cfg_chained(|cfg| {
            cfg.set_spec_and_mainnet_gas_params(evm::RULES);
            cfg.chain_id = place.chain_id;
            cfg.disable_eip3607 = true; // Contracts call, too.
        });
        let mut evm = context.build_mainnet();
        guard(evm.instruction.instruction_table_mut());
        let done = evm.transact(tx);
        if let Some(fault) = evm.ctx.chain.fault {
            return Err(fault);
        }
        let done = done.map_err(|error| match error {
            EVMError::Database(Missing { account, word: Some(word) }) => Why::Word(account, word),
            EVMError::Database(Missing { account, .. }) => Why::Account(account),
            _ => Why::Refused,
        })?;
        let (logs, output) = match &done.result {
            ExecutionResult::Success { logs, output, .. } => {
                (logs.iter().map(Log::from).collect(), output.data().0.clone())
            }
            ExecutionResult::Revert { .. } => return Err(Why::Reverted),
            ExecutionResult::Halt { .. } => return Err(Why::Halted),
        };

        // None of these checks trusts the EVM or the contracts.
        let mut ether = ether;
        let names = names(view, chain);
        for (account, after) in &done.state {
            let account = account.into_array();
            if after.is_created() || after.is_selfdestructed() {
                return Err(Why::Creates);
            }
            let left = u64::try_from(after.info.balance).map_err(|_| Why::Unbalanced)?;
            match ether.get_mut(&account) {
                Some(ether) => *ether = left,
                None if left > 0 => return Err(Why::Account(account)),
                None => {}
            }
            for (place, word) in after.storage.iter().filter(|(_, word)| word.is_changed()) {
                let (place, word) = (place.to_be_bytes::<32>(), word.present_value);
                if let Some(slot) = names.get(&place).filter(|_| account == MARKET) {
                    let number = u64::try_from(word).map_err(|_| Why::Unbalanced)?;
                    view.insert((chain, slot.clone()), number);
                } else {
                    let old = self.words.get_mut(&(chain, account, place));
                    *old.ok_or(Why::Word(account, place))? = word.to_be_bytes();
                }
            }
        }
        for ((c, slot), number) in view.iter_mut() {
            if let Slot::Native(user) = slot
                && *c == chain
            {
                *number = ether[&address(user)];
            }
        }
        let after: u128 = ether.values().copied().map(u128::from).sum();
        let market = ether.get(&MARKET).copied().map(u128::from);
        if after != before || market.is_some_and(|ether| ether != backed(view, chain)) {
            return Err(Why::Unbalanced);
        }

        let program = self.request.id();
        let id = [b"chimera-called", program.as_ref(), &(step as u64).to_be_bytes()];
        let receipt = Receipt { ran: true, gas: done.result.tx_gas_used(), created: None };
        let done = Done { id: Sha256::hash(&id), from, nonce: 0, price: 0, receipt, logs };
        self.done.push(Called { chain, op: op.clone(), done });
        Ok(output)
    }
}

/// Where contracts on this chain see the numbers of the market.
fn names(view: &View, chain: Asset) -> BTreeMap<[u8; 32], Slot> {
    let slots = view.keys().filter(|(c, _)| *c == chain);
    slots.filter_map(|(_, slot)| Some((stored(chain, slot)?, slot.clone()))).collect()
}

/// The part of the market's ether that these numbers stand for.
fn backed(view: &View, chain: Asset) -> u128 {
    let ether = |slot: &Slot| match slot {
        Slot::Collateral(_) | Slot::Abroad => true,
        Slot::Reserve(asset) => *asset == chain,
        _ => false,
    };
    let numbers = view.iter().filter(|((c, slot), _)| *c == chain && ether(slot));
    numbers.map(|(_, number)| u128::from(*number)).sum()
}

/// Something that is not on the program's list.
#[derive(Clone, Copy, Debug)]
struct Missing {
    account: Address,
    word: Option<[u8; 32]>,
}

impl std::fmt::Display for Missing {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "not listed")
    }
}

impl std::error::Error for Missing {}
impl DBErrorMarker for Missing {}

/// What a call can see of a chain.
#[derive(Debug)]
struct Part {
    codes: BTreeMap<Address, Bytes>,
    /// Without the ether of contracts that is not listed.
    ether: BTreeMap<Address, u64>,
    words: BTreeMap<Place, [u8; 32]>,
}

impl Part {
    fn new(calls: &Calls<'_>, view: &View, chain: Asset) -> Self {
        let here = view.iter().filter(|((c, _), _)| *c == chain);
        let mut ether: BTreeMap<_, _> = here
            .filter_map(|((_, slot), number)| match slot {
                Slot::Native(user) => Some((address(user), *number)),
                _ => None,
            })
            .collect();
        let codes: BTreeMap<_, _> = calls
            .request
            .list
            .on(chain)
            .map(|c| (c.address, calls.world.codes[&(chain, c.address)].clone()))
            .collect();
        let words = calls.words.iter().filter(|((c, ..), _)| *c == chain);
        let mut words: BTreeMap<_, _> =
            words.map(|((_, address, place), word)| ((*address, *place), *word)).collect();
        if codes.contains_key(&MARKET) {
            // At most what the market has, so it fits.
            ether.insert(MARKET, backed(view, chain).try_into().unwrap_or(u64::MAX));
            for (place, slot) in names(view, chain) {
                let number = U256::from(view[&(chain, slot)]);
                words.insert((MARKET, place), number.to_be_bytes());
            }
        }
        Self { codes, ether, words }
    }

    fn total(&self) -> u128 {
        self.ether.values().copied().map(u128::from).sum()
    }
}

/// The accounts that every chain has. They have no code in the usual sense.
fn is_builtin(address: &Address) -> bool {
    address[..18] == [0; 18]
}

impl Database for Part {
    type Error = Missing;

    fn basic(&mut self, address: RevmAddress) -> Result<Option<AccountInfo>, Missing> {
        let address = address.into_array();
        let (code, ether) = (self.codes.get(&address), self.ether.get(&address));
        if code.is_none() && ether.is_none() && !is_builtin(&address) {
            return Err(Missing { account: address, word: None });
        }
        let info =
            code.map(|code| AccountInfo::from_bytecode(Bytecode::new_raw(code.clone().into())));
        let info = info.unwrap_or_default().with_nonce(code.is_some().into());
        Ok(Some(info.with_balance(U256::from(ether.copied().unwrap_or(0)))))
    }

    fn code_by_hash(&mut self, _: B256) -> Result<Bytecode, Missing> {
        unreachable!("accounts come with their code")
    }

    fn storage(&mut self, address: RevmAddress, place: U256) -> Result<U256, Missing> {
        let (account, place) = (address.into_array(), place.to_be_bytes());
        let word = self.words.get(&(account, place));
        word.map(|word| U256::from_be_bytes(*word)).ok_or(Missing { account, word: Some(place) })
    }

    /// Contracts cannot see old blocks.
    fn block_hash(&mut self, _: u64) -> Result<B256, Missing> {
        Ok(B256::ZERO)
    }
}

/// Whose ether a call can see. The database cannot refuse the others, because it does not know what an account
/// is loaded for.
#[derive(Debug)]
struct Known {
    ether: BTreeSet<Address>,
    fault: Option<Why>,
}

type Host = Context<BlockEnv, TxEnv, CfgEnv, Part, Journal<Part>, Known>;
type Step<'a> = InstructionContext<'a, Host, EthInterpreter>;
type Stepped = Result<(), InstructionResult>;

/// Stops the contract, and later the whole program, even if another contract catches the error.
fn stop(step: &mut Step<'_>, why: Why) -> Stepped {
    step.host.chain.fault.get_or_insert(why);
    Err(InstructionResult::InvalidFEOpcode)
}

/// Stops unless this account's ether is listed.
fn needs_ether(step: &mut Step<'_>, account: RevmAddress) -> Stepped {
    let account = account.into_array();
    if step.host.chain.ether.contains(&account) {
        Ok(())
    } else {
        stop(step, Why::Account(account))
    }
}

fn top(step: &Step<'_>, index: usize) -> Result<U256, InstructionResult> {
    step.interpreter.stack.peek(index)
}

fn own(step: &Step<'_>) -> RevmAddress {
    step.interpreter.input.target_address()
}

fn to_address(word: U256) -> RevmAddress {
    RevmAddress::from_word(B256::from(word))
}

/// Replaces the instructions that depend on something that is not listed, but that the EVM would not ask for.
fn guard(table: &mut [Instruction<EthInterpreter, Host>; 256]) {
    let mut set = |code: u8, run| table[code as usize] = Instruction::new(run);
    set(opcode::BALANCE, |mut step| {
        let account = to_address(top(&step, 0)?);
        needs_ether(&mut step, account)?;
        host::balance(step)
    });
    set(opcode::SELFBALANCE, |mut step| {
        let account = own(&step);
        needs_ether(&mut step, account)?;
        host::selfbalance(step)
    });
    set(opcode::CALL, |mut step| {
        if !top(&step, 2)?.is_zero() {
            let (from, to) = (own(&step), to_address(top(&step, 1)?));
            needs_ether(&mut step, from)?;
            needs_ether(&mut step, to)?;
        }
        contract::call::<{ opcode::CALL }, _, _>(step)
    });
    set(opcode::CALLCODE, |mut step| {
        if !top(&step, 2)?.is_zero() {
            let from = own(&step);
            needs_ether(&mut step, from)?;
        }
        contract::call::<{ opcode::CALLCODE }, _, _>(step)
    });
    set(opcode::SELFDESTRUCT, |mut step| stop(&mut step, Why::Creates));
    set(opcode::CREATE, |mut step| stop(&mut step, Why::Creates));
    set(opcode::CREATE2, |mut step| stop(&mut step, Why::Creates));
    // Whether an account without code exists depends on how many transactions it sent.
    set(opcode::EXTCODEHASH, |mut step| {
        let account = to_address(top(&step, 0)?).into_array();
        if !step.host.journaled_state.database.codes.contains_key(&account) {
            return stop(&mut step, Why::Account(account));
        }
        host::extcodehash(step)
    });
}
