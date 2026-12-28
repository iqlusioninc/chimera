//! Tests of merged programs that call contracts.
use crate::{
    across::simulate_on,
    asked::{Chains, input, me, pays, unsigned, user, word},
    calls::{
        Budget, Calls, Contract, Failure, JOIN_CODE, JOIN_GAS, List, Loaded, MAX_CODE, Site,
        VERSION, Why, World,
    },
    eth::{Origin, Past, tests::wallet},
    evm::{Address, Call, Data, MARKET, SYSTEM, address, stored},
    joint::{Effect, run},
    market::{self, Slot},
    merger::tests::{merge_with, resolve_all},
    state::{Refusal, State},
    tx::{Asset, Block, Join, MAX_SLOTS, Op, Request, TRANSIT, User as _, UserId, View},
};
use bytes::Bytes;
use commonware_codec::{Decode as _, Encode as _};
use commonware_cryptography::Hasher as _;
use commonware_cryptography::Sha256;
use commonware_formatting::from_hex;
use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::keccak256;
use std::collections::BTreeSet;

const A: Asset = Asset::A;
const B: Asset = Asset::B;
/// `contracts/Probe.sol`, with the code that creates it.
const PROBE: &str = include_str!("../contracts/Probe.hex");

/// An address as an argument.
fn who(address: Address) -> [u8; 32] {
    UserId::wallet(address).as_ref().try_into().unwrap()
}

/// Input with bytes as the last argument.
fn with_bytes(function: &str, first: [u8; 32], bytes: &[u8]) -> Vec<u8> {
    let mut data = input(function, &[first, word(64), word(bytes.len() as u64)]);
    data.extend(bytes);
    data.resize(data.len().next_multiple_of(32) + 4, 0);
    data
}

fn call(from: UserId, to: Address, value: u64, data: Vec<u8>) -> Op {
    Op::Call { chain: B, from, to, value, gas: 300_000, data: Data(data.into()) }
}

/// Makes a program need chain A, too.
fn anchor() -> Op {
    Op::Require { chain: A, asset: A, account: user(1).id(), at_least: 0 }
}

/// Both chains, where wallet 1 has created an open contract with 1000 ether, and one that is not.
struct Test {
    chains: Chains,
    open: Address,
    shut: Address,
    nonce: u64,
}

impl Test {
    fn new() -> Self {
        let mut chains = Chains::new(false, [0, 0]);
        let mut create = |open: u64| {
            let code = [from_hex(PROBE.trim()).unwrap(), word(open).to_vec()].concat();
            assert!(chains.send(1, None, 1000, code));
            chains.evm().results.last().unwrap().receipt.created.unwrap()
        };
        let (open, shut) = (create(1), create(0));
        Self { chains, open, shut, nonce: 0 }
    }

    /// Lists this contract with everything given.
    fn contract(&self, address: Address, ether: bool, words: &[u64]) -> Contract {
        let code = self.chains.evm().code(&address).unwrap();
        let (hash, size) = (keccak256(code).0, code.len() as u32);
        let words = words.iter().map(|x| word(*x)).collect();
        Contract { chain: B, address, hash, size, ether, words, allowances: vec![] }
    }

    fn list(&self, mut contracts: Vec<Contract>, mut slots: Vec<(Asset, Slot)>) -> List {
        contracts.sort_by_key(|contract| contract.address);
        slots.sort();
        List { contracts, slots }
    }

    /// A program of these steps, signed by user 1.
    fn program(&mut self, ops: Vec<Op>, list: List) -> Request {
        self.nonce += 1;
        let ops = [vec![anchor()], ops].concat();
        let program = Request { nonce: self.nonce, list, ..unsigned(ops, None, &[]) };
        program.sign_rest(&[&user(1)], |_| false).unwrap()
    }

    /// Runs it in a merged block, and applies that.
    fn run(&mut self, program: &Request) -> Result<(), Failure> {
        assert!(self.chains.merge(program));
        assert!(self.chains.states.iter().all(|state| !state.idle(A) || !state.idle(B)));
        let height = self.chains.history.height;
        let outcome = self.chains.history.resolutions[&height].outcomes[&program.id()];
        let totals = [A, B].map(|asset| self.chains.total(asset));
        self.chains.next(2);
        assert_eq!([A, B].map(|asset| self.chains.total(asset)), totals);
        assert_eq!(outcome.ran, outcome.failure.is_none());
        outcome.failure.map_or(Ok(()), Err)
    }

    fn word(&self, contract: Address, place: u64) -> [u8; 32] {
        self.chains.evm().storage(&contract, &word(place))
    }

    fn why(&mut self, data: Vec<u8>, list: List) -> Option<Why> {
        let program = self.program(vec![call(user(1).id(), self.open, 0, data)], list);
        let before = self.chains.states[1].evm.as_ref().unwrap().storage(&self.open, &word(0));
        let failure = self.run(&program).err();
        if let Some(failure) = failure {
            assert_eq!(failure.step, 1);
            assert_eq!(self.word(self.open, 0), before);
        }
        failure.map(|failure| failure.why)
    }
}

fn add(amount: u64) -> Vec<u8> {
    input("add(uint256)", &[word(amount)])
}

#[test]
fn a_merge_calls_a_contract() {
    let mut test = Test::new();
    let me = user(1).id();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let program =
        test.program(vec![call(me, test.open, 0, add(7)), call(me, test.open, 0, add(5))], list);
    assert_eq!(Request::decode_cfg(program.encode(), &()).unwrap(), program);
    let mut states = test.chains.states.clone();
    let join = states[1].join(B, vec![program.clone()]).unwrap();
    assert_eq!(join.contracts[0].words, [(word(0), word(0))]);
    assert_eq!(Join::decode_cfg(join.encode(), &()).unwrap(), join);

    assert_eq!(test.run(&program), Ok(()));
    assert_eq!(test.word(test.open, 0), word(12));
    // The block that applies it shows the calls.
    let evm = test.chains.evm();
    let [first, second] = evm.results.as_slice() else { panic!("two calls") };
    assert_eq!((first.from, first.receipt.ran), (address(&me), true));
    assert_eq!(first.logs[0].topics[1], who(address(&me)));
    assert_eq!(second.logs[0].data[32..], word(12));
    assert_ne!(first.id, second.id);
    let state = &test.chains.states[1];
    let block = Block {
        chain: B,
        parent: Sha256::hash(&[]),
        height: state.height,
        time: state.time,
        lane_height: 1,
        lane_tip: state.lane_tip,
        yielded: false,
        from_l1: false,
        transfers: vec![],
        calls: vec![],
        ethereum: vec![],
        join: None,
        exit: None,
        state: None,
    };
    let mut past = Past::default();
    past.add(&block, state);
    let shown = &past.block(state.height).unwrap().transactions;
    assert_eq!(shown.len(), 2);
    let Origin::Chain(call) = &shown[1].0 else { panic!("from the chain") };
    assert_eq!((call.from, call.to, &call.data[..]), (me, Some(test.open), &add(5)[..]));
    test.chains.next(3);
    assert!(test.chains.evm().results.is_empty(), "only once");
}

/// Chain B, and programs of which one join only has room for some: two because of their gas, and four because
/// of the words that they lock.
pub(crate) fn heavy() -> (State, [Vec<Request>; 2]) {
    let mut test = Test::new();
    let (me, open) = (user(1).id(), test.open);
    let gas = JOIN_GAS / 2;
    let op = Op::Call { chain: B, from: me, to: open, value: 0, gas, data: Data(Bytes::new()) };
    let gas = (0..3).map(|_| test.program(vec![op.clone()], List::default())).collect();
    let words = (0..5).map(|i| {
        let words: Vec<_> = (i * 1000..(i + 1) * 1000).collect();
        let list = test.list(vec![test.contract(open, false, &words)], vec![]);
        test.program(vec![call(me, open, 0, vec![])], list)
    });
    let words = words.collect();
    (test.chains.states[1].clone(), [gas, words])
}

/// Only a captured chain has them. Otherwise a call could copy the ether of one to the other.
#[test]
fn users_with_one_address_cannot_share_ether() {
    let test = Test::new();
    let mut twin: [u8; 32] = who(address(&user(1).id()));
    twin[0] = 1;
    let twin = UserId::decode_cfg(Bytes::copy_from_slice(&twin), &()).unwrap();
    let me = UserId::wallet(address(&twin));
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let program = Request { list, ..unsigned(vec![call(me, test.open, 0, add(1))], None, &[me]) };
    let site = Site { version: VERSION, chain_id: 1, height: 1, time: 0 };
    let code = test.chains.evm().code(&test.open).unwrap().clone();
    let world = World {
        chains: [site; 2],
        words: [((B, test.open, word(0)), word(0))].into(),
        codes: [((B, test.open), code)].into(),
    };
    let run = |view: View| {
        market::execute(&program.ops, &program.fills, view, Some(&mut Calls::new(&world, &program)))
    };
    let mut view: View = [((B, Slot::Native(me)), 5)].into();
    assert!(run(view.clone()).is_ok());
    view.insert((B, Slot::Native(twin)), 0);
    assert_eq!(run(view), Err(Failure { step: 0, why: Why::Refused }));
}

/// A captured chain can bring any code for its market. It still cannot claim more than the ether behind it.
#[test]
fn a_forged_market_has_to_add_up() {
    let test = Test::new();
    let me = me(1);
    let reserve = Slot::Reserve(B);
    let run = |number: u8| {
        // Stores this number as the reserve.
        let place = stored(B, &reserve).unwrap();
        let code = Bytes::from([&[0x60, number, 0x7f][..], &place, &[0x55, 0]].concat());
        let (hash, size) = (keccak256(&code).0, code.len() as u32);
        let forged = Contract { hash, size, ..test.contract(MARKET, false, &[]) };
        let list = test.list(vec![forged], vec![(B, reserve.clone())]);
        let ops = vec![call(me, MARKET, 5, vec![])];
        let program = Request { list, ..unsigned(ops, None, &[me]) };
        let site = Site { version: VERSION, chain_id: 1, height: 1, time: 0 };
        let codes = [((B, MARKET), code)].into();
        let world = World { chains: [site; 2], words: Default::default(), codes };
        let view = [((B, Slot::Native(me)), 9), ((B, reserve.clone()), 100)].into();
        market::execute(&program.ops, &program.fills, view, Some(&mut Calls::new(&world, &program)))
    };
    assert_eq!(run(105).unwrap().0[&(B, reserve.clone())], 105, "it got 5");
    for wrong in [0, 100, 104, 106, 255] {
        assert_eq!(run(wrong), Err(Failure { step: 0, why: Why::Unbalanced }));
    }
}

#[test]
fn nobody_calls_as_the_transit_account() {
    let test = Test::new();
    let program = unsigned(vec![anchor(), call(TRANSIT, test.open, 0, add(1))], None, &[]);
    assert!(program.owners().contains(&TRANSIT));
    assert!(program.sign_rest(&[&user(1)], |_| false).is_none());
}

#[test]
fn only_the_chain_of_a_contract_shows_the_call() {
    let mut test = Test::new();
    test.chains.states[0] = Chains::new(true, [0, 0]).states[0].clone();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let program = test.program(vec![call(user(1).id(), test.open, 0, add(1))], list);
    assert_eq!(test.run(&program), Ok(()));
    let shown = [A, B].map(|c| test.chains.states[c as usize].evm.as_ref().unwrap().results.len());
    assert_eq!(shown, [0, 1]);
}

#[test]
fn a_contract_asks_for_a_call() {
    let mut test = Test::new();
    // Long inputs have a length of more than one byte.
    for (nonce, more) in [(1, 0usize), (2, 100), (3, 1000), (4, 16_400)] {
        let words = [word(nonce), word(500_000), word(nonce), word(128), word(more as u64)];
        let mut data = input("ask(uint64,uint64,uint256,bytes)", &words);
        data.resize(data.len() + more.next_multiple_of(32), 0);
        assert!(test.chains.send(1, Some(test.open), 60_000, data));
        let program = test.chains.evm().requests().last().unwrap();
        assert_eq!(program.asked, [UserId::wallet(test.open)]);
        assert_eq!(program.list.contracts, [test.contract(test.open, true, &[0])]);
        let Op::Call { data, .. } = &program.ops[1] else { panic!("a call") };
        assert_eq!(data.0.len(), 36 + more);
        test.chains.next(2);
        assert_eq!(test.run(&program), Ok(()));
        assert_eq!(test.word(test.open, 0), word((1..=nonce).sum()));
        let done = test.chains.evm().results.iter().find(|done| done.from == test.open);
        assert_eq!(done.unwrap().logs[0].topics[1], who(test.open), "it called itself");
    }
}

#[test]
fn a_captured_chain_cannot_bring_code_that_no_evm_creates() {
    let mut test = Test::new();
    let good = test.contract(test.open, false, &[]);
    for code in [
        &b"\xef\x01"[..],
        b"\xef\x01\x00\x01",
        b"\xef\x00",
        b"\xef",
        &[[0xef, 1, 0].as_slice(), &[7; 20]].concat(),
    ] {
        let code = Bytes::copy_from_slice(code);
        let (hash, size) = (keccak256(&code).0, code.len() as u32);
        let list = List { contracts: vec![Contract { hash, size, ..good.clone() }], slots: vec![] };
        let forged = test.program(vec![call(user(1).id(), test.open, 0, vec![])], list);
        let honest = test.list(vec![good.clone()], vec![]);
        let honest = test.program(vec![call(user(1).id(), test.open, 0, vec![])], honest);
        let mut join = test.chains.states[1].clone().join(B, vec![honest]).unwrap();
        join.programs[0].request = forged;
        join.contracts[0].code = code;
        assert!(!join.verify(B));
    }
}

#[test]
fn a_merge_locks_what_it_lists() {
    let mut test = Test::new();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let program = test.program(vec![call(user(1).id(), test.open, 0, add(7))], list);
    let (open, shut) = (test.open, test.shut);
    let ordinary = |state: &State, to: Address, data: Vec<u8>| {
        let from = UserId::wallet(wallet(2).1);
        let call =
            Call { from, to: Some(to), value: 0, gas: 200_000, data: data.into(), access: vec![] };
        let mut evm = state.evm.clone().unwrap();
        let locks = (&state.locks, &state.words);
        evm.run(Sha256::hash(&[]), &call, 0, locks, (state.height, state.time))
    };
    let shown = |state: &State, contract: Address, place: u64| {
        let data = input("isWordLocked(address,bytes32)", &[who(contract), word(place)]);
        let from = UserId::wallet([0; 20]);
        let call = Call {
            from,
            to: Some(SYSTEM),
            value: 0,
            gas: 99_999,
            data: data.into(),
            access: vec![],
        };
        state.evm.as_ref().unwrap().view(&call, 1, 1).unwrap().1[31] == 1
    };
    let mut state = test.chains.states[1].clone();
    assert!(!shown(&state, open, 0));
    state.join(B, vec![program.clone()]).unwrap();
    assert!(shown(&state, open, 0) && !shown(&state, open, 1) && !shown(&state, shut, 0));
    assert_eq!(ordinary(&state, open, add(1)), Err(Refusal::Locked));
    let through = with_bytes("attempt(address,bytes)", who(open), &add(1));
    assert_eq!(ordinary(&state, shut, through), Err(Refusal::Locked));
    assert_eq!(ordinary(&state, open, input("look()", &[])), Ok(()), "other words are free");
    assert_eq!(ordinary(&state, shut, add(1)), Ok(()));
    assert_eq!(test.run(&program), Ok(()));
    let state = &test.chains.states[1];
    assert!(!shown(state, open, 0) && state.words.is_empty());
    assert_eq!(ordinary(state, open, add(1)), Ok(()));
}

#[test]
fn only_open_contracts_get_locked() {
    let mut test = Test::new();
    let me = user(1).id();
    let joins = |test: &Test, program: &Request| {
        let state = &test.chains.states[1];
        let joins = state.clone().join(B, vec![program.clone()]).is_some();
        assert_eq!(state.ready(B, program), joins);
        joins
    };
    for (ether, words, joined) in
        [(false, vec![], true), (true, vec![], false), (false, vec![0], false)]
    {
        let list = test.list(vec![test.contract(test.shut, ether, &words)], vec![]);
        let program = test.program(vec![call(me, test.shut, 0, add(1))], list);
        assert_eq!(joins(&test, &program), joined, "code alone needs no permission");
    }
    // Another contract can run its code on its own storage.
    let contracts =
        vec![test.contract(test.shut, false, &[]), test.contract(test.open, false, &[0])];
    let list = test.list(contracts, vec![]);
    let borrow = with_bytes("borrow(address,bytes)", who(test.shut), &add(4));
    let program = test.program(vec![call(me, test.open, 0, borrow)], list.clone());
    assert_eq!(test.run(&program), Ok(()));
    assert_eq!((test.word(test.open, 0), test.word(test.shut, 0)), (word(4), word(0)));
    // The contract can change its mind.
    let program = test.program(vec![call(me, test.open, 0, add(1))], list);
    assert!(joins(&test, &program));
    assert!(test.chains.send(1, Some(test.open), 0, input("shut()", &[])));
    assert!(!joins(&test, &program));
    // A chain without contracts calls none.
    let ops = vec![Op::Call {
        chain: A,
        from: me,
        to: test.open,
        value: 0,
        gas: 99_999,
        data: Data(Bytes::new()),
    }];
    let program = test.program(
        [ops, vec![Op::Require { chain: B, asset: B, account: me, at_least: 0 }]].concat(),
        List::default(),
    );
    assert!(program.verify());
    assert!(test.chains.states[0].clone().join(A, vec![program]).is_none());
}

#[test]
fn the_code_is_the_one_that_was_agreed_to() {
    let mut test = Test::new();
    let me = user(1).id();
    let good = test.contract(test.open, false, &[0]);
    let mut other = good.hash;
    other[0] ^= 1;
    let mut joins = |contract: Contract| {
        let program = test.program(
            vec![call(me, contract.address, 0, add(1))],
            List { contracts: vec![contract], slots: vec![] },
        );
        test.chains.states[1].clone().join(B, vec![program])
    };
    assert!(joins(Contract { hash: other, ..good.clone() }).is_none());
    assert!(joins(Contract { size: good.size + 1, ..good.clone() }).is_none());
    assert!(joins(Contract { address: wallet(1).1, ..good.clone() }).is_none());
    let join = joins(good).unwrap();
    assert!(join.verify(B));
    // Neither can the chain bring anything else.
    let change = |change: &dyn Fn(&mut Vec<Loaded>)| {
        let mut join = join.clone();
        change(&mut join.contracts);
        !join.verify(B)
    };
    assert!(change(&|c| c[0].code = Bytes::from_static(b"other")));
    assert!(change(&|c| c[0].words.clear()));
    assert!(change(&|c| c[0].words.push((word(1), word(0)))));
    assert!(change(&|c| c.clear()));
    assert!(change(&|c| c.push(Loaded { address: [0xff; 20], code: Bytes::new(), words: vec![] })));
    assert!(change(&|c| c.push(c[0].clone())));
}

#[test]
fn calls_need_what_they_use_on_the_list() {
    let mut test = Test::new();
    let (open, shut, me) = (test.open, test.shut, address(&user(1).id()));
    let list = |test: &Test, ether, words: &[u64]| {
        test.list(vec![test.contract(open, ether, words)], vec![])
    };
    let none = list(&test, false, &[]);
    assert_eq!(test.why(add(1), List::default()), Some(Why::Account(open)));
    assert_eq!(test.why(add(1), none.clone()), Some(Why::Word(open, word(0))));
    let of = |address| input("ether_(address)", &[who(address)]);
    // Accounts whose ether is not listed. The caller's always is.
    assert_eq!(test.why(of(me), none.clone()), None);
    assert_eq!(test.why(of(wallet(2).1), none.clone()), Some(Why::Account(wallet(2).1)));
    assert_eq!(test.why(of(open), none.clone()), Some(Why::Account(open)));
    assert_eq!(test.why(of([0; 20]), none.clone()), Some(Why::Account([0; 20])));
    assert_eq!(test.why(input("own()", &[]), none.clone()), Some(Why::Account(open)));
    let mut ether = list(&test, true, &[]);
    assert_eq!(test.why(input("own()", &[]), ether.clone()), None);
    let hash = |address| input("hash(address)", &[who(address)]);
    assert_eq!(test.why(hash(me), ether.clone()), Some(Why::Account(me)));
    assert_eq!(test.why(hash(open), ether.clone()), None);
    // Even if another contract catches the error, or the program could go on without the answer.
    let tries = |data: &[u8]| with_bytes("attempt(address,bytes)", who(open), data);
    let one = list(&test, false, &[0]);
    assert_eq!(test.why(tries(&input("own()", &[])), one.clone()), Some(Why::Account(open)));
    assert_eq!(test.why(tries(&input("look()", &[])), one.clone()), Some(Why::Word(open, word(1))));
    let through = with_bytes("attempt(address,bytes)", who(shut), &add(1));
    assert_eq!(test.why(through, one.clone()), Some(Why::Account(shut)));
    assert_eq!(test.why(tries(&input("fail()", &[])), one.clone()), None, "others can be caught");
    // Paying needs both accounts.
    let pay = |to: Address, amount| input("pay(address,uint256)", &[who(to), word(amount)]);
    assert_eq!(test.why(pay(me, 5), none), Some(Why::Account(open)));
    assert_eq!(test.why(pay(wallet(2).1, 5), ether.clone()), Some(Why::Account(wallet(2).1)));
    assert_eq!(test.why(pay([0; 20], 5), ether.clone()), Some(Why::Account([0; 20])));
    assert_eq!(test.why(pay(me, 5), ether.clone()), None);
    assert_eq!(test.chains.states[1].balance(&user(1).id()), 5);
    // Nothing can appear or disappear.
    assert_eq!(test.why(input("make()", &[]), ether.clone()), Some(Why::Creates));
    let at = input("makeAt(bytes32)", &[word(5)]);
    assert_eq!(test.why(at, ether.clone()), Some(Why::Creates));
    assert_eq!(test.why(input("end(address)", &[who(me)]), ether.clone()), Some(Why::Creates));
    ether = one;
    assert_eq!(test.why(input("fail()", &[]), ether.clone()), Some(Why::Reverted));
    assert_eq!(test.why(input("spin()", &[]), ether), Some(Why::Halted));
}

#[test]
fn a_failing_call_undoes_the_whole_program() {
    let mut test = Test::new();
    let me = user(1).id();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let cross = Op::Cross { asset: A, to: B, from: me, payee: me, amount: 10 };
    for last in [input("fail()", &[]), input("own()", &[])] {
        let ops = vec![cross.clone(), call(me, test.open, 0, add(1)), call(me, test.open, 0, last)];
        let program = test.program(ops, list.clone());
        assert_eq!(test.run(&program).unwrap_err().step, 3);
        assert_eq!(test.word(test.open, 0), word(0));
        assert_eq!(test.chains.states[0].balance(&me), 1000);
        assert!(test.chains.evm().results.is_empty());
        assert!(test.chains.states.iter().all(|state| state.done(&program.id())));
    }
    // So does a later step that is no call.
    let short = Op::Require { chain: A, asset: A, account: me, at_least: 5000 };
    let program = test.program(vec![call(me, test.open, 0, add(1)), short], list);
    assert_eq!(test.run(&program), Err(Failure { step: 2, why: Why::Refused }));
    assert_eq!(test.word(test.open, 0), word(0));
}

#[test]
fn contracts_see_the_block_that_joined() {
    let mut test = Test::new();
    let me = user(1).id();
    let words: Vec<_> = (1..9).collect();
    let list = test.list(vec![test.contract(test.open, false, &words)], vec![]);
    let program = test.program(vec![call(me, test.open, 0, input("look()", &[]))], list);
    let chain_id = test.chains.evm().rules.chain_id;
    assert_eq!(test.run(&program), Ok(()));
    let seen: Vec<_> = words.iter().map(|place| test.word(test.open, *place)).collect();
    let me = who(address(&me));
    // The helper for merges makes its blocks at height 1 and time 0.
    let block = [word(1), word(0)];
    assert_eq!(seen, [block[0], block[1], word(chain_id), me, me, word(0), word(0), word(1)]);
}

#[test]
fn everyone_agrees_to_calls_and_payments() {
    let mut test = Test::new();
    let (open, them) = (test.open, me(2));
    let list = test.list(vec![test.contract(open, true, &[0])], vec![]);
    // Calls as someone else.
    let program = unsigned(vec![anchor(), call(user(2).id(), open, 0, add(1))], None, &[]);
    assert!(program.clone().sign_rest(&[&user(1)], |_| false).is_none());
    assert!(program.sign_rest(&[&user(1), &user(2)], |_| false).unwrap().verify());
    // Pays someone who did not ask for it, which locks their balance.
    let pay = |to| call(user(1).id(), open, 0, input("pay(address,uint256)", &[who(to), word(5)]));
    let paid = List { slots: vec![(B, Slot::Native(them))], ..list.clone() };
    let ops = vec![anchor(), pay(wallet(2).1)];
    let program = Request { list: paid, ..unsigned(ops, None, &[them]) };
    let program = program.sign_rest(&[&user(1)], |_| false).unwrap();
    assert_eq!(program.owners().len(), 2);
    assert!(!test.chains.states[1].accepts(B, &program));
    assert!(test.chains.ask(2, &program));
    let before = test.chains.states[1].balance(&them);
    assert_eq!(test.run(&program), Ok(()));
    assert_eq!(test.chains.states[1].balance(&them), before + 5);
    // The contract's own ether only needs that it is open. But listing it gives no right to take it.
    let theft =
        Op::Move { chain: B, asset: B, from: UserId::wallet(open), to: user(1).id(), amount: 9 };
    let ops = vec![anchor(), call(user(1).id(), open, 0, add(1)), theft];
    let program = Request { list, ..unsigned(ops, None, &[]) };
    assert!(program.sign_rest(&[&user(1)], |_| false).is_none(), "needs the contract, too");
}

#[test]
fn contracts_cannot_hide_as_users() {
    let test = Test::new();
    let (open, shut) = (test.open, test.shut);
    // Paying this contract would run its code, but the partner would not know.
    let payee = UserId::wallet(shut);
    let list = List {
        contracts: vec![test.contract(open, true, &[])],
        slots: vec![(B, Slot::Native(payee))],
    };
    let pay = call(me(1), open, 0, input("pay(address,uint256)", &[who(shut), word(5)]));
    let mut program = Request { list, ..unsigned(vec![anchor(), pay], None, &[me(1), payee]) };
    let ready = |test: &Test, program: &Request| test.chains.states[1].ready(B, program);
    assert!(!ready(&test, &program));
    program.list.contracts.push(test.contract(shut, false, &[]));
    program.list.contracts.sort_by_key(|contract| contract.address);
    assert!(ready(&test, &program));
}

/// Wallet 1 trades with the pool in three ways.
#[test]
fn the_market_works_the_same_in_every_way() {
    let mut test = Test::new();
    let me = me(1);
    let has = |test: &Test| {
        let state = &test.chains.states[1];
        let slots = [Slot::Native(me), Slot::Bridged(me), Slot::Reserve(A), Slot::Reserve(B)];
        slots.map(|slot| state.get(&slot))
    };
    let buy = input("sellEther(uint256)", &[word(1)]);
    let sell = input("sellToken(uint256,uint256)", &[word(300), word(1)]);
    let market = test.contract(MARKET, false, &[]);
    let slots = [Slot::Bridged(me), Slot::Reserve(A), Slot::Reserve(B)].map(|slot| (B, slot));
    let list = test.list(vec![market.clone()], slots.to_vec());
    let steps =
        vec![anchor(), call(me, MARKET, 1000, buy.clone()), call(me, MARKET, 0, sell.clone())];
    let swaps = vec![
        anchor(),
        Op::Swap { chain: B, account: me, pays: B, amount: 1000, at_least: 1 },
        Op::Swap { chain: B, account: me, pays: A, amount: 300, at_least: 1 },
    ];
    let mut results = Vec::new();
    for (ops, list) in [(steps, list), (swaps, List::default())] {
        let saved = (test.chains.states.clone(), test.chains.history.clone());
        let program = Request { list, ..unsigned(ops, None, &[me]) };
        let program = program.sign_rest(&[&user(1)], |_| false).unwrap();
        // As if it had asked, so that this costs nothing.
        test.chains.states[1].evm.as_mut().unwrap().pretend_agreed(&program, wallet(1).1);
        assert_eq!(test.run(&program), Ok(()));
        results.push(has(&test));
        (test.chains.states, test.chains.history) = saved;
    }
    let mut evm = test.chains.evm().clone();
    for (value, data) in [(1000, buy), (0, sell)] {
        let call = Call {
            from: me,
            to: Some(MARKET),
            value,
            gas: 200_000,
            data: data.into(),
            access: vec![],
        };
        evm.run(Sha256::hash(&[]), &call, 0, (&BTreeSet::new(), &BTreeSet::new()), (1, 1)).unwrap();
    }
    test.chains.states[1].evm = Some(evm);
    results.push(has(&test));
    assert!(results[0][1] > 0 && results.iter().all(|result| *result == results[0]), "{results:?}");
}

#[test]
fn the_market_only_shows_what_is_listed() {
    let mut test = Test::new();
    let mine = user(1).id();
    let market = test.contract(MARKET, false, &[]);
    let raw = Contract { words: vec![word(0)], ..market.clone() };
    let ether = Contract { ether: true, ..market.clone() };
    let mut run = |data: Vec<u8>, contract: &Contract, slots: Vec<Slot>| {
        let list = List {
            contracts: vec![contract.clone()],
            slots: slots.into_iter().map(|s| (B, s)).collect(),
        };
        let program = test.program(vec![call(mine, MARKET, 0, data)], list);
        program.verify().then(|| test.run(&program).map_err(|failure| failure.why))
    };
    let supply = input("totalSupply()", &[]);
    assert_eq!(run(supply.clone(), &raw, vec![]), None, "numbers have names there");
    assert_eq!(run(supply.clone(), &ether, vec![]), None);
    assert!(matches!(run(supply, &market, vec![]), Some(Err(Why::Word(MARKET, _)))));
    let price = input("price()", &[]);
    assert!(matches!(run(price.clone(), &market, vec![]), Some(Err(Why::Word(MARKET, _)))));
    assert_eq!(run(price, &market, vec![Slot::Price]), Some(Ok(())));
    // Tokens can go through the transit account, and allowances work.
    let transfer = input("transfer(address,uint256)", &[who(address(&TRANSIT)), word(0)]);
    let slots = vec![Slot::Bridged(TRANSIT), Slot::Bridged(mine)];
    let mut slots_sorted = slots;
    slots_sorted.sort();
    assert_eq!(run(transfer, &market, slots_sorted), Some(Ok(())));
    let approve = input("approve(address,uint256)", &[who([7; 20]), [0xff; 32]]);
    assert!(matches!(run(approve.clone(), &market, vec![]), Some(Err(Why::Word(MARKET, _)))));
    let allows = Contract { allowances: vec![(address(&mine), [7; 20])], ..market };
    assert_eq!(run(approve, &allows, vec![]), Some(Ok(())));
    let ask = input("allowance(address,address)", &[who(address(&mine)), who([7; 20])]);
    let view = Call {
        from: mine,
        to: Some(MARKET),
        value: 0,
        gas: 99_999,
        data: ask.into(),
        access: vec![],
    };
    assert_eq!(test.chains.evm().view(&view, 1, 1).unwrap().1[..], [0xff; 32]);
}

#[test]
fn lists_have_one_form() {
    let mut test = Test::new();
    let me = user(1).id();
    let ops = vec![call(me, test.open, 0, add(1))];
    let good = test.contract(test.open, true, &[0, 1]);
    let other = test.contract(test.shut, false, &[]);
    let mut fits = |ops: &[Op], contracts: &[&Contract], slots: &[Slot]| {
        let contracts = contracts.iter().map(|c| (*c).clone()).collect();
        let slots = slots.iter().map(|slot| (B, slot.clone())).collect();
        test.program(ops.to_vec(), List { contracts, slots }).merges()
    };
    let both = if good.address < other.address { [&good, &other] } else { [&other, &good] };
    assert!(fits(&ops, &both, &[Slot::Cash, Slot::Price]));
    assert!(!fits(&ops, &[both[1], both[0]], &[]));
    assert!(!fits(&ops, &[&good, &good], &[]));
    assert!(!fits(&ops, &[], &[Slot::Price, Slot::Cash]));
    assert!(!fits(&ops, &[], &[Slot::Cash, Slot::Cash]));
    assert!(!fits(&ops, &[], &[Slot::Fees]));
    for words in [vec![word(1), word(0)], vec![word(0), word(0)]] {
        assert!(!fits(&ops, &[&Contract { words, ..good.clone() }], &[]));
    }
    assert!(!fits(&ops, &[&Contract { size: 0, ..good.clone() }], &[]));
    assert!(!fits(&ops, &[&Contract { size: MAX_CODE as u32 + 1, ..good.clone() }], &[]));
    assert!(!fits(
        &ops,
        &[&Contract { allowances: vec![([1; 20], [2; 20])], ..good.clone() }],
        &[]
    ));
    for address in [SYSTEM, crate::evm::FEES, crate::evm::RELAY] {
        assert!(!fits(&ops, &[&Contract { address, ..good.clone() }], &[]));
    }
    // Only programs with calls on that chain need any.
    let pay = [Op::Require { chain: B, asset: B, account: me, at_least: 0 }];
    assert!(fits(&pay, &[], &[]));
    assert!(!fits(&pay, &[&good], &[]) && !fits(&pay, &[], &[Slot::Cash]));
    assert!(!fits(&ops, &[&Contract { chain: A, ..good }], &[]));
}

#[test]
fn programs_pay_for_calls() {
    let mut test = Test::new();
    test.chains.states[0].merge_gas_price = 2;
    test.chains.states[1].merge_gas_price = 3;
    let list = test.list(vec![test.contract(test.open, true, &[0, 5])], vec![(B, Slot::Cash)]);
    let ops = vec![anchor(), call(me(1), test.open, 0, add(1))];
    let program = Request { list, ..unsigned(ops, pays(user(1).id(), 10, 100), &[me(1)]) };
    let program = program.sign_rest(&[&user(1)], |_| false).unwrap();
    let kb = u64::from(program.list.contracts[0].size.div_ceil(1024));
    // Balances of the caller and the contract, cash, and two words. The payer needs no list.
    assert_eq!([program.units(A), program.units(B)], [1, 3 + 2 + kb]);
    let states = &test.chains.states;
    assert_eq!(states[0].price(A, &program), Some(10 + 2 * 300_000));
    assert_eq!(states[1].price(B, &program), Some(100 * (5 + kb) + 3 * 300_000));
    assert!(!states[0].ready(A, &program), "it has too little");
}

#[test]
fn joins_have_limits() {
    let mut test = Test::new();
    let me = user(1).id();
    let gas = |test: &mut Test, gas: u64| {
        let data = Data(Bytes::new());
        test.program(
            vec![Op::Call { chain: B, from: me, to: [1; 20], value: 0, gas, data }],
            List::default(),
        )
    };
    let [large, small, tiny] = [JOIN_GAS, JOIN_GAS / 2, 1].map(|x| gas(&mut test, x));
    let too_large = gas(&mut test, JOIN_GAS + 1);
    assert!(large.verify() && !too_large.verify());
    let mut budget = Budget::default();
    assert!(budget.add(&small) && budget.add(&gas(&mut test, JOIN_GAS / 2)));
    assert!(!budget.has_room(&tiny) && !budget.add(&tiny));
    // Neither can a leader or the partner go beyond that.
    let mut both = vec![large, tiny];
    both.sort_by_key(Request::rank);
    let state = &test.chains.states[1];
    assert!(state.clone().join(B, both.clone()).is_none());
    let mut join = state.clone().join(B, vec![both[0].clone()]).unwrap();
    join.programs.push(crate::tx::Program { request: both[1].clone(), last: false });
    assert!(!join.verify(B));

    // Code counts once, words and slots, too.
    let contract = |i: u8, size: usize, words: usize| Contract {
        chain: B,
        address: [i; 20],
        hash: [0; 32],
        size: size as u32,
        ether: false,
        words: (0..words as u64).map(word).collect(),
        allowances: vec![],
    };
    let mut program = |contracts: Vec<Contract>| {
        let data = Data(Bytes::new());
        let op = Op::Call { chain: B, from: me, to: [1; 20], value: 0, gas: 21_000, data };
        test.program(vec![op], List { contracts, slots: vec![] })
    };
    let most = JOIN_CODE / MAX_CODE;
    let full = program((1..=most as u8).map(|i| contract(i, MAX_CODE, 0)).collect());
    let more = program(vec![contract(99, MAX_CODE, 0)]);
    let same = program(vec![contract(1, MAX_CODE, 0)]);
    assert!(full.verify());
    let mut budget = Budget::default();
    assert!(budget.add(&full) && !budget.has_room(&more) && budget.add(&same));
    assert!(!program((0..=most as u8).map(|i| contract(i, MAX_CODE, 0)).collect()).verify());
    // The caller's balance is one of them.
    assert!(program(vec![contract(1, 1, MAX_SLOTS - 1)]).verify());
    assert!(!program(vec![contract(1, 1, MAX_SLOTS)]).verify());
}

#[test]
fn programs_without_calls_have_the_same_limits() {
    // Each uses 64 new balances on chain B, so 256 of them would need four times as many as a join can lock.
    let me = user(1);
    let mut state = State::new([(me.id(), 1000)].into());
    let program = |nonce: u64| {
        let pay = |i: u64| {
            let account = UserId::wallet(word(nonce * 64 + i)[12..].try_into().unwrap());
            Op::Flash { chain: B, account, amount: i }
        };
        Request {
            nonce,
            ..unsigned((0..64).map(pay).chain([anchor()]).take(64).collect(), None, &[])
        }
    };
    let mut budget = Budget::default();
    let fits = (0..256).filter(|nonce| budget.add(&program(*nonce))).count();
    assert_eq!(fits, 63, "each has 64 accounts of its own, and all share the cash");
    let mut programs: Vec<_> = (0..256).map(program).collect();
    programs.sort_by_key(Request::rank);
    assert!(state.join(B, programs).is_none());
}

#[test]
fn chains_with_other_rules_run_no_calls() {
    let mut test = Test::new();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let program = test.program(vec![call(user(1).id(), test.open, 0, add(1))], list);
    merge_with(&mut test.chains.states, &mut test.chains.history, &program, |join| {
        join.version += u8::from(join.contracts.is_empty())
    });
    let outcome = test.chains.history.resolutions[&1].outcomes[&program.id()];
    assert_eq!(outcome.failure, Some(Failure { step: 1, why: Why::Rules }));
}

#[test]
fn programs_do_not_see_what_others_listed() {
    let mut test = Test::new();
    let me = user(1).id();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let good = test.program(vec![call(me, test.open, 0, add(1))], list.clone());
    let again = test.program(vec![call(me, test.open, 0, add(2))], list);
    let lacking = test.program(vec![call(me, test.open, 0, add(4))], List::default());
    let mut programs = vec![good.clone(), again.clone(), lacking.clone()];
    programs.sort_by_key(Request::rank);
    let resolution = resolve_all(&test.chains.states, &programs);
    assert!(resolution.outcomes[&good.id()].ran && resolution.outcomes[&again.id()].ran);
    assert!(!resolution.outcomes[&lacking.id()].ran);
    assert_eq!(
        resolution.words[&(B, test.open, word(0))],
        word(3),
        "they see each other's changes"
    );
    // Nor numbers with names.
    let market = test.contract(MARKET, false, &[]);
    let price = call(me, MARKET, 0, input("price()", &[]));
    let mut programs = [vec![(B, Slot::Price)], vec![]].map(|slots| {
        let list = test.list(vec![market.clone()], slots);
        test.program(vec![price.clone()], list)
    });
    let [good, lacking] = programs.each_ref().map(Request::id);
    programs.sort_by_key(Request::rank);
    let outcomes = resolve_all(&test.chains.states, &programs).outcomes;
    assert!(outcomes[&good].ran && !outcomes[&lacking].ran);
}

/// Runs random code in a merge and as an ordinary transaction, and compares everything that it changed. Then
/// leaves out one thing after the other that it needed.
#[test]
fn random_contracts_do_the_same_as_in_a_transaction() {
    let (mut ran, mut failed, mut left_out) = (0, 0, 0);
    for seed in 0..400 {
        let mut r = StdRng::seed_from_u64(seed);
        let mut test = Test::new();
        let me = me(1);
        let evm = test.chains.states[1].evm.as_mut().unwrap();
        let addresses = [[0x51; 20], [0x52; 20], [0x53; 20]];
        for address in addresses {
            evm.pretend_contract(address, random_code(&mut r, &addresses), r.random_range(0..500));
        }
        let (value, data) = (r.random_range(0..100), r.random::<[u8; 32]>().to_vec());
        let op = call(me, addresses[0], value, data.clone());
        let ops = vec![anchor(), op.clone()];
        let run = |test: &mut Test, list: List| {
            let program = Request { list, ..unsigned(ops.clone(), None, &[me]) };
            let program = program.sign_rest(&[&user(1)], |_| false).unwrap();
            let evm = test.chains.states[1].evm.as_mut().unwrap();
            evm.pretend_agreed(&program, wallet(1).1);
            merge_with(&mut test.chains.states, &mut test.chains.history, &program, |_| {});
            test.chains.history.resolutions[&test.chains.history.height].clone()
        };
        // Finds the list.
        let start = (test.chains.states.clone(), test.chains.history.clone());
        let mut list = List::default();
        let mut lists = vec![];
        let resolution = loop {
            let resolution = run(&mut test, list.clone());
            (test.chains.states, test.chains.history) = start.clone();
            let failure = resolution.outcomes.values().next().unwrap().failure;
            let known = |list: &mut List, account: Address| {
                list.contracts.iter().position(|contract| contract.address == account)
            };
            lists.push(list.clone());
            match failure.map(|failure| failure.why) {
                Some(Why::Account(account)) if addresses.contains(&account) => {
                    match known(&mut list, account) {
                        Some(i) => list.contracts[i].ether = true,
                        None => list.contracts.push(test.contract(account, false, &[])),
                    }
                }
                Some(Why::Word(account, word)) if addresses.contains(&account) => {
                    let i = known(&mut list, account).unwrap();
                    list.contracts[i].words.push(word);
                    list.contracts[i].words.sort();
                }
                _ => break resolution,
            }
            list.contracts.sort_by_key(|contract| contract.address);
            assert!(lists.len() < 100);
        };
        let outcome = *resolution.outcomes.values().next().unwrap();
        // The simulation finds the same.
        let found = simulate_on(&test.chains, &unsigned(ops.clone(), None, &[me]), &[]);
        assert_eq!((found.failure, &found.request.list), (outcome.failure, &list), "seed {seed}");
        // The same as a transaction in the block that joined.
        let mut evm = test.chains.evm().clone();
        let empty = BTreeSet::new();
        let ordinary = Call {
            from: me,
            to: Some(addresses[0]),
            value,
            gas: 300_000,
            data: data.into(),
            access: vec![],
        };
        let site = (1, 0);
        evm.run(Sha256::hash(&[]), &ordinary, 0, (&empty, &BTreeSet::new()), site).unwrap();
        let done = evm.results.last().unwrap().clone();
        match outcome.failure.map(|failure| failure.why) {
            None => {
                ran += 1;
                assert!(done.receipt.ran, "seed {seed}");
                let [called] = resolution.calls.as_slice() else { panic!("one call") };
                assert_eq!(
                    (called.done.receipt.gas, &called.done.logs),
                    (done.receipt.gas, &done.logs)
                );
            }
            Some(Why::Reverted | Why::Halted) => {
                failed += 1;
                assert!(!done.receipt.ran, "seed {seed}");
            }
            other => panic!("seed {seed}: {other:?}"),
        }
        run(&mut test, list.clone());
        test.chains.next(2);
        for address in addresses.into_iter().chain([wallet(1).1, SYSTEM, MARKET]) {
            let (ours, theirs) = (test.chains.evm(), &evm);
            assert_eq!(ours.balance(&address), theirs.balance(&address), "seed {seed}");
            for place in 0..8 {
                let place = word(place);
                assert_eq!(
                    ours.storage(&address, &place),
                    theirs.storage(&address, &place),
                    "seed {seed}"
                );
            }
        }
        // Without any one of these it fails and says so, and changes nothing.
        for i in 0..list.contracts.len() {
            let words = 0..list.contracts[i].words.len();
            for lacks in words.map(Some).chain([None]) {
                (test.chains.states, test.chains.history) = start.clone();
                let mut less = list.clone();
                match lacks {
                    Some(word) => drop(less.contracts[i].words.remove(word)),
                    None if less.contracts[i].ether => less.contracts[i].ether = false,
                    None => drop(less.contracts.remove(i)),
                }
                let resolution = run(&mut test, less);
                let failure = resolution.outcomes.values().next().unwrap().failure.unwrap();
                assert!(
                    matches!(failure.why, Why::Account(_) | Why::Word(..)),
                    "seed {seed}: {failure:?}"
                );
                let before = test.chains.evm().accounts.clone();
                test.chains.next(2);
                let same = |address: &Address| {
                    before.get(address) == test.chains.evm().accounts.get(address)
                };
                assert!(addresses.iter().all(same), "seed {seed}");
                left_out += 1;
            }
        }
    }
    assert!(ran > 100 && failed > 20 && left_out > 400, "{ran} {failed} {left_out}");
}

/// Code without loops that mostly works, and uses few words and the given accounts.
fn random_code(r: &mut StdRng, addresses: &[Address; 3]) -> Bytes {
    let mut code = vec![];
    let push = |code: &mut Vec<u8>, x: u8| code.extend([0x60, x]);
    for _ in 0..r.random_range(1..12) {
        match r.random_range(0..14) {
            0..3 => {
                // A word of storage becomes something that depends on another.
                push(&mut code, r.random_range(0..4));
                code.push(0x54);
                push(&mut code, r.random_range(1..9));
                code.push([0x01, 0x02, 0x03, 0x18][r.random_range(0..4)]);
                push(&mut code, r.random_range(0..4));
                code.push(0x55);
            }
            3 => {
                push(&mut code, r.random_range(0..4));
                code.push(0x35);
                push(&mut code, r.random_range(0..4));
                code.push(0x55);
            }
            4 => {
                // Something about the block or call.
                code.push(
                    [0x30, 0x32, 0x33, 0x34, 0x3a, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x5a]
                        [r.random_range(0..13)],
                );
                push(&mut code, r.random_range(0..4));
                code.push(0x55);
            }
            5 => {
                // Something about an account.
                code.push(0x73);
                code.extend(addresses[r.random_range(0..3)]);
                code.push([0x31, 0x3b, 0x3f][r.random_range(0..3)]);
                push(&mut code, r.random_range(0..4));
                code.push(0x55);
            }
            6..11 => {
                // Calls another contract in some way, with little gas, and stores if that worked.
                let kind = [0xf1, 0xf1, 0xf2, 0xf4, 0xfa][r.random_range(0..5)];
                for x in [32, 0, 32, 0] {
                    push(&mut code, x);
                }
                if kind < 0xf4 {
                    push(&mut code, r.random_range(0..3) * 20);
                }
                code.push(0x73);
                code.extend(addresses[r.random_range(0..3)]);
                code.extend([0x61, r.random_range(0..0xc0), 0]);
                code.push(kind);
                push(&mut code, r.random_range(0..4));
                code.push(0x55);
            }
            11 => {
                push(&mut code, r.random_range(0..4));
                push(&mut code, 32);
                push(&mut code, 0);
                code.push(0xa1);
            }
            12 => {
                // Temporary storage.
                push(&mut code, r.random_range(0..4));
                push(&mut code, 0);
                code.push(0x5d);
            }
            _ if r.random_ratio(1, 3) => {
                push(&mut code, 0);
                push(&mut code, 0);
                code.push([0xfd, 0xf3, 0xfe][r.random_range(0..3)]);
            }
            _ => {}
        }
    }
    code.push(0);
    code.into()
}

/// The program for the zkVM comes to the same result as the validators. With `CHIMERA_ZK_DIR`, this leaves
/// its input there for some merges, to measure how long proofs take.
#[test]
fn a_zkvm_gets_the_same_result() {
    let mut test = Test::new();
    let me = user(1).id();
    let pay = |nonce| {
        let ops = vec![
            Op::Cross { asset: A, to: B, from: me, payee: me, amount: 2 },
            Op::Swap { chain: A, account: me, pays: A, amount: 3, at_least: 0 },
        ];
        Request { nonce, ..unsigned(ops, None, &[]) }
    };
    let sign = |program: Request| program.sign_rest(&[&user(1)], |_| false).unwrap();
    let list = test.list(vec![test.contract(test.open, false, &[0])], vec![]);
    let called = test.program(vec![call(me, test.open, 0, add(7))], list);
    let payments = |count| (0..count).map(|nonce| sign(pay(nonce))).collect::<Vec<_>>();
    let samples = [
        ("pay-1", payments(1)),
        ("pay-8", payments(8)),
        ("pay-32", payments(32)),
        ("call-1", vec![called]),
    ];
    for (name, mut programs) in samples {
        programs.sort_by_key(Request::rank);
        let mut states = test.chains.states.clone();
        let [a, b] =
            [A, B].map(|chain| states[chain as usize].join(chain, programs.clone()).unwrap());
        let (joins, blocks) = ([&a, &b], [(5, 1000), (6, 1001)]);
        let effect = Effect::new(joins, blocks).unwrap();
        assert!(run(joins, blocks).outcomes.values().all(|outcome| outcome.ran), "{name}");
        for asset in 0..2 {
            let sum = |pick: fn(&(u64, u64)) -> u64| -> u64 {
                effect.moves.iter().map(|moves| pick(&moves[asset])).sum()
            };
            assert_eq!(sum(|x| x.0), sum(|x| x.1));
        }
        let input = Effect::input(joins, blocks);
        assert_eq!(Effect::prove(&input), Some(effect.clone()));
        assert_eq!(Effect::prove(&input[1..]), None);
        // A join that locks more than its programs touch is malformed.
        let mut more = a.clone();
        more.locked.push((Slot::Native(UserId::wallet([0xff; 20])), 5));
        more.locked.sort();
        assert_eq!(Effect::new([&more, &b], blocks), None);
        assert_eq!(Effect::new([&b, &a], blocks), None);
        assert_eq!(effect.encode().len(), 160);
        if let Some(dir) = std::env::var_os("CHIMERA_ZK_DIR") {
            let path = std::path::Path::new(&dir);
            std::fs::write(path.join(name), input).unwrap();
            std::fs::write(path.join(format!("{name}.out")), effect.encode()).unwrap();
        }
    }
}
