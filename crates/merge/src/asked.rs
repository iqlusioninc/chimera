//! Tests of merges that contracts and wallets agree to on chain.
use crate::{
    calls::List,
    eth::{
        Origin, Past,
        tests::{Terms, contracts, wallet},
    },
    evm::{Address, BLOCK_GAS, Call, Data, Evm, MARKET, RELAY, SYSTEM, address},
    market::{ALL, Contracts, Slot, genesis},
    merger::{
        History,
        tests::{history, merge},
    },
    state::State,
    tx::{Asset, Block, Fee, MAX_EXPIRY, MAX_TRIES, Op, Request, TRANSIT, User as _, UserId},
};
use bytes::Bytes;
use chimera_lane::keys::PrivateKey;
use commonware_codec::{Decode as _, Encode as _};
use commonware_cryptography::{Signer as _, sha256::Digest};
use commonware_formatting::from_hex;
use revm::primitives::keccak256;
use std::collections::BTreeMap;

const A: Asset = Asset::A;
const B: Asset = Asset::B;
/// What the system contract charges for no callback, at a gas price of 1.
pub(crate) const ASK: u64 = 60_000;

/// `contracts/Buyer.sol`, with the code that creates it.
const BUYER: &str = include_str!("../contracts/Buyer.hex");

pub(crate) fn word(x: u64) -> [u8; 32] {
    UserId::wallet([[0; 12].as_slice(), &x.to_be_bytes()].concat().try_into().unwrap())
        .as_ref()
        .try_into()
        .unwrap()
}

pub(crate) fn input(function: &str, words: &[[u8; 32]]) -> Vec<u8> {
    [&keccak256(function.as_bytes())[..4], words.concat().as_slice()].concat()
}

/// The input for the system contract to agree to this.
pub(crate) fn ask(program: &[u8], gas: u64) -> Vec<u8> {
    let mut data =
        input("request(bytes,uint256)", &[word(64), word(gas), word(program.len() as u64)]);
    data.extend(program);
    data.resize(data.len().next_multiple_of(32) + 4, 0);
    data
}

/// Both chains, where wallets 1 and 2 have 10 million B on chain B, where gas costs 1. Chain A has a pool,
/// and users with keys 1 and 2, who have 1000 A.
pub(crate) struct Chains {
    pub(crate) states: [State; 2],
    pub(crate) history: History,
    nonces: BTreeMap<(Asset, u8), u64>,
}

impl Chains {
    pub(crate) fn new(evm_on_a: bool, bids: [u64; 2]) -> Self {
        let purse: BTreeMap<_, _> =
            [1, 2].map(|seed| (UserId::wallet(wallet(seed).1), 10_000_000)).into();
        let users: BTreeMap<_, _> = [1, 2].map(|seed| (user(seed).id(), 1000)).into();
        let reserves = [1_000_000, 844_000];
        let evm = contracts(1).evm.filter(|_| evm_on_a);
        let on_a = if evm_on_a { purse.clone() } else { BTreeMap::new() };
        let a = Contracts { reserves, evm, min_bid: bids[0], ..Contracts::default() };
        let b = Contracts { min_bid: bids[1], ..contracts(1) };
        let accounts = [users.into_iter().chain(on_a).collect(), purse];
        let mut states = genesis(&accounts, &[a, b]).unwrap();
        states[0].begin(A, 1);
        states[1].begin(B, 1);
        Self { states, history: history(), nonces: BTreeMap::new() }
    }

    pub(crate) fn send(
        &mut self,
        seed: u8,
        to: Option<Address>,
        value: u64,
        data: Vec<u8>,
    ) -> bool {
        self.send_on(B, seed, to, value, data)
    }

    pub(crate) fn send_on(
        &mut self,
        chain: Asset,
        seed: u8,
        to: Option<Address>,
        value: u64,
        data: Vec<u8>,
    ) -> bool {
        let nonce = self.nonces.entry((chain, seed)).or_default();
        let gas = if to.is_some() { 1_000_000 } else { 3_000_000 };
        let terms = Terms { to, value, data, gas, ..Terms::pay(*nonce, [0; 20], 0) };
        let state = &mut self.states[chain as usize];
        assert_eq!(state.ethereum(&terms.sign(&wallet(seed).0)), Ok(()));
        *nonce += 1;
        state.evm.as_ref().unwrap().results.last().unwrap().receipt.ran
    }

    pub(crate) fn ask(&mut self, seed: u8, program: &Request) -> bool {
        self.send(seed, Some(SYSTEM), ASK, ask(&program.program(), 0))
    }

    pub(crate) fn evm(&self) -> &Evm {
        self.states[1].evm.as_ref().unwrap()
    }

    /// Starts the next block of both chains.
    pub(crate) fn next(&mut self, time: u64) {
        for chain in [A, B] {
            let state = &mut self.states[chain as usize];
            assert!(state.settle(chain, &self.history, self.history.height));
            assert!(state.begin(chain, time));
            assert_eq!(State::decode_cfg(state.encode(), &()).unwrap(), *state);
        }
    }

    pub(crate) fn merge(&mut self, program: &Request) -> bool {
        merge(&mut self.states, &mut self.history, program)
    }

    /// What the chain told those who asked, in this block.
    pub(crate) fn told(&self) -> Vec<(Digest, Address, bool, bool)> {
        let done = self.evm().results.iter().filter(|done| done.from == RELAY);
        done.map(|done| {
            assert!(done.receipt.ran);
            let log = done.logs.last().unwrap();
            assert_eq!(log.topics[0], keccak256(b"Settled(bytes32,address,bool,bool)").0);
            let user = log.topics[2][12..].try_into().unwrap();
            (Digest::from(log.topics[1]), user, log.data[31] == 1, log.data[63] == 1)
        })
        .collect()
    }

    pub(crate) fn is_locked(&self, kind: u64, user: Address) -> bool {
        let words = [word(kind), UserId::wallet(user).as_ref().try_into().unwrap()];
        let data = input("isLocked(uint256,address)", &words).into();
        let from = UserId::wallet([0; 20]);
        let call = Call { from, to: Some(SYSTEM), value: 0, gas: 100_000, data, access: vec![] };
        self.evm().view(&call, 1, 1).unwrap().1[31] == 1
    }

    pub(crate) fn total(&self, asset: Asset) -> u128 {
        [A, B].map(|chain| self.states[chain as usize].holdings(chain, asset)).iter().sum()
    }
}

pub(crate) fn user(seed: u64) -> PrivateKey {
    PrivateKey::from_seed(seed)
}

pub(crate) fn me(seed: u8) -> UserId {
    UserId::wallet(wallet(seed).1)
}

pub(crate) fn unsigned(ops: Vec<Op>, fee: Option<Fee>, asked: &[UserId]) -> Request {
    let mut asked = asked.to_vec();
    asked.sort();
    Request {
        ops,
        nonce: 0,
        fee,
        expires: 1000,
        asked,
        list: List::default(),
        fills: vec![],
        signatures: vec![],
    }
}

/// Buys A for this much B, over the transit account.
pub(crate) fn buy(who: UserId, amount: u64) -> Vec<Op> {
    vec![
        Op::Cross { asset: B, to: A, from: who, payee: TRANSIT, amount },
        Op::Swap { chain: A, account: TRANSIT, pays: B, amount: ALL, at_least: 1 },
        Op::Cross { asset: A, to: B, from: TRANSIT, payee: who, amount: ALL },
    ]
}

pub(crate) fn pays(payer: UserId, bid_a: u64, bid_b: u64) -> Option<Fee> {
    Some(Fee { payer, bid_a, bid_b })
}

#[test]
fn a_wallet_trades_on_a_chain_where_it_has_nothing() {
    let mut chains = Chains::new(false, [0, 5]);
    let totals = [A, B].map(|asset| chains.total(asset));
    let program = unsigned(buy(me(1), 1000), pays(me(1), 0, 5), &[me(1)]);
    assert_eq!(Request::parse_program(&program.program()), Some(program.clone()));
    assert!(!chains.states[1].accepts(B, &program), "it did not agree yet");
    assert!(chains.ask(1, &program));
    assert!(chains.evm().requests().eq([program.clone()]));
    assert!(!chains.ask(1, &program), "once is enough");
    assert!(chains.states[1].accepts(B, &program) && chains.states[0].accepts(A, &program));

    let before = chains.states[1].balance(&me(1));
    chains.next(2);
    assert!(chains.told().is_empty());
    let mine = wallet(1).1;
    assert!(!chains.is_locked(0, mine));
    assert!(chains.merge(&program));
    assert!(chains.is_locked(0, mine) && chains.is_locked(1, mine) && chains.is_locked(8, [0; 20]));
    assert!(!chains.is_locked(5, mine) && !chains.is_locked(0, wallet(2).1));
    chains.next(3);
    assert!(![0, 1].map(|kind| chains.is_locked(kind, mine)).contains(&true));
    assert_eq!(chains.told(), [(program.id(), mine, true, false)]);
    // Three numbers of chain B, and as much A as the pool pays for 1000 B.
    assert_eq!(chains.states[1].balance(&me(1)), before - 1000 - 3 * 5);
    assert_eq!(chains.states[1].get(&Slot::Bridged(me(1))), 1179);
    for state in &chains.states {
        let left = [Slot::Native(TRANSIT), Slot::Bridged(TRANSIT)].map(|slot| state.get(&slot));
        assert_eq!(left, [0; 2]);
    }
    assert_eq!([A, B].map(|asset| chains.total(asset)), totals);
    chains.next(4);
    assert!(chains.told().is_empty(), "once");
}

#[test]
fn a_contract_trades_and_hears_of_the_result() {
    let mut chains = Chains::new(false, [0, 5]);
    let create = from_hex(BUYER.trim()).unwrap();
    assert!(chains.send(1, None, 0, create));
    let buyer = chains.evm().results.last().unwrap().receipt.created.unwrap();
    let order =
        |amount, least| input("buy(uint64,uint64,uint64)", &[word(amount), word(least), word(5)]);
    let fee = ASK + 200_000;
    assert!(!chains.send(1, Some(buyer), 1000 + 15 + fee - 1, order(1000, 1179)), "too little");
    let mut time = 1;
    for (least, ran) in [(1179, true), (1_000_000, false)] {
        assert!(chains.send(1, Some(buyer), 1000 + 15 + fee, order(1000, least)));
        assert!(!chains.send(2, Some(buyer), 1000 + 15 + fee, order(1000, least)), "one by one");
        let program = chains.evm().requests().last().unwrap();
        assert!(program.signers().is_empty() && program.asked == [UserId::wallet(buyer)]);
        time += 1;
        chains.next(time);
        let before = chains.states[1].balance(&me(1));
        assert!(chains.merge(&program));
        time += 1;
        chains.next(time);
        assert_eq!(chains.told(), [(program.id(), buyer, ran, true)]);
        let refund = if ran { 0 } else { 1000 };
        assert_eq!(chains.states[1].balance(&me(1)) - before, refund);
        assert_eq!(chains.states[1].get(&Slot::Bridged(me(1))), 1179, "from the first order");
        assert_eq!(chains.evm().balance(&buyer), 0);
    }
    // Nobody else can tell it anything.
    let lie = input("onSettled(bytes32,bool)", &[[0; 32], word(1)]);
    assert!(!chains.send(1, Some(buyer), 0, lie));
    let lie = input("settle(bytes32,address,bool)", &[[0; 32], word(1), word(1)]);
    assert!(!chains.send(1, Some(SYSTEM), 0, lie));
}

#[test]
fn nobody_agrees_for_others() {
    let mut chains = Chains::new(true, [0, 0]);
    let everything =
        |from: UserId, to: UserId, chain| Op::Move { chain, asset: chain, from, to, amount: 9 };
    let theft = |victim: UserId, chain: Asset| {
        let ops = vec![everything(victim, me(1), chain), everything(me(1), TRANSIT, chain.other())];
        unsigned(ops, None, &[victim, me(1)])
    };
    // The other wallet did not agree, whatever the first one says.
    let program = theft(me(2), B);
    assert!(chains.ask(1, &program) && !chains.states[1].accepts(B, &program));
    // Chain A cannot tell about accounts on chain B, but chain B does not join.
    let program = theft(me(2), B);
    assert!(chains.states[1].clone().join(B, vec![program]).is_none());
    // Neither does agreeing on one chain help on the other, even for the same address.
    let program = unsigned(
        buy(me(1), 5).into_iter().chain([everything(me(1), me(1), A)]).collect(),
        None,
        &[me(1)],
    );
    assert!(chains.ask(1, &program));
    assert!(chains.states[1].accepts(B, &program) && !chains.states[0].accepts(A, &program));
    // Users with keys on a chain that has no EVM, or did not ask there.
    for evm in [false, true] {
        let mut chains = Chains::new(evm, [0, 0]);
        let program = theft(user(1).id(), A);
        chains.ask(1, &program);
        assert!(!chains.states[0].accepts(A, &program));
        // Nor can chain B make up a payer.
        let program = unsigned(buy(me(1), 5), pays(user(1).id(), 1, 0), &[me(1), user(1).id()]);
        assert!(chains.ask(1, &program));
        assert!(chains.states[1].accepts(B, &program) && !chains.states[0].accepts(A, &program));
        // Not even for a new key of someone else.
        let mut signed = unsigned(
            [buy(me(1), 5), vec![everything(user(2).id(), user(2).id(), A)]].concat(),
            pays(user(1).id(), 0, 0),
            &[me(1), user(1).id()],
        );
        signed = signed.sign_rest(&[&user(2)], |_| false).unwrap();
        assert!(chains.states[0].accepts(A, &signed), "costs nothing");
        chains.states[0].key_fee = 1;
        assert!(!chains.states[0].accepts(A, &signed), "now it does");
    }
}

#[test]
fn others_can_sign_and_pay() {
    let mut chains = Chains::new(false, [3, 5]);
    let sponsor = user(1);
    let ops = [
        buy(me(1), 1000),
        // For the trouble.
        vec![Op::Require { chain: A, asset: A, account: sponsor.id(), at_least: 1 }],
    ]
    .concat();
    let program = unsigned(ops.clone(), pays(sponsor.id(), 3, 0), &[me(1)]);
    assert!(chains.ask(1, &program));
    assert!(!chains.states[1].accepts(B, &program), "the sponsor has to sign");
    let signed = program.clone().sign_rest(&[&sponsor], |_| false).unwrap();
    assert_eq!(signed.id(), program.id());
    assert!([A, B].iter().all(|chain| chains.states[*chain as usize].accepts(*chain, &signed)));
    // Who agrees where is part of what they sign. Else others could make the payer pay for nothing.
    for asked in [vec![], vec![me(1), me(2)], vec![me(1), sponsor.id()], vec![me(1), me(1)]] {
        let other = Request { asked, ..signed.clone() };
        assert_ne!(other.id(), signed.id());
        assert!(!chains.states[0].accepts(A, &other) && !chains.states[1].accepts(B, &other));
    }
    // Nobody is named twice, even if everyone signs that.
    // Neither is anyone whom it is not about.
    for asked in [vec![me(1), me(1)], vec![UserId::wallet([0; 20]), me(1)]] {
        let other = Request { asked, ..program.clone() };
        let other = other.sign_rest(&[&sponsor], |_| false).unwrap();
        assert!(!other.verify_with(chains.states[0].keys()));
    }
    assert!(program.sign_rest(&[&user(2)], |_| false).is_none());
}

#[test]
fn only_the_system_contract_says_who_agreed() {
    let mut chains = Chains::new(false, [0, 0]);
    // Reports an event with the first three words as topics, and the rest as data.
    let mut create = vec![0x60, 21, 0x80, 0x60, 0x09, 0x5f, 0x39, 0x5f, 0xf3];
    create.extend([0x60, 0x60, 0x36, 0x03, 0x80, 0x60, 0x60, 0x5f, 0x37, 0x60, 0x40, 0x35]);
    create.extend([0x60, 0x20, 0x35, 0x5f, 0x35, 0x83, 0x5f, 0xa3, 0x00]);
    assert!(chains.send(1, None, 0, create));
    let forger = chains.evm().results.last().unwrap().receipt.created.unwrap();
    let program = unsigned(buy(me(2), 5), None, &[me(2)]);
    assert!(chains.ask(2, &program));
    let real = chains.evm().results.last().unwrap().logs[0].clone();
    // The same event about another program, from the wrong contract.
    let program = Request { nonce: 1, ..program };
    let encoded = program.program();
    let mut data =
        [real.topics[0], program.id().as_ref().try_into().unwrap(), real.topics[2]].concat();
    data.extend([word(0), word(64), word(encoded.len() as u64)].concat());
    data.extend(encoded);
    data.resize(data.len().next_multiple_of(32), 0);
    assert!(chains.send(1, Some(forger), 0, data));
    let forged = &chains.evm().results.last().unwrap().logs[0];
    assert_eq!((forged.topics[0], forged.topics[2]), (real.topics[0], real.topics[2]));
    assert_eq!(forged.data.len(), real.data.len());
    assert!(!chains.states[1].accepts(B, &program));
    assert_eq!(chains.evm().requests().count(), 1);
}

#[test]
fn programs_on_one_chain_need_signatures() {
    let mut chains = Chains::new(false, [0, 0]);
    let (from, to) = (me(2), me(1));
    let theft = Op::Move { chain: B, asset: B, from, to, amount: 1 };
    let program = unsigned(vec![theft], None, &[me(1), me(2)]);
    assert!(chains.ask(1, &program) && chains.ask(2, &program));
    assert!(!chains.states[1].call(B, &program), "nobody checks who agreed there");
}

#[test]
fn whoever_only_pays_can_agree_too() {
    let chains = Chains::new(false, [0, 5]);
    let cross = Op::Cross { asset: A, to: B, from: user(1).id(), payee: TRANSIT, amount: 1 };
    let ops = |payer, bid_b| unsigned(vec![cross.clone()], pays(payer, 0, bid_b), &[me(1)]);
    assert!(
        chains.states[1].asks_for(B, &ops(me(1), 5))
            && !chains.states[0].asks_for(A, &ops(me(1), 5))
    );
    assert!(!chains.states[1].asks_for(B, &ops(user(1).id(), 5)), "about nobody here");
}

#[test]
fn nobody_hears_before_an_open_join_is_settled() {
    let mut chains = Chains::new(false, [0, 0]);
    let program = unsigned(buy(me(1), 5), None, &[me(1)]);
    assert!(chains.ask(1, &program));
    let mut open = chains.states[1].clone();
    assert!(open.join(B, vec![program.clone()]).is_some());
    // It expired, but the join before that still counts.
    assert!(open.begin(B, 1001) && open.evm.as_ref().unwrap().results.is_empty());
    assert!(chains.merge(&program));
    chains.next(1001);
    assert_eq!(chains.told(), [(program.id(), wallet(1).1, true, false)]);
}

#[test]
fn transit_has_to_be_left_as_it_was() {
    let mut chains = Chains::new(false, [0, 0]);
    let cross = |payee, amount| Op::Cross { asset: B, to: A, from: me(1), payee, amount };
    let back = |amount| Op::Cross { asset: B, to: B, from: TRANSIT, payee: me(1), amount };
    // Somebody sent ether there, which is stuck.
    assert!(chains.send(2, Some(address(&TRANSIT)), 50, vec![]));
    let own = |amount| Op::Move { chain: B, asset: B, from: TRANSIT, to: me(1), amount };
    let cases = [
        (vec![cross(TRANSIT, 10), back(10)], true),
        (vec![cross(TRANSIT, 10), back(ALL)], true),
        (vec![cross(TRANSIT, 10)], false),
        (vec![cross(TRANSIT, 10), back(9)], false),
        (vec![cross(TRANSIT, 10), back(10), own(1)], false),
        (vec![cross(TRANSIT, 10), back(10), own(ALL)], true),
        // It is an ordinary number for everyone else.
        (vec![cross(TRANSIT, ALL), back(ALL)], false),
        (
            vec![
                cross(TRANSIT, 9),
                Op::Borrow { chain: A, account: TRANSIT, amount: 0, collateral: 0 },
                back(ALL),
            ],
            true,
        ),
    ];
    for (time, (ops, works)) in (2..).zip(cases) {
        let before = chains.states[1].balance(&me(1));
        let program = Request { nonce: time, ..unsigned(ops, None, &[me(1)]) };
        assert!(chains.ask(1, &program));
        assert!(chains.merge(&program));
        chains.next(time);
        assert_eq!(chains.told()[0].2, works, "{:?}", program.ops);
        let paid = chains.evm().results.len(); // Only the callback is in this block.
        assert_eq!(paid, 1);
        assert!(before > chains.states[1].balance(&me(1)));
        assert_eq!(chains.states[1].balance(&TRANSIT), 50);
    }
    // Nobody can act as it, or pay it for nothing.
    let to = Some(MARKET);
    let act =
        Op::Evm { chain: B, from: TRANSIT, to, value: 0, gas: 50_000, data: Data(Bytes::new()) };
    let request = unsigned(vec![act], None, &[]);
    assert_eq!(request.owners(), [TRANSIT]);
    assert!(!chains.states[1].call(B, &request));
    let pay = crate::tx::Transfer::sign(&user(1), A, &TRANSIT, 1, 0);
    assert!(!chains.states[0].transfer(A, &pay));
}

#[test]
fn everyone_hears_even_if_nothing_happens() {
    let mut chains = Chains::new(false, [0, 0]);
    let good = unsigned(buy(me(1), 5), None, &[me(1)]);
    let refused = [
        Request { expires: 0, ..good.clone() },
        Request { expires: MAX_EXPIRY + 9, ..good.clone() },
        Request { ops: vec![good.ops[1].clone()], asked: vec![], ..good.clone() },
        // Runs on one chain.
        unsigned(
            vec![Op::Require { chain: B, asset: B, account: me(1), at_least: 1 }],
            None,
            &[me(1)],
        ),
        // About nobody who asks.
        unsigned(buy(me(2), 5), None, &[me(2)]),
        Request { asked: vec![], ..good.clone() },
    ];
    for program in &refused {
        assert!(chains.ask(1, program));
        assert!(!chains.states[1].accepts(B, program));
    }
    assert!(chains.send(1, Some(SYSTEM), ASK, ask(b"nonsense", 0)));
    assert!(chains.ask(1, &good));
    assert!(!chains.send(1, Some(SYSTEM), ASK + 1, ask(b"other", 0)), "the exact price");
    assert!(!chains.send(1, Some(SYSTEM), 2_000_000 + ASK, ask(b"other", 2_000_000)), "too much");
    chains.next(2);
    let told = chains.told();
    assert_eq!(told.len(), refused.len() + 1);
    assert!(told.iter().all(|(id, _, ran, _)| !ran && *id != good.id()));

    // Nobody joins this one until it expires.
    chains.next(1000);
    assert!(chains.told().is_empty());
    chains.next(1001);
    assert_eq!(chains.told(), [(good.id(), wallet(1).1, false, false)]);

    // And this one never gets an answer from chain A.
    let ops =
        [buy(me(1), 5), vec![Op::Require { chain: A, asset: A, account: me(2), at_least: 0 }]];
    let lonely = Request { expires: 5000, ..unsigned(ops.concat(), None, &[me(1), me(2)]) };
    assert!(chains.ask(1, &lonely));
    for i in 1..=MAX_TRIES as u64 {
        assert!(chains.told().is_empty() || i == 1);
        assert!(chains.merge(&lonely));
        chains.next(1001 + i);
    }
    assert_eq!(chains.told(), [(lonely.id(), wallet(1).1, false, false)]);
}

#[test]
fn callbacks_leave_room_for_others() {
    let mut chains = Chains::new(false, [0, 0]);
    // It burns all the gas that it gets, which harms nobody else.
    let burner = vec![0x64, 0x5b, 0x5f, 0x56, 0x00, 0x00, 0x5f, 0x52, 0x60, 0x03, 0x60, 0x1b, 0xf3];
    assert!(chains.send(1, None, 0, burner));
    let burner = chains.evm().results.last().unwrap().receipt.created.unwrap();
    assert!(chains.evm().code(&burner).is_some());
    const EACH: u64 = 1_000_000;
    let ids: Vec<_> = (0..9u64)
        .map(|nonce| {
            let program = Request { nonce, ..unsigned(buy(UserId::wallet(burner), 5), None, &[]) };
            program.id()
        })
        .collect();
    // As if the contract had asked for them.
    for id in &ids {
        let asked = crate::evm::Asked { gas: EACH, expires: 0, ran: None };
        let state = chains.states[1].evm.as_mut().unwrap();
        state.asked.insert((*id, burner), asked);
        state.pretend_asked(id, burner, EACH);
    }
    let mut left = ids.len();
    while left > 0 {
        chains.next(2);
        let told = chains.told();
        assert!(told.len() == 4.min(left) && told.iter().all(|x| !x.2 && !x.3), "{told:?}");
        assert!(chains.evm().gas <= BLOCK_GAS / 2);
        assert!(chains.evm().results.iter().all(|done| done.receipt.gas > EACH));
        left -= told.len();
    }
}

#[test]
fn blocks_show_what_the_chain_told() {
    let mut chains = Chains::new(false, [0, 0]);
    assert!(chains.send(1, Some(SYSTEM), ASK, ask(b"nonsense", 0)));
    chains.next(2);
    let block = Block {
        chain: B,
        parent: Digest::from([0; 32]),
        height: 1,
        time: 2,
        lane_height: 0,
        lane_tip: Digest::from([0; 32]),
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
    past.add(&block, &chains.states[1]);
    let found = past.block(1).unwrap();
    let [(Origin::Chain(call), done)] = found.transactions.as_slice() else { panic!("one") };
    assert_eq!((call.to, done.from), (Some(SYSTEM), RELAY));
    assert_eq!(call.data[..4], keccak256(b"settle(bytes32,address,bool)")[..4]);
    assert!(past.transaction(&done.id).is_some());
}
