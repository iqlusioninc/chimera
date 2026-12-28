//! Tests of programs that use accounts on the other chain, and results of earlier steps.
use crate::{
    asked::{Chains, ask, input, me, pays, unsigned, user, word},
    calls::{Contract, Failure, JOIN_GAS, List, Why},
    eth::tests::wallet,
    evm::{Address, Data, MARKET, SYSTEM, address},
    market::{self, ALL, Slot},
    simulate::{Found, Need, Simulation, simulate},
    tx::{Asset, Fill, Op, Part, Request, TRANSIT, UserId, View},
};
use bytes::Bytes;
use commonware_codec::{Decode as _, Encode as _};
use commonware_formatting::from_hex;
use revm::primitives::keccak256;
use std::{collections::BTreeSet, convert::Infallible};

const A: Asset = Asset::A;
const B: Asset = Asset::B;

const POOL: &str = include_str!("../contracts/Pool.hex");
const VAULT: &str = include_str!("../contracts/Vault.hex");
const PROBE: &str = include_str!("../contracts/Probe.hex");

fn who(address: Address) -> [u8; 32] {
    UserId::wallet(address).as_ref().try_into().unwrap()
}

fn fill(step: u8, part: Part, from: u8) -> Fill {
    Fill { step, part, from, word: 0 }
}

/// Input for a function that takes only bytes.
fn bytes_input(function: &str, bytes: &[u8]) -> Vec<u8> {
    let mut data = input(function, &[word(32), word(bytes.len() as u64)]);
    data.extend(bytes);
    data.resize((data.len() - 4).next_multiple_of(32) + 4, 0);
    data
}

/// Both chains have an EVM. Chain A has a vault with 1000 A, and chain B a pool with 1 million of both.
struct Test {
    chains: Chains,
    vault: Address,
    pool: Address,
}

impl Test {
    fn new(least: u64) -> Self {
        let mut chains = Chains::new(true, [0, 0]);
        let mut create = |chain, seed, value, code: &str, argument: [u8; 32]| {
            let code = [from_hex(code.trim()).unwrap(), argument.to_vec()].concat();
            assert!(chains.send_on(chain, seed, None, value, code));
            let evm = chains.states[chain as usize].evm.as_ref().unwrap();
            evm.results.last().unwrap().receipt.created.unwrap()
        };
        let vault = create(A, 1, 1000, VAULT, word(least));
        let pool = create(B, 2, 1_000_000, POOL, who(MARKET));
        Self { chains, vault, pool }
    }

    /// The vault's account on chain B.
    fn guest(&self) -> UserId {
        UserId::wallet(self.vault).guest(A)
    }

    /// The example of the design: sells 1000 A in the pool, and tells the vault what that brought.
    fn sale(&self) -> Request {
        let (vault, guest) = (UserId::wallet(self.vault), self.guest());
        let call = |chain, from, to, data: Vec<u8>| Op::Call {
            chain,
            from,
            to,
            value: 0,
            gas: 200_000,
            data: Data(data.into()),
        };
        let approve = input("approve(address,uint256)", &[who(self.pool), word(1000)]);
        let ops = vec![
            Op::Cross { asset: A, to: B, from: vault, payee: guest, amount: 1000 },
            call(B, guest, MARKET, approve),
            call(B, guest, self.pool, input("sell(uint256,uint256)", &[word(1000), word(1)])),
            Op::Cross { asset: B, to: A, from: guest, payee: vault, amount: 0 },
            call(A, vault, self.vault, input("sold(uint256)", &[[0; 32]])),
        ];
        let fills = vec![fill(3, Part::Amount, 2), fill(4, Part::Input(4), 2)];
        Request { fills, ..unsigned(ops, None, &[vault]) }
    }

    fn simulate(&self, request: &Request, auto: &[usize]) -> Simulation {
        simulate_on(&self.chains, request, auto)
    }

    fn ask(&mut self, program: &Request) -> bool {
        let data = bytes_input("ask(bytes)", &program.program());
        self.chains.send_on(A, 1, Some(self.vault), 60_000, data)
    }

    fn earned(&self) -> [u8; 32] {
        self.chains.states[0].evm.as_ref().unwrap().storage(&self.vault, &word(0))
    }

    fn accepts(&self, request: &Request) -> [bool; 2] {
        [A, B].map(|chain| self.chains.states[chain as usize].accepts(chain, request))
    }
}

pub(crate) fn simulate_on(chains: &Chains, request: &Request, auto: &[usize]) -> Simulation {
    let auto: BTreeSet<_> = auto.iter().copied().collect();
    let users = [user(1).id(), user(2).id(), me(1), me(2)];
    let ask = |chain: Asset, need: &Need| {
        assert_eq!(Need::decode_cfg(need.encode(), &()).unwrap(), *need);
        let found = chains.states[chain as usize].find(need);
        assert_eq!(Found::decode_cfg(found.encode(), &()).unwrap(), found);
        Ok::<_, Infallible>(found)
    };
    simulate(request.clone(), &auto, &users, ask).unwrap()
}

use crate::tx::User as _;

#[test]
fn a_contract_sells_in_a_pool_on_the_other_chain() {
    let mut test = Test::new(900);
    let totals = [A, B].map(|asset| test.chains.total(asset));
    let found = test.simulate(&test.sale(), &[1, 2, 4]);
    assert_eq!((found.failure, found.closed.len()), (None, 0));
    let paid = 1_000_000 * 1000 / 1_001_000;
    assert_eq!(found.results[2][..], word(paid));
    assert_eq!(found.results[3][..], word(paid));
    let program = found.request;
    for (step, call) in program.calls() {
        assert!(call.gas >= found.gas[&step] && call.gas < 200_000, "{}", call.gas);
    }
    assert_eq!(Request::decode_cfg(program.encode(), &()).unwrap(), program);
    assert_eq!(program.owners(), [UserId::wallet(test.vault)]);
    assert!(program.verify(), "nobody has to sign");

    assert_eq!(test.accepts(&program), [false, true], "only its own chain knows if it agreed");
    assert!(test.ask(&program));
    assert_eq!(test.accepts(&program), [true, true]);
    let asked = test.chains.states[0].evm.as_ref().unwrap().requests().last().unwrap();
    assert_eq!(asked, program);
    assert!(test.chains.merge(&program));
    test.chains.next(2);

    assert_eq!(test.earned(), word(paid));
    let [a, b] = &test.chains.states;
    let vault = UserId::wallet(test.vault);
    assert_eq!([a.balance(&vault), a.get(&Slot::Bridged(vault))], [0, paid]);
    assert_eq!([b.balance(&test.guest()), b.get(&Slot::Bridged(test.guest()))], [0, 0]);
    assert_eq!(b.get(&Slot::Bridged(UserId::wallet(test.pool))), 1000);
    assert_eq!([A, B].map(|asset| test.chains.total(asset)), totals);
    // The pool saw the vault's account as the seller, and each chain shows its own calls.
    let logs = &b.evm.as_ref().unwrap().results[1].logs;
    assert_eq!(logs.last().unwrap().topics[1], who(address(&test.guest())));
    let shown = |chain: usize| test.chains.states[chain].evm.as_ref().unwrap().merged.clone();
    let [Op::Call { data, .. }] = &shown(0)[..] else { panic!("one call") };
    assert_eq!(data.0[4..], word(paid), "with the number that replaced it");
    assert_eq!(shown(1).len(), 2);
}

#[test]
fn a_contract_can_refuse_the_result() {
    let mut test = Test::new(1000);
    let found = test.simulate(&test.sale(), &[]);
    assert_eq!(found.failure, Some(Failure { step: 4, why: Why::Reverted }));
    let before = [0, 1].map(|i: usize| test.chains.states[i].evm.clone().unwrap().accounts);
    test.chains.states[0].evm.as_mut().unwrap().pretend_agreed(&found.request, test.vault);
    assert!(test.chains.merge(&found.request));
    test.chains.next(2);
    for (state, before) in test.chains.states.iter().zip(before) {
        for (address, account) in before.iter().filter(|(address, _)| **address != SYSTEM) {
            assert_eq!(&state.evm.as_ref().unwrap().accounts[address], account);
        }
    }
}

#[test]
fn only_the_owner_of_an_account_abroad_can_use_it() {
    let mut test = Test::new(0);
    let (victim, thief) = (me(1), me(2));
    // The same address on chain B, or asking there, does not count.
    let steal = |account: UserId, asked: &[UserId]| {
        let ops = vec![
            Op::Require { chain: A, asset: A, account: TRANSIT, at_least: 0 },
            Op::Move { chain: B, asset: B, from: account, to: account, amount: 0 },
        ];
        unsigned(ops, None, asked)
    };
    let abroad = victim.guest(A);
    assert_ne!(abroad, victim.guest(B));
    let program = steal(abroad, &[victim]);
    assert!(program.verify());
    assert_eq!(program.owned(), [(A, victim)].into());
    assert!(test.chains.send_on(B, 1, Some(SYSTEM), 60_000, ask(&program.program(), 0)));
    assert!(test.chains.send_on(A, 2, Some(SYSTEM), 60_000, ask(&program.program(), 0)));
    assert_eq!(test.accepts(&program), [false, true]);
    assert!(test.chains.states[0].clone().join(A, vec![program.clone()]).is_none());
    assert!(test.chains.send_on(A, 1, Some(SYSTEM), 60_000, ask(&program.program(), 0)));
    assert_eq!(test.accepts(&program), [true, true]);
    // Others cannot agree for it.
    let program = steal(abroad, &[thief]);
    assert!(!program.verify());
    assert_eq!(steal(abroad, &[]).signers(), [abroad], "nobody can sign for it");
    // The account of a user of chain B is on chain A.
    assert!(!steal(victim.guest(B), &[victim]).verify());
    // It cannot pay for programs, since neither chain could tell who agreed to that.
    let pays = Request { fee: pays(abroad, 0, 0), ..steal(abroad, &[victim]) };
    assert_eq!(pays.signers(), [abroad]);
    // Agreeing for both accounts needs both chains.
    let both = Request {
        ops: vec![
            Op::Move { chain: A, asset: A, from: victim, to: victim, amount: 0 },
            Op::Move { chain: B, asset: B, from: victim, to: abroad, amount: 0 },
        ],
        ..program
    };
    let both = Request { asked: vec![victim], ..both };
    assert_eq!(both.owned(), [(A, victim), (B, victim)].into());
}

#[test]
fn listed_contracts_need_not_agree_to_each_use_of_their_tokens() {
    let test = Test::new(0);
    let program = test.simulate(&test.sale(), &[]).request;
    let pool = UserId::wallet(test.pool);
    assert!(program.list.slots.contains(&(B, Slot::Bridged(pool))));
    let change = |change: &dyn Fn(&mut Contract)| {
        let mut program = program.clone();
        let mut contracts = program.list.contracts.iter_mut();
        change(contracts.find(|contract| contract.address == test.pool).unwrap());
        program
    };
    // A simulation lists its ether even if a call only looks at its tokens.
    let data = Data(input("balanceOf(address)", &[who(test.pool)]).into());
    let ops = vec![
        Op::Require { chain: A, asset: A, account: TRANSIT, at_least: 0 },
        Op::Call { chain: B, from: me(1), to: MARKET, value: 0, gas: 99_999, data },
    ];
    let looks = test.simulate(&unsigned(ops, None, &[me(1)]), &[]);
    assert_eq!(looks.failure, None);
    let listed = looks.request.list.contracts.iter().map(|c| (c.address, c.ether));
    assert_eq!(listed.collect::<BTreeSet<_>>(), [(test.pool, true), (MARKET, false)].into());
    assert!(looks.request.verify());
    // Without its ether on the list, it would have to agree like a user.
    assert_eq!(change(&|pool| pool.ether = false).signers(), [pool]);
    // Neither does the list help with steps that use its accounts directly, or on the other chain.
    for (chain, asset) in [(B, A), (B, B), (A, A)] {
        let mut theft = program.clone();
        theft.ops.push(Op::Move { chain, asset, from: pool, to: pool, amount: 1 });
        assert_eq!(theft.signers(), [pool]);
    }
    let mut elsewhere = program.clone();
    elsewhere.list.slots.insert(0, (A, Slot::Bridged(pool)));
    assert_eq!(elsewhere.signers(), [pool]);
    // And its chain checks that it opted in.
    assert!(test.chains.states[1].ready(B, &program));
    let mut closed = test.chains.states[1].clone();
    let evm = closed.evm.as_mut().unwrap();
    let opened = evm.accounts.get_mut(&SYSTEM).unwrap();
    opened.storage.clear();
    assert!(!closed.ready(B, &program));
    let found = simulate(program, &BTreeSet::new(), &[], |chain, need| {
        let state = if chain == A { &test.chains.states[0] } else { &closed };
        Ok::<_, Infallible>(state.find(need))
    });
    let found = found.unwrap();
    assert_eq!((found.failure, found.closed), (None, [(B, test.pool)].into()));
}

/// Runs steps on numbers alone.
fn run(ops: Vec<Op>, fills: Vec<Fill>, view: &View) -> Result<(View, Vec<Bytes>), Failure> {
    market::execute(&ops, &fills, view.clone(), None)
}

#[test]
fn steps_use_the_results_of_earlier_ones() {
    let (x, y) = (me(1), me(2));
    let mut view: View = [
        ((A, Slot::Native(x)), 500),
        ((A, Slot::Native(y)), 0),
        ((A, Slot::Abroad), 50),
        ((A, Slot::Cash), 1000),
        ((A, Slot::Price), 1_000_000),
    ]
    .into();
    for user in [x, y] {
        let slots = [Slot::Bridged(user), Slot::Collateral(user), Slot::Debt(user)];
        view.extend(slots.map(|slot| ((A, slot), 0)));
    }
    let has = |at_least| Op::Require { chain: A, asset: A, account: x, at_least };
    let pay = |amount| Op::Move { chain: A, asset: A, from: x, to: y, amount };
    let filled = |op: Op, fills: Vec<Fill>, view: &View| {
        let (after, results) = run(vec![has(1), op.clone()], fills, view)?;
        // The same as with the number itself.
        Ok::<_, Failure>((after, results[1].clone()))
    };
    let first = || vec![fill(1, Part::Amount, 0)];
    assert_eq!(filled(pay(0), first(), &view).unwrap(), filled(pay(500), vec![], &view).unwrap());
    assert_eq!(filled(pay(0), first(), &view).unwrap().1[..], word(500), "all that it has");
    assert!(filled(has(0), first(), &view).is_ok());
    let borrow = |amount, collateral| Op::Borrow { chain: A, account: x, amount, collateral };
    let other = vec![fill(1, Part::Other, 0)];
    let (loan, result) = filled(borrow(375, 0), other.clone(), &view).unwrap();
    assert_eq!((loan[&(A, Slot::Collateral(x))], &result[..]), (500, &word(375)[..]));
    assert!(filled(borrow(376, 0), other, &view).is_err());
    let steps = vec![
        borrow(100, 500),
        Op::Repay { chain: A, account: x, amount: 0, collateral: 0 },
        Op::Flash { chain: A, account: x, amount: 0 },
    ];
    let fills = vec![fill(1, Part::Amount, 0), fill(1, Part::Other, 0), fill(2, Part::Amount, 1)];
    let (after, _) = run(steps, fills, &view).unwrap();
    assert_eq!([Slot::Debt(x), Slot::Collateral(x)].map(|s| after[&(A, s)]), [0, 400]);

    // The first of two numbers, or what someone gets.
    let mut poor = view.clone();
    let numbers = [(Slot::Price, 500_000), (Slot::Collateral(x), 500), (Slot::Debt(x), 375)];
    poor.extend(numbers.map(|(slot, number)| ((A, slot), number)));
    poor.extend([x, y].map(|user| ((A, Slot::Bridged(user)), 100)));
    let steps = vec![
        Op::Liquidate { chain: A, borrower: x, account: y, repay: 40, seize: 80 },
        Op::Repay { chain: A, account: x, amount: 30, collateral: 0 },
    ];
    let (_, results) = run(steps, vec![], &poor).unwrap();
    assert_eq!([&results[0][..], &results[1][..]], [word(80), word(30)]);

    // Results that are not there, or not an amount.
    let missing = Fill { word: 1, ..fill(1, Part::Amount, 0) };
    let failure = Err(Failure { step: 1, why: Why::Result });
    assert_eq!(filled(pay(0), vec![missing], &view), failure);
    view.insert((A, Slot::Native(x)), ALL);
    assert_eq!(filled(pay(0), first(), &view), failure, "it would mean something else");
    let mut op = pay(3);
    let mut large = word(0);
    large[23] = 1;
    assert_eq!(op.fill(Part::Amount, &large), None);
    assert_eq!(op, pay(3));
}

#[test]
fn what_calls_return_can_have_any_length() {
    let test = Test::new(0);
    let (from, price) = (me(1), input("reserves()", &[]));
    let call = |data: Vec<u8>| Op::Call {
        chain: B,
        from,
        to: MARKET,
        value: 0,
        gas: 99_999,
        data: Data(data.into()),
    };
    let run = |word: u16| {
        let ops = vec![
            Op::Require { chain: A, asset: A, account: TRANSIT, at_least: 0 },
            call(price.clone()),
            Op::Require { chain: B, asset: B, account: from, at_least: 0 },
        ];
        let fills = vec![Fill { step: 2, part: Part::Amount, from: 1, word }];
        test.simulate(&Request { fills, ..unsigned(ops, None, &[from]) }, &[])
    };
    assert_eq!(run(0).results[1].len(), 64);
    assert_eq!((run(0).failure, run(1).failure), (None, None));
    for word in [2, u16::MAX] {
        assert_eq!(run(word).failure, Some(Failure { step: 2, why: Why::Result }));
    }
}

#[test]
fn replaced_parts_have_one_form() {
    let test = Test::new(0);
    let good = test.sale();
    let fits = |fills: &[Fill]| Request { fills: fills.to_vec(), ..good.clone() }.merges();
    let [amount, text] = [good.fills[0], good.fills[1]];
    assert!(fits(&[]) && fits(&[amount, text]));
    assert!(!fits(&[text, amount]) && !fits(&[amount, amount]));
    assert!(!fits(&[Fill { from: 1, ..amount }, amount]), "the same part twice");
    for bad in [
        Fill { from: 3, ..amount },
        Fill { from: 4, ..amount },
        Fill { step: 0, from: 0, ..amount },
        Fill { step: 5, ..amount },
        Fill { step: 255, ..amount },
        Fill { part: Part::Other, ..amount },
        Fill { part: Part::Input(0), ..amount },
        Fill { part: Part::Input(5), ..text },
        Fill { part: Part::Input(u32::MAX), ..text },
        Fill { part: Part::Other, ..text },
    ] {
        assert!(!fits(&[bad]), "{bad:?}");
    }
    assert!(fits(&[Fill { part: Part::Amount, ..text }]), "what the call sends along");
    // Parts of the input cannot overlap.
    let at = |at| Fill { step: 2, part: Part::Input(at), from: 0, word: 0 };
    assert!(fits(&[at(4), at(36)]) && fits(&[at(3), at(35)]));
    assert!(!fits(&[at(4), at(35)]) && !fits(&[at(4), at(5)]));
    // Everyone agrees to them.
    let without = Request { fills: vec![], ..good.clone() };
    assert_ne!(without.id(), good.id());
}

#[test]
fn programs_on_one_chain_can_use_results_too() {
    let mut chains = Chains::new(false, [0, 0]);
    let (x, y) = (user(1).id(), user(2).id());
    let ops = vec![
        Op::Swap { chain: A, account: x, pays: A, amount: 100, at_least: 1 },
        Op::Move { chain: A, asset: B, from: x, to: y, amount: 0 },
    ];
    let program = Request { fills: vec![fill(1, Part::Amount, 0)], ..unsigned(ops, None, &[]) };
    let signed = program.sign_rest(&[&user(1), &user(2)], |_| false).unwrap();
    let bad = Request { fills: vec![fill(1, Part::Amount, 1)], ..signed.clone() };
    let bad = bad.sign_rest(&[&user(1), &user(2)], |_| false).unwrap();
    let twice = Request { fills: vec![fill(1, Part::Amount, 0); 2], ..signed.clone() };
    let twice = twice.sign_rest(&[&user(1), &user(2)], |_| false).unwrap();
    let state = &mut chains.states[0];
    assert!(!state.clone().call(A, &bad));
    assert!(!state.clone().call(A, &twice), "only one form");
    assert!(!state.clone().call(A, &Request { fills: vec![], ..signed.clone() }), "not signed");
    assert!(state.call(A, &signed));
    assert_eq!(state.get(&Slot::Bridged(x)), 0);
    assert_eq!(state.get(&Slot::Bridged(y)), 84, "all that the pool paid");
}

#[test]
fn contracts_write_the_same_programs() {
    let mut test = Test::new(0);
    let code = [from_hex(PROBE.trim()).unwrap(), word(0).to_vec()].concat();
    assert!(test.chains.send(1, None, 0, code));
    let evm = test.chains.evm();
    let probe = evm.results.last().unwrap().receipt.created.unwrap();
    let hash = keccak256(b"some code").0;
    let data = input("writes(address,bytes32)", &[who(test.vault), hash]);
    let (from, to, data) = (me(1), Some(probe), data.into());
    let call = crate::evm::Call { from, to, value: 0, gas: 999_999, data, access: vec![] };
    let output = evm.view(&call, 1, 1).unwrap().1;
    let guest = test.guest();
    assert_eq!(output[..32], *guest.as_ref());
    let size = u64::from_be_bytes(output[88..96].try_into().unwrap()) as usize;
    let vault = UserId::wallet(test.vault);
    let expected = Request {
        ops: vec![
            Op::Require { chain: A, asset: A, account: vault, at_least: 5 },
            Op::Move { chain: B, asset: A, from: guest, to: guest, amount: 0 },
            Op::Call {
                chain: B,
                from: guest,
                to: test.vault,
                value: 0,
                gas: 7,
                data: Data(vec![0; 40].into()),
            },
        ],
        nonce: 1,
        fee: pays(guest, 2, 3),
        expires: 4,
        asked: vec![vault],
        list: List {
            contracts: vec![Contract {
                chain: B,
                address: test.vault,
                hash,
                size: 9,
                ether: true,
                words: vec![[0; 32]],
                allowances: vec![],
            }],
            slots: vec![(B, Slot::Native(guest))],
        },
        fills: vec![
            fill(1, Part::Amount, 0),
            Fill { step: 2, part: Part::Amount, from: 0, word: 1 },
            Fill { step: 2, part: Part::Input(8), from: 1, word: 300 },
        ],
        signatures: vec![],
    };
    assert_eq!(Request::parse_program(&output[96..96 + size]), Some(expected));
}

#[test]
fn simulations_find_the_names_of_numbers() {
    let test = Test::new(0);
    let (from, other) = (me(1), wallet(2).1);
    let run = |value, data: Vec<u8>| {
        let ops = vec![
            Op::Require { chain: A, asset: A, account: TRANSIT, at_least: 0 },
            Op::Call { chain: B, from, to: MARKET, value, gas: 0, data: Data(data.into()) },
        ];
        let found = test.simulate(&unsigned(ops, None, &[from]), &[1]);
        let gas = found.request.gas();
        (found.failure, found.request.list, gas)
    };
    let bridged = |user| (B, Slot::Bridged(user));
    let reserves = [(B, Slot::Reserve(A)), (B, Slot::Reserve(B))];
    for (value, function, words, slots, allowances) in [
        (0, "price()", vec![], vec![(B, Slot::Price)], vec![]),
        (0, "abroad()", vec![], vec![(B, Slot::Abroad)], vec![]),
        (
            0,
            "loan(address)",
            vec![who(other)],
            vec![(B, Slot::Collateral(me(2))), (B, Slot::Debt(me(2)))],
            vec![],
        ),
        (
            0,
            "transfer(address,uint256)",
            vec![who(other), word(0)],
            vec![bridged(from), bridged(me(2))],
            vec![],
        ),
        (
            9,
            "sellEther(uint256)",
            vec![word(1)],
            [vec![bridged(from)], reserves.to_vec()].concat(),
            vec![],
        ),
        (
            0,
            "allowance(address,address)",
            vec![who([7; 20]), who(other)],
            vec![],
            vec![([7; 20], other)],
        ),
        (
            0,
            "balanceOf(address)",
            vec![who(MARKET)],
            vec![(B, Slot::Cash), (B, Slot::Reserve(A))],
            vec![],
        ),
    ] {
        let (failure, list, gas) = run(value, input(function, &words));
        assert_eq!(failure, None, "{function}");
        let mut slots = slots;
        slots.sort();
        assert_eq!(list.slots, slots, "{function}");
        let [market] = &list.contracts[..] else { panic!("only the market") };
        assert_eq!((market.address, market.ether), (MARKET, false));
        assert_eq!(market.allowances, allowances);
        assert!(gas > 21_000 && gas < 150_000, "{function}: {gas}");
    }
    // The supply has no name.
    let (failure, _, gas) = run(0, input("totalSupply()", &[]));
    assert!(matches!(failure.unwrap().why, Why::Word(MARKET, _)));
    assert_eq!(gas, JOIN_GAS);
}
