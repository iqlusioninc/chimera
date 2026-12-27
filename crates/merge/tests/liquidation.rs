//! A loan on chain A is liquidated with the swap pool on chain B, in one merged block.
use chimera_lane::Chain;
use chimera_lane::keys::PrivateKey;
use chimera_merge::{
    evm::{Data, MARKET, Rules},
    market::{Contracts, Slot},
    merger::History,
    sim::World,
    state::State,
    tx::{Asset, Fee, MAX_EXPIRY, Op, Request, User as _, UserId},
};
use commonware_cryptography::Signer as _;
use commonware_runtime::{
    Clock as _, Runner as _,
    deterministic::{self, Context},
};
use std::{collections::BTreeMap, time::Duration};

const LIMIT: Duration = Duration::from_secs(90);

fn borrower() -> PrivateKey {
    PrivateKey::from_seed(100)
}

fn searcher() -> PrivateKey {
    PrivateKey::from_seed(101)
}

fn oracle() -> PrivateKey {
    PrivateKey::from_seed(102)
}

const TRADERS: u64 = 40;

fn trader(i: u64) -> PrivateKey {
    PrivateKey::from_seed(200 + i)
}

/// The borrower has 10000 A to pledge. Chain A lends B, and chain B swaps A for B. The searcher
/// owns just enough for fees. Both chains charge at least 1 for each slot.
async fn world(context: &Context) -> World {
    world_with(context, [None; 2]).await
}

/// Chains with a price for gas keep all that in an EVM.
async fn world_with(context: &Context, evm: [Option<u64>; 2]) -> World {
    let evm =
        evm.map(|price| price.map(|gas_price| Rules { gas_price, chain_id: 1, wallets: false }));
    let lending = Contracts {
        cash: 100_000,
        price: 1_100_000,
        oracle: Some(oracle().id()),
        treasurer: Some(trader(0).id()),
        min_bid: 1,
        min_fee: 1,
        evm: evm[0],
        ..Contracts::default()
    };
    let treasurer = Some(trader(0).id());
    let reserves = [10_000_000, 8_440_000];
    let evm = evm[1];
    let pool =
        Contracts { reserves, treasurer, min_bid: 1, min_fee: 1, evm, ..Contracts::default() };
    let purse = |key: PrivateKey, amount| (key.id(), amount);
    let traders = || (0..TRADERS).map(|i| purse(trader(i), 1000));
    let mut accounts = [(); 2].map(|()| traders().collect::<BTreeMap<_, _>>());
    accounts[0].extend([purse(borrower(), 10_100), purse(oracle(), 100)]);
    accounts.iter_mut().for_each(|chain| chain.extend([purse(searcher(), 100)]));
    let mut world = World::with_contracts(context, accounts, [lending, pool]).await;
    for i in 0..8 {
        world.start(i).await;
    }
    world
}

fn fee(payer: &PrivateKey, bid: u64) -> Option<Fee> {
    Some(Fee { payer: payer.id(), bid_a: bid, bid_b: bid })
}

/// Uses 6 slots.
fn borrow() -> Request {
    let (chain, account) = (Asset::A, borrower().id());
    let ops = vec![Op::Borrow { chain, account, amount: 8000, collateral: 10_000 }];
    Request::sign_paid(ops, 0, fee(&borrower(), 1), MAX_EXPIRY, &[&borrower()])
}

fn price(price: u64) -> Request {
    let ops = vec![Op::SetPrice { chain: Asset::A, oracle: oracle().id(), price }];
    Request::sign_paid(ops, 0, fee(&oracle(), 1), MAX_EXPIRY, &[&oracle()])
}

/// A flash loan pays the debt, and the collateral pays the flash loan. Uses 7 slots on chain A and
/// 5 on chain B.
fn liquidation(nonce: u64, bid: u64) -> Request {
    let me = || searcher().id();
    let (a, b) = (Asset::A, Asset::B);
    let ops = vec![
        Op::Flash { chain: a, account: me(), amount: 8000 },
        Op::Liquidate {
            chain: a,
            borrower: borrower().id(),
            account: me(),
            repay: 8000,
            seize: 10_000,
        },
        Op::Cross { asset: a, to: b, from: me(), payee: me(), amount: 10_000 },
        Op::Swap { chain: b, account: me(), pays: a, amount: 10_000, at_least: 8406 },
        Op::Cross { asset: b, to: a, from: me(), payee: me(), amount: 8406 },
        Op::Require { chain: a, asset: b, account: me(), at_least: 8300 },
    ];
    Request::sign_paid(ops, nonce, fee(&searcher(), bid), MAX_EXPIRY, &[&searcher()])
}

/// Sells `amount` A on chain B, and leaves the proceeds there. Every trader uses the same pool.
fn trade(i: u64, nonce: u64, amount: u64, bid: u64) -> Request {
    let key = trader(i);
    let me = || key.id();
    let ops = vec![
        Op::Cross { asset: Asset::A, to: Asset::B, from: me(), payee: me(), amount },
        Op::Swap { chain: Asset::B, account: me(), pays: Asset::A, amount, at_least: 1 },
    ];
    Request::sign_paid(ops, nonce, fee(&key, bid), MAX_EXPIRY, &[&key])
}

fn settled(height: u64) -> impl Fn(&State, &History) -> bool {
    move |s, h| h.height == height && s.lane_height == height && s.locks.is_empty()
}

fn debt(state: &State) -> u64 {
    state.get(&Slot::Debt(borrower().id()))
}

fn profit(state: &State) -> u64 {
    state.get(&Slot::Bridged(searcher().id()))
}

/// Takes the loan, and lets the price of its collateral drop.
async fn unhealthy_loan(world: &World) {
    world.request(&borrow());
    assert!(world.wait(Chain::A, LIMIT, |s, _| debt(s) == 8000).await);
    world.request(&price(840_000));
    assert!(world.wait(Chain::A, LIMIT, |s, _| s.get(&Slot::Price) == 840_000).await);
    assert!(!world.merging(), "one chain is enough for this");
}

/// Every unit of both assets exists exactly once. Both chains must have settled the same merges.
fn assert_supply(world: &World) {
    let views = Chain::ALL.map(|chain| world.views(chain));
    let purses = 1000 * u128::from(TRADERS) + 100;
    for (asset, supply) in
        [(Asset::A, 10_000_000 + 10_100 + 100 + purses), (Asset::B, 8_440_000 + 100_000 + purses)]
    {
        let (home, other) = (asset as usize, asset.other() as usize);
        for (state, _) in &views[home] {
            let abroad = state.get(&Slot::Abroad).into();
            assert_eq!(state.holdings(asset, asset) + abroad, supply);
            for (partner, _) in &views[other] {
                assert_eq!(partner.holdings(asset.other(), asset), abroad);
            }
        }
    }
}

/// Waits until both chains settled the request, and returns whether it took effect and in which
/// merged block.
async fn result(world: &World, request: &Request) -> (bool, u64) {
    let id = request.id();
    for chain in Chain::ALL {
        assert!(world.wait(chain, LIMIT, |s, _| s.done(&id)).await, "{chain:?}");
    }
    let history = world.views(Chain::A).swap_remove(0).1;
    let found = history.resolutions.iter().find_map(|(h, r)| Some((r.outcomes.get(&id)?.ran, *h)));
    found.unwrap()
}

#[test]
fn a_liquidation_uses_both_chains() {
    liquidate([None; 2]);
}

/// The other chain does not notice.
#[test]
fn a_liquidation_works_with_an_evm() {
    std::thread::scope(|scope| {
        for evm in [[None, Some(1)], [Some(1), None], [Some(1); 2]] {
            scope.spawn(move || liquidate(evm));
        }
    });
}

fn liquidate(evm: [Option<u64>; 2]) {
    deterministic::Runner::seeded(1).start(|context| async move {
        let world = world_with(&context, evm).await;
        world.request(&borrow());
        assert!(world.wait(Chain::A, LIMIT, |s, _| debt(s) == 8000).await);
        // The loan is healthy, so nothing happens. The searcher pays for the attempt.
        let early = liquidation(0, 1);
        world.request(&early);
        assert!(!result(&world, &early).await.0);
        let left = |chain: Chain| {
            let states = world.views(chain).into_iter();
            states.map(|(s, _)| s.balance(&searcher().id())).collect::<Vec<_>>()
        };
        assert!(left(Chain::A).iter().all(|x| *x == 100 - 7));
        assert!(left(Chain::B).iter().all(|x| *x == 100 - 5));
        assert_supply(&world);

        world.request(&price(840_000));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.get(&Slot::Price) == 840_000).await);
        // Two programs compete for one loan. The better bid wins, and the other one pays as well.
        let (slow, fast) = (liquidation(1, 1), liquidation(2, 3));
        world.request(&slow);
        world.request(&fast);
        let (slow, fast) = (result(&world, &slow).await, result(&world, &fast).await);
        assert!(slow.0 != fast.0);
        assert!(fast.0 || slow.1 < fast.1, "a lower bid won within one block");
        for (state, _) in world.views(Chain::A) {
            assert_eq!((debt(&state), profit(&state)), (0, 406));
            assert_eq!(state.balance(&searcher().id()), 100 - 7 * (1 + 1 + 3));
            assert_eq!(state.get(&Slot::Cash), 100_000);
            assert_eq!(state.get(&Slot::Fees), 6 + 1 + 7 * 5);
        }
        for (state, _) in world.views(Chain::B) {
            assert_eq!(state.get(&Slot::Reserve(Asset::A)), 10_010_000);
            assert_eq!(state.get(&Slot::Reserve(Asset::B)), 8_440_000 - 8406);
            assert_eq!(state.get(&Slot::Fees), 5 * 5);
        }
        assert_supply(&world);
    });
}

/// Users of the EVM trade with the pool while merged blocks use it.
#[test]
fn transactions_and_merges_share_a_pool() {
    deterministic::Runner::seeded(5).start(|context| async move {
        let mut world = world_with(&context, [None, Some(0)]).await;
        // Sells 10 B, and accepts any price.
        let sell = |i: u64, nonce| {
            let selector = [0xbf, 0x72, 0xd9, 0x17];
            let data = Data([&selector[..], &[0; 32]].concat().into());
            let (chain, from) = (Asset::B, trader(i).id());
            let op = Op::Evm { chain, from, to: Some(MARKET), value: 10, gas: 100_000, data };
            Request::sign_paid(vec![op], nonce, fee(&trader(i), 1), MAX_EXPIRY, &[&trader(i)])
        };
        let ran = |s: &State, r: &Request| {
            s.evm.as_ref().unwrap().receipt(&r.id()).is_some_and(|receipt| receipt.ran)
        };
        // All at once.
        let trades: Vec<_> = (0..8).map(|i| trade(i, 0, 500, 1)).collect();
        let sales: Vec<_> = (0..16).map(|i| sell(i, 1)).collect();
        trades.iter().chain(&sales).for_each(|request| world.request(request));
        for request in &trades {
            assert!(result(&world, request).await.0);
        }
        let all = |s: &State, _: &History| sales.iter().all(|sale| ran(s, sale));
        assert!(world.wait(Chain::B, LIMIT, all).await);
        assert_supply(&world);

        // While chain A is down, chain B's join keeps the pool locked. So a sale waits, and a transaction
        // that does not need the pool does not.
        for i in 0..3 {
            world.stop(i).await;
        }
        world.request(&trade(0, 2, 500, 1));
        let locked = |s: &State, _: &History| s.locks.contains(&Slot::Reserve(Asset::A));
        assert!(world.wait(Chain::B, LIMIT, locked).await);
        let (late, from) = (sell(1, 3), trader(2).id());
        let (to, data) = (Some([7; 20]), Data::default());
        let op = Op::Evm { chain: Asset::B, from, to, value: 5, gas: 21_000, data };
        let other = Request::sign_paid(vec![op], 4, fee(&trader(2), 1), MAX_EXPIRY, &[&trader(2)]);
        world.request(&late);
        world.request(&other);
        let only_other = |s: &State, h: &History| ran(s, &other) && !ran(s, &late) && locked(s, h);
        assert!(world.wait(Chain::B, Duration::from_secs(5), only_other).await);
        assert!(world.wait(Chain::B, LIMIT, |s, _| ran(s, &late)).await);
    });
}

/// Everyone uses the same pool, so without batches this would take one merged block each.
#[test]
fn many_programs_share_one_lock() {
    deterministic::Runner::seeded(3).start(|context| async move {
        let world = world(&context).await;
        let trades: Vec<_> = (0..TRADERS).map(|i| trade(i, 0, 500, 1 + i % 7)).collect();
        trades.iter().for_each(|request| world.request(request));
        let mut results = Vec::new();
        for request in &trades {
            results.push(result(&world, request).await);
        }
        assert!(results.iter().all(|(ran, _)| *ran));
        let blocks = results.iter().map(|(_, height)| *height).max().unwrap();
        assert!(blocks <= 4, "{blocks} merged blocks for {TRADERS} trades");
        assert_supply(&world);

        // The treasurer takes out what the programs paid. The withdrawal itself pays 2 more.
        let next = trade(1, 1, 100, 1);
        world.request(&next);
        assert!(result(&world, &next).await.0);
        for (chain, asset) in Chain::ALL.into_iter().zip([Asset::A, Asset::B]) {
            let cost = |r: &Request| r.cost(asset).unwrap();
            let paid = trades.iter().map(cost).sum::<u64>() + cost(&next);
            let me = trader(0).id();
            let before = world.views(chain)[0].0.balance(&me);
            let ops = vec![Op::Withdraw { chain: asset, treasurer: me, amount: paid }];
            world.request(&Request::sign_paid(
                ops,
                0,
                fee(&trader(0), 1),
                MAX_EXPIRY,
                &[&trader(0)],
            ));
            let after = before + paid - 2;
            assert!(world.wait(chain, LIMIT, |s, _| s.balance(&me) == after).await);
            assert!(world.views(chain).iter().all(|(s, _)| s.get(&Slot::Fees) == 2));
        }
        assert_supply(&world);
    });
}

/// Someone tries to keep the pool busy with programs that fail.
#[test]
fn spam_pays_and_does_not_hold_up_others() {
    deterministic::Runner::seeded(4).start(|context| async move {
        let world = world(&context).await;
        unhealthy_loan(&world).await;
        // This one could pay for nothing, so nobody locks anything for it.
        let broke = PrivateKey::from_seed(999);
        let ops = vec![
            Op::Flash { chain: Asset::A, account: broke.id(), amount: 1 },
            Op::Swap {
                chain: Asset::B,
                account: broke.id(),
                pays: Asset::A,
                amount: 1,
                at_least: 1,
            },
        ];
        for nonce in 0..20 {
            world.request(&Request::sign_paid(
                ops.clone(),
                nonce,
                fee(&broke, 9),
                MAX_EXPIRY,
                &[&broke],
            ));
            world.request(&Request::sign(ops.clone(), nonce, MAX_EXPIRY, &[&broke]));
        }
        context.sleep(Duration::from_secs(3)).await;
        for chain in Chain::ALL {
            let idle = |(s, h): &(State, History)| s.locks.is_empty() && h.height == 0;
            assert!(world.views(chain).iter().all(idle), "locked for free");
        }

        // These can pay, but have no 2000 A to sell. They use 3 slots on chain A.
        let useless: Vec<_> = (0..100).map(|i| trade(i % TRADERS, 100 + i, 2000, 1)).collect();
        useless.iter().for_each(|request| world.request(request));
        context.sleep(Duration::from_millis(100)).await;
        let real = liquidation(0, 2);
        world.request(&real);
        let (ran, height) = result(&world, &real).await;
        assert!(ran && height <= 2, "waited for {height} merged blocks");
        for request in &useless {
            assert!(!result(&world, request).await.0);
        }
        let slots = |r: &Request| r.cost(Asset::A).unwrap();
        let paid = useless.iter().map(slots).sum::<u64>() + slots(&real) + 6 + 1;
        assert!(world.views(Chain::A).iter().all(|(s, _)| s.get(&Slot::Fees) == paid));
        assert_supply(&world);
    });
}

#[test]
fn a_dead_swap_chain_does_not_hold_the_loan() {
    deterministic::Runner::seeded(2).start(|context| async move {
        let mut world = world(&context).await;
        unhealthy_loan(&world).await;
        for i in 5..8 {
            world.stop(i).await;
        }
        world.request(&liquidation(0, 1));
        assert!(world.wait(Chain::A, LIMIT, |s, _| !s.locks.is_empty()).await);
        // The oracle's next price waits for the lock, and is not lost.
        world.request(&price(900_000));
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await);
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.get(&Slot::Price) == 900_000).await);
        assert!(world.views(Chain::A).iter().all(|(s, _)| (debt(s), profit(s)) == (8000, 0)));

        for i in 5..8 {
            world.start(i).await;
        }
        // Then the liquidation is tried again, but the new price has made the loan healthy.
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(2)).await);
            let failed = liquidation(0, 1).id();
            assert_eq!(world.views(chain)[0].1.outcome(&failed), Some(false));
        }
        assert!(world.views(Chain::A).iter().all(|(s, _)| (debt(s), profit(s)) == (8000, 0)));
        assert_supply(&world);
    });
}

/// Power loss on every machine at different points of a liquidation.
#[test]
fn a_liquidation_survives_power_loss() {
    std::thread::scope(|scope| {
        for first in 0..4 {
            scope.spawn(move || (first..12).step_by(4).for_each(power_loss));
        }
    });
}

fn power_loss(seed: u64) {
    let (_, checkpoint) =
        deterministic::Runner::seeded(seed).start_and_recover(|context| async move {
            let world = world(&context).await;
            unhealthy_loan(&world).await;
            world.request(&liquidation(0, 1));
            context.sleep(Duration::from_millis(200 + 250 * seed)).await;
        });
    deterministic::Runner::from(checkpoint).start(|context| async move {
        let world = world(&context).await;
        // What was not finalized before is requested again, as users would do.
        for request in [borrow(), price(840_000)] {
            world.request(&request);
            let done = |s: &State, _: &History| s.done(&request.id());
            assert!(world.wait(Chain::A, LIMIT, done).await, "seed {seed}");
        }
        world.request(&liquidation(0, 1));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(1)).await, "seed {seed}");
        }
        let views = world.views(Chain::A);
        assert!(views.iter().all(|(s, _)| (debt(s), profit(s)) == (0, 406)), "seed {seed}");
        assert_supply(&world);
    });
}

#[test]
fn strangers_cannot_spend_for_others() {
    let victim: UserId = borrower().id();
    let me = searcher().id();
    let steal =
        |op| std::panic::catch_unwind(|| Request::sign(vec![op], 0, MAX_EXPIRY, &[&searcher()]));
    let (chain, asset, amount) = (Asset::A, Asset::A, 1);
    let ops = [
        Op::Move { chain, asset, from: victim, to: me, amount },
        Op::Cross { asset, to: Asset::B, from: victim, payee: me, amount },
        Op::Swap { chain, account: victim, pays: asset, amount, at_least: 0 },
        Op::Borrow { chain, account: victim, amount, collateral: 1 },
        Op::Repay { chain, account: victim, amount, collateral: 1 },
        Op::Flash { chain, account: victim, amount },
    ];
    for op in ops {
        assert!(steal(op.clone()).is_err(), "{op:?} must need the victim's key");
    }
    let ops = vec![Op::Require { chain, asset, account: searcher().id(), at_least: 0 }];
    let steal = || Request::sign_paid(ops, 0, fee(&borrower(), 1), MAX_EXPIRY, &[&searcher()]);
    assert!(std::panic::catch_unwind(steal).is_err(), "nobody pays without agreeing");
}
