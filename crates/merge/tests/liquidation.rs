//! A loan on chain A is liquidated with the swap pool on chain B, in one merged block.
use chimera_lane::Chain;
use chimera_merge::{
    market::{Contracts, Slot},
    merger::History,
    sim::World,
    state::State,
    tx::{Asset, Op, Request},
};
use commonware_cryptography::{
    Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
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

/// The borrower has 100 A. Chain A lends B, and chain B swaps A for B.
async fn world(context: &Context) -> World {
    let lending = Contracts {
        cash: 1000,
        price: 1_100_000,
        oracle: Some(oracle().public_key()),
        ..Contracts::default()
    };
    let pool = Contracts { reserves: [100_000, 84_400], ..Contracts::default() };
    let accounts = [BTreeMap::from([(borrower().public_key(), 100)]), BTreeMap::new()];
    let mut world = World::with_contracts(context, accounts, [lending, pool]).await;
    for i in 0..8 {
        world.start(i).await;
    }
    world
}

fn borrow() -> Request {
    let (chain, account) = (Asset::A, borrower().public_key());
    let ops = vec![Op::Borrow { chain, account, amount: 80, collateral: 100 }];
    Request::sign(ops, 0, &[&borrower()])
}

fn price(price: u64) -> Request {
    let ops = vec![Op::SetPrice { chain: Asset::A, oracle: oracle().public_key(), price }];
    Request::sign(ops, 0, &[&oracle()])
}

/// The searcher owns nothing. A flash loan pays the debt, and the collateral pays the flash loan.
fn liquidation(nonce: u64) -> Request {
    let me = || searcher().public_key();
    let (a, b) = (Asset::A, Asset::B);
    let ops = vec![
        Op::Flash { chain: a, account: me(), amount: 80 },
        Op::Liquidate {
            chain: a,
            borrower: borrower().public_key(),
            account: me(),
            repay: 80,
            seize: 100,
        },
        Op::Cross { asset: a, to: b, from: me(), payee: me(), amount: 100 },
        Op::Swap { chain: b, account: me(), pays: a, amount: 100, at_least: 84 },
        Op::Cross { asset: b, to: a, from: me(), payee: me(), amount: 84 },
        Op::Require { chain: a, asset: b, account: me(), at_least: 83 },
    ];
    Request::sign(ops, nonce, &[&searcher()])
}

fn settled(height: u64) -> impl Fn(&State, &History) -> bool {
    move |s, h| h.height == height && s.lane_height == height && s.locks.is_empty()
}

fn debt(state: &State) -> u64 {
    state.get(&Slot::Debt(borrower().public_key()))
}

fn profit(state: &State) -> u64 {
    state.get(&Slot::Bridged(searcher().public_key()))
}

/// Takes the loan, and lets the price of its collateral drop.
async fn unhealthy_loan(world: &World) {
    world.request(&borrow());
    assert!(world.wait(Chain::A, LIMIT, |s, _| debt(s) == 80).await);
    world.request(&price(840_000));
    assert!(world.wait(Chain::A, LIMIT, |s, _| s.get(&Slot::Price) == 840_000).await);
    assert!(!world.merging(), "one chain is enough for this");
}

/// Every unit of both assets exists exactly once. Both chains must have settled the same merges.
fn assert_supply(world: &World) {
    let views = Chain::ALL.map(|chain| world.views(chain));
    for (asset, supply) in [(Asset::A, 100_100), (Asset::B, 85_400)] {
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

#[test]
fn a_liquidation_uses_both_chains() {
    deterministic::Runner::seeded(1).start(|context| async move {
        let world = world(&context).await;
        world.request(&borrow());
        assert!(world.wait(Chain::A, LIMIT, |s, _| debt(s) == 80).await);
        // The loan is healthy, so nothing happens.
        world.request(&liquidation(0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(1)).await);
            assert!(world.views(chain).iter().all(|(_, h)| h.resolutions[&1].writes.is_none()));
        }
        assert_supply(&world);

        world.request(&price(840_000));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.get(&Slot::Price) == 840_000).await);
        // Two searchers' programs compete for one loan. One of them comes too late.
        world.request(&liquidation(1));
        world.request(&liquidation(2));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(3)).await);
        }
        for (state, history) in world.views(Chain::A) {
            assert!(history.resolutions[&2].writes.is_some());
            assert!(history.resolutions[&3].writes.is_none());
            assert_eq!((debt(&state), profit(&state)), (0, 4));
            assert_eq!(state.get(&Slot::Collateral(borrower().public_key())), 0);
            assert_eq!(state.get(&Slot::Cash), 1000);
        }
        for (state, _) in world.views(Chain::B) {
            assert_eq!(state.get(&Slot::Reserve(Asset::A)), 100_100);
            assert_eq!(state.get(&Slot::Reserve(Asset::B)), 84_316);
        }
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
        world.request(&liquidation(0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| !s.locks.is_empty()).await);
        // The oracle's next price waits for the lock, and is not lost.
        world.request(&price(900_000));
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await);
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.get(&Slot::Price) == 900_000).await);
        assert!(world.views(Chain::A).iter().all(|(s, _)| (debt(s), profit(s)) == (80, 0)));

        for i in 5..8 {
            world.start(i).await;
        }
        assert!(world.wait(Chain::B, LIMIT, settled(1)).await);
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
            world.request(&liquidation(0));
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
        world.request(&liquidation(0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(1)).await, "seed {seed}");
        }
        let views = world.views(Chain::A);
        assert!(views.iter().all(|(s, _)| (debt(s), profit(s)) == (0, 4)), "seed {seed}");
        assert_supply(&world);
    });
}

#[test]
fn strangers_cannot_spend_for_others() {
    let victim: PublicKey = borrower().public_key();
    let me = searcher().public_key();
    let steal = |op| std::panic::catch_unwind(|| Request::sign(vec![op], 0, &[&searcher()]));
    let (chain, asset, amount) = (Asset::A, Asset::A, 1);
    let ops = [
        Op::Move { chain, asset, from: victim.clone(), to: me.clone(), amount },
        Op::Cross { asset, to: Asset::B, from: victim.clone(), payee: me, amount },
        Op::Swap { chain, account: victim.clone(), pays: asset, amount, at_least: 0 },
        Op::Borrow { chain, account: victim.clone(), amount, collateral: 1 },
        Op::Repay { chain, account: victim.clone(), amount, collateral: 1 },
        Op::Flash { chain, account: victim, amount },
    ];
    for op in ops {
        assert!(steal(op.clone()).is_err(), "{op:?} must need the victim's key");
    }
}
