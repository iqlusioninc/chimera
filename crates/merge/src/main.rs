//! Prints a merged block being requested, decided and applied, then a partner failure.
use chimera_lane::Chain;
use chimera_lane::keys::PrivateKey;
use chimera_merge::{
    merger::History,
    sim::World,
    tx::{Asset, Op, Request, Transfer, User as _},
};
use commonware_cryptography::Signer as _;
use commonware_runtime::{Clock as _, Runner as _, deterministic};
use std::{collections::BTreeMap, time::Duration};

const LIMIT: Duration = Duration::from_secs(60);

fn main() {
    deterministic::Runner::seeded(1).start(|context| async move {
        let users: Vec<_> = (100..104).map(PrivateKey::from_seed).collect();
        let [pool, maker, carol, dave] = [&users[0], &users[1], &users[2], &users[3]];
        let id = |key: &PrivateKey| key.id();
        let accounts = [
            BTreeMap::from([(id(pool), 1000), (id(maker), 0), (id(dave), 50)]),
            BTreeMap::from([(id(pool), 0), (id(maker), 1000)]),
        ];
        let mut world = World::new(&context, accounts).await;
        for i in 0..8 {
            world.start(i).await;
        }
        let start = context.current();
        let clock = || context.current().duration_since(start).unwrap_or_default().as_secs_f64();
        let show = |world: &World, label: &str| {
            let [a, b] = Chain::ALL.map(|c| world.views(c).swap_remove(0));
            println!("[{:5.1}s] {label}", clock());
            for (name, key) in [("pool", pool), ("maker", maker), ("carol", carol), ("dave", dave)]
            {
                println!(
                    "    {name:5}  A {:4}  B {:4}",
                    a.0.balance(&id(key)),
                    b.0.balance(&id(key))
                );
            }
        };

        show(&world, "two independent chains");
        // Carol owns nothing. She borrows 100 A, sells it for 110 B, and repays with 105 B.
        // Neither chain could accept its half alone.
        let step = |asset, from: &PrivateKey, to: &PrivateKey, amount| Op::Move {
            chain: asset,
            asset,
            from: id(from),
            to: id(to),
            amount,
        };
        let arbitrage = |nonce| {
            let ops = vec![
                step(Asset::A, pool, carol, 100),
                step(Asset::A, carol, maker, 100),
                step(Asset::B, maker, carol, 110),
                step(Asset::B, carol, pool, 105),
            ];
            Request::sign(ops, nonce, &[pool, maker, carol])
        };
        println!("[{:5.1}s] merged block requested", clock());
        world.request(&arbitrage(0));
        let carol_paid = id(carol);
        assert!(world.wait(Chain::B, LIMIT, |s, _| s.balance(&carol_paid) == 5).await);
        assert!(world.wait(Chain::A, LIMIT, |s, h| h.height == 1 && s.locks.is_empty()).await);
        show(&world, "merged block applied on both chains");

        for i in 5..8 {
            world.stop(i).await;
        }
        println!("[{:5.1}s] chain B loses its quorum, and another merge is requested", clock());
        world.request(&arbitrage(1));
        world.transfer(Transfer::sign(dave, Asset::A, &id(dave), 1, 0));
        let aborted =
            |h: &History| h.height == 2 && h.resolutions[&2].outcomes.values().all(|ran| !ran);
        assert!(world.wait(Chain::A, LIMIT, |s, h| aborted(h) && s.locks.is_empty()).await);
        println!("[{:5.1}s] chain A aborted on its own and unlocked", clock());

        for i in 5..8 {
            world.start(i).await;
        }
        assert!(world.wait(Chain::B, LIMIT, |s, h| aborted(h) && s.locks.is_empty()).await);
        println!("[{:5.1}s] chain B returned and agrees on the abort", clock());
        world.request(&arbitrage(2));
        assert!(world.wait(Chain::B, LIMIT, |s, _| s.balance(&carol_paid) == 10).await);
        assert!(world.wait(Chain::A, LIMIT, |s, h| h.height == 3 && s.locks.is_empty()).await);
        show(&world, "a new merged block succeeds");
    });
}
