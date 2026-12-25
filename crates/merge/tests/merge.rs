//! Two real Simplex chains producing merged blocks on request.
use chimera_lane::Chain;
use chimera_merge::{
    merger::History,
    sim::World,
    state::State,
    tx::{Asset, Op, Request, Transfer},
};
use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
use commonware_runtime::{
    Clock as _, Runner as _,
    deterministic::{self, Context},
};
use std::{collections::BTreeMap, time::Duration};

const LIMIT: Duration = Duration::from_secs(90);

struct Users {
    pool: PrivateKey,
    maker: PrivateKey,
    carol: PrivateKey,
}

fn users() -> Users {
    let key = PrivateKey::from_seed;
    Users { pool: key(100), maker: key(101), carol: key(102) }
}

/// Pool has 1000 A and maker has 1000 B. Carol has nothing.
async fn world(context: &Context) -> World {
    let u = users();
    let accounts = [
        BTreeMap::from([(u.pool.public_key(), 1000)]),
        BTreeMap::from([(u.maker.public_key(), 1000)]),
    ];
    let mut world = World::new(context, accounts).await;
    for i in 0..8 {
        world.start(i).await;
    }
    world
}

/// Carol borrows 100 A, sells it for `price` B, and repays 105 B.
fn arbitrage(price: u64, nonce: u64) -> Request {
    let u = users();
    let step = |asset, from: &PrivateKey, to: &PrivateKey, amount| Op::Move {
        asset,
        from: from.public_key(),
        to: to.public_key(),
        amount,
    };
    let ops = vec![
        step(Asset::A, &u.pool, &u.carol, 100),
        step(Asset::A, &u.carol, &u.maker, 100),
        step(Asset::B, &u.maker, &u.carol, price),
        step(Asset::B, &u.carol, &u.pool, 105),
    ];
    Request::sign(ops, nonce, &[&u.pool, &u.maker, &u.carol])
}

fn run<F: Future<Output = ()>>(seed: u64, test: impl FnOnce(Context) -> F) {
    deterministic::Runner::seeded(seed).start(test);
}

fn settled(height: u64) -> impl Fn(&State, &History) -> bool {
    move |s, h| h.height == height && s.lane_height == height && s.locks.is_empty()
}

fn assert_supply(world: &World) {
    for chain in Chain::ALL {
        for (state, _) in world.views(chain) {
            assert_eq!(state.balances.values().sum::<u64>(), 1000, "{chain:?}");
        }
    }
}

#[test]
fn a_merged_block_does_what_neither_chain_could() {
    run(1, |context| async move {
        let world = world(&context).await;
        let u = users();
        // Alone, the first step on chain B fails: Carol has no B to repay with.
        context.sleep(Duration::from_secs(5)).await;
        assert!(!world.merging(), "chains stay apart until asked");
        assert!(world.views(Chain::A).iter().all(|(_, h)| h.height == 0));

        world.request(&arbitrage(110, 0));
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await);
        assert!(world.wait(Chain::B, LIMIT, settled(1)).await);
        for (state, _) in world.views(Chain::A) {
            assert_eq!(state.balance(&u.pool.public_key()), 900);
            assert_eq!(state.balance(&u.maker.public_key()), 100);
            assert_eq!(state.balance(&u.carol.public_key()), 0);
        }
        for (state, _) in world.views(Chain::B) {
            assert_eq!(state.balance(&u.pool.public_key()), 105);
            assert_eq!(state.balance(&u.maker.public_key()), 890);
            assert_eq!(state.balance(&u.carol.public_key()), 5);
        }
        assert_supply(&world);
        context.sleep(Duration::from_secs(5)).await;
        assert!(!world.merging(), "chains separate afterwards");
    });
}

#[test]
fn a_failing_step_changes_neither_chain() {
    run(2, |context| async move {
        let world = world(&context).await;
        let u = users();
        // At 104 Carol cannot repay 105, after three steps that would have succeeded.
        world.request(&arbitrage(104, 0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(1)).await);
        }
        for (state, history) in world.views(Chain::A) {
            assert_eq!(history.resolutions[&1].writes, None);
            assert_eq!(state.balance(&u.pool.public_key()), 1000);
        }
        for (state, _) in world.views(Chain::B) {
            assert_eq!(state.balance(&u.maker.public_key()), 1000);
        }
    });
}

#[test]
fn only_locked_accounts_wait_for_a_dead_partner() {
    run(3, |context| async move {
        let mut world = world(&context).await;
        let u = users();
        let bystander = PrivateKey::from_seed(103);
        let gift = Transfer::sign(&u.pool, Asset::A, &bystander.public_key(), 10, 0);
        world.transfer(gift);
        let funded = bystander.public_key();
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.balance(&funded) == 10).await);

        // Chain B loses three of seven validators, two of them shared with A.
        for i in 5..8 {
            world.stop(i).await;
        }
        world.request(&arbitrage(110, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.locks.len() == 3).await);
        // The pool is locked, so its payment waits. The bystander's goes through meanwhile.
        let (pool, shop) = (u.pool.public_key(), PrivateKey::from_seed(104).public_key());
        world.transfer(Transfer::sign(&u.pool, Asset::A, &shop, 1, 1));
        world.transfer(Transfer::sign(&bystander, Asset::A, &shop, 2, 0));
        let during = |s: &State, _: &History| s.balance(&shop) == 2 && s.locks.contains_key(&pool);
        assert!(world.wait(Chain::A, LIMIT, during).await);
        // A decides to abort with its own quorum.
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await);
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.balance(&shop) == 3).await);

        // B comes back, learns of the abort, and does not lock anything for it.
        for i in 5..8 {
            world.start(i).await;
        }
        assert!(world.wait(Chain::B, LIMIT, settled(1)).await);
        assert_eq!(world.views(Chain::A)[0].1, world.views(Chain::B)[0].1);
        world.request(&arbitrage(110, 1));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(2)).await);
            assert!(world.views(chain)[0].1.resolutions[&2].writes.is_some());
        }
        assert_supply(&world);
    });
}

#[test]
fn overlapping_requests_run_one_at_a_time() {
    run(4, |context| async move {
        let world = world(&context).await;
        for nonce in 0..4 {
            world.request(&arbitrage(110, nonce));
        }
        let carol = users().carol.public_key();
        let done = |s: &State, h: &History| {
            h.resolutions.values().filter(|r| r.writes.is_some()).count() == 4
                && s.balance(&carol) == 20
                && s.locks.is_empty()
        };
        assert!(world.wait(Chain::B, LIMIT * 4, done).await);
        assert_supply(&world);
    });
}

#[test]
fn a_program_needs_every_owner_and_both_chains() {
    let u = users();
    let mut request = arbitrage(110, 0);
    assert!(request.verify());
    let mut state = State::default();
    state.balances.insert(u.pool.public_key(), 1000);
    assert!(state.clone().join(Asset::A, &request).is_some());

    request.signatures.swap(0, 1);
    assert!(state.join(Asset::A, &request).is_none(), "bad signatures");
    let mut altered = arbitrage(110, 0);
    altered.nonce = 9;
    assert!(!altered.verify(), "signatures cover the terms");
    let (from, to) = (u.pool.public_key(), u.carol.public_key());
    let one_sided = vec![Op::Move { asset: Asset::A, from, to, amount: 1 }];
    assert!(!Request::sign(one_sided, 0, &[&u.pool, &u.carol]).verify());
}

/// Power loss on every machine at once, at many points around a merge. Whatever was not made
/// durable is gone, and the merge must still settle the same way on both chains.
#[test]
fn a_merge_survives_power_loss_everywhere() {
    std::thread::scope(|scope| {
        for first in 0..4 {
            scope.spawn(move || (first..12).step_by(4).for_each(power_loss));
        }
    });
}

fn power_loss(seed: u64) {
    let (before, checkpoint) =
        deterministic::Runner::seeded(seed).start_and_recover(|context| async move {
            let world = world(&context).await;
            world.request(&arbitrage(110, 0));
            context.sleep(Duration::from_millis(200 + 250 * seed)).await;
            Chain::ALL.map(|chain| world.views(chain))
        });
    deterministic::Runner::from(checkpoint).start(|context| async move {
        let world = world(&context).await;
        // Validators that lost the request get it again, as a user would retry.
        world.request(&arbitrage(110, 0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(1)).await, "seed {seed} {chain:?}");
            // Every block that anyone saw finalized can still be produced and executed.
            let old = &before[chain.index()];
            let top = old.iter().map(|(state, _)| state.height).max().unwrap_or(0);
            assert!(world.wait(chain, LIMIT, |s, _| s.height > top).await, "seed {seed}");
            for (_, history) in world.views(chain) {
                assert_eq!(history, world.views(Chain::A)[0].1, "seed {seed}");
                for (height, resolution) in old.iter().flat_map(|(_, h)| &h.resolutions) {
                    assert_eq!(history.resolutions[height], *resolution, "seed {seed}");
                }
            }
        }
        assert_supply(&world);
    });
}

#[test]
fn an_impossible_payment_does_not_block_a_corrected_one() {
    run(5, |context| async move {
        let world = world(&context).await;
        let (pool, carol) = (users().pool, users().carol.public_key());
        world.transfer(Transfer::sign(&pool, Asset::A, &carol, 5000, 0));
        context.sleep(Duration::from_secs(2)).await;
        world.transfer(Transfer::sign(&pool, Asset::A, &carol, 5, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.balance(&carol) == 5).await);
    });
}
