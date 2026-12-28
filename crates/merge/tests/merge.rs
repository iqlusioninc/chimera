//! Two real Simplex chains producing merged blocks on request.
use chimera_lane::keys::PrivateKey;
use chimera_lane::{Chain, Graph};
use chimera_merge::{
    market::Slot,
    merger::History,
    sim::World,
    state::State,
    tx::{Asset, MAX_EXPIRY, Op, Request, Transfer, User as _},
};
use commonware_cryptography::Signer as _;
use commonware_runtime::{
    Clock as _, Runner as _,
    deterministic::{self, Context},
};
use std::{
    collections::BTreeMap,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, SystemTime},
};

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
    let accounts = [BTreeMap::from([(u.pool.id(), 1000)]), BTreeMap::from([(u.maker.id(), 1000)])];
    let mut world = World::new(context, accounts).await;
    for i in 0..8 {
        world.start(i).await;
    }
    world
}

/// Carol borrows 100 A, sells it for `price` B, and repays 105 B.
fn arbitrage(price: u64, nonce: u64) -> Request {
    arbitrage_known(price, nonce, false)
}

/// The same without anyone's public key, if they are `known`.
fn arbitrage_known(price: u64, nonce: u64, known: bool) -> Request {
    let u = users();
    let step = |asset, from: &PrivateKey, to: &PrivateKey, amount| Op::Move {
        chain: asset,
        asset,
        from: from.id(),
        to: to.id(),
        amount,
    };
    let ops = vec![
        step(Asset::A, &u.pool, &u.carol, 100),
        step(Asset::A, &u.carol, &u.maker, 100),
        step(Asset::B, &u.maker, &u.carol, price),
        step(Asset::B, &u.carol, &u.pool, 105),
    ];
    Request::sign_known(ops, nonce, None, MAX_EXPIRY, &[&u.pool, &u.maker, &u.carol], |_| known)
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
            assert_eq!(state.balance(&u.pool.id()), 900);
            assert_eq!(state.balance(&u.maker.id()), 100);
            assert_eq!(state.balance(&u.carol.id()), 0);
        }
        for (state, _) in world.views(Chain::B) {
            assert_eq!(state.balance(&u.pool.id()), 105);
            assert_eq!(state.balance(&u.maker.id()), 890);
            assert_eq!(state.balance(&u.carol.id()), 5);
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
            assert!(history.resolutions[&1].outcomes.values().all(|o| !o.ran));
            assert_eq!(state.balance(&u.pool.id()), 1000);
        }
        for (state, _) in world.views(Chain::B) {
            assert_eq!(state.balance(&u.maker.id()), 1000);
        }
    });
}

#[test]
fn only_locked_accounts_wait_for_a_dead_partner() {
    run(3, |context| async move {
        let mut world = world(&context).await;
        let u = users();
        let bystander = PrivateKey::from_seed(103);
        let gift = Transfer::sign(&u.pool, Asset::A, &bystander.id(), 10, 0);
        world.transfer(gift);
        let funded = bystander.id();
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.balance(&funded) == 10).await);

        // Chain B loses three of seven validators, two of them shared with A.
        for i in 5..8 {
            world.stop(i).await;
        }
        world.request(&arbitrage(110, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.locks.len() == 3).await);
        // The pool is locked, so its payment waits. The bystander's goes through meanwhile.
        let (pool, shop) = (u.pool.id(), PrivateKey::from_seed(104).id());
        world.transfer(Transfer::sign(&u.pool, Asset::A, &shop, 1, 1));
        world.transfer(Transfer::sign(&bystander, Asset::A, &shop, 2, 0));
        let locked = Slot::Native(pool);
        let during = |s: &State, _: &History| s.balance(&shop) == 2 && s.locks.contains(&locked);
        assert!(world.wait(Chain::A, LIMIT, during).await);
        // A decides to abort with its own quorum. The request stays in line, and locks nothing more
        // however long this takes. Neither does a new one.
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await);
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.balance(&shop) == 3).await);

        world.request(&arbitrage(110, 1));
        // This one does not wait that long.
        let now = context.current().duration_since(SystemTime::UNIX_EPOCH).unwrap();
        let Request { ops, .. } = arbitrage(110, 2);
        let expires = now.as_millis() as u64 + 60_000;
        let keys = [&u.pool, &u.maker, &u.carol];
        let brief = Request::sign_known(ops, 2, None, expires, &keys, |_| false);
        world.request(&brief);
        for _ in 0..60 {
            context.sleep(Duration::from_secs(5)).await;
            let views = world.views(Chain::A);
            assert!(views.iter().all(|(s, h)| s.locks.is_empty() && h.height == 1));
            assert!(views.iter().all(|(_, h)| h.resolutions[&1].outcomes.is_empty()));
        }

        // B comes back, learns of the abort, and both run.
        for i in 5..8 {
            world.start(i).await;
        }
        let requests = [arbitrage(110, 0).id(), arbitrage(110, 1).id()];
        let ran = |s: &State, h: &History| {
            requests.iter().all(|id| h.outcome(id) == Some(true)) && s.locks.is_empty()
        };
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, ran).await);
        }
        assert!(world.views(Chain::A).iter().all(|(s, _)| s.balance(&u.pool.id()) == 789));
        assert!(Chain::ALL.iter().all(|c| !world.views(*c)[0].0.done(&brief.id())));
        assert_eq!(world.views(Chain::A)[0].1.closed, world.views(Chain::B)[0].1.closed);
        assert_supply(&world);
    });
}

#[test]
fn overlapping_requests_share_a_lock() {
    run(4, |context| async move {
        let world = world(&context).await;
        for nonce in 0..4 {
            world.request(&arbitrage(110, nonce));
        }
        let carol = users().carol.id();
        let done = |s: &State, h: &History| {
            let ran = h.resolutions.values().flat_map(|r| r.outcomes.values());
            ran.filter(|o| o.ran).count() == 4 && s.balance(&carol) == 20 && s.locks.is_empty()
        };
        assert!(world.wait(Chain::B, LIMIT, done).await);
        // The first may go alone, but the others do not wait for each other.
        assert!(world.views(Chain::B)[0].1.height <= 3);
        assert_supply(&world);
    });
}

#[test]
fn merges_can_leave_out_keys_that_both_chains_know() {
    run(5, |context| async move {
        let world = world(&context).await;
        let u = users();
        // Chain A sees all keys, and chain B none.
        world.transfer(Transfer::sign(&u.pool, Asset::A, &u.maker.id(), 1, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.nonce(&u.pool.id()) == 1).await);
        world.transfer(Transfer::sign_known(&u.pool, Asset::A, &u.carol.id(), 1, 0, 1, true));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.nonce(&u.pool.id()) == 2).await);
        for user in [&u.maker, &u.carol] {
            world.transfer(Transfer::sign(user, Asset::A, &u.pool.id(), 1, 0));
        }
        let all = |s: &State, _: &History| {
            [&u.pool, &u.maker, &u.carol].iter().all(|user| s.keys().contains(&user.id()))
        };
        assert!(world.wait(Chain::A, LIMIT, all).await);

        // Chain B refuses this each time, so chain A gives up on it and it changes nothing.
        let early = arbitrage_known(110, 0, true);
        world.request(&early);
        let aborted =
            |s: &State, h: &History| h.outcome(&early.id()) == Some(false) && s.locks.is_empty();
        assert!(world.wait(Chain::A, LIMIT, aborted).await);
        assert_eq!(world.views(Chain::B)[0].0.balance(&u.carol.id()), 0);

        // With keys it works, and then without them.
        for (nonce, known) in [(1, false), (2, true)] {
            world.request(&arbitrage_known(110, nonce, known));
            let gained = 5 * nonce;
            for (chain, user) in [(Chain::A, &u.maker), (Chain::B, &u.carol)] {
                let wanted = if chain == Chain::A { 100 * nonce } else { gained };
                let done = |s: &State, _: &History| s.balance(&user.id()) == wanted;
                assert!(world.wait(chain, LIMIT, done).await, "{chain:?} {nonce}");
            }
        }
        assert!(world.wait(Chain::B, LIMIT, all).await);
        assert_supply(&world);
    });
}

#[test]
fn a_program_needs_every_owner_and_both_chains() {
    let u = users();
    let mut request = arbitrage(110, 0);
    assert!(request.verify());
    let mut state = State::default();
    state.balances.insert(Slot::Native(u.pool.id()), 1000);
    assert!(state.clone().join(Asset::A, vec![request.clone()]).is_some());

    request.signatures.swap(0, 1);
    assert!(state.join(Asset::A, vec![request]).is_none(), "bad signatures");
    let mut altered = arbitrage(110, 0);
    altered.nonce = 9;
    assert!(!altered.verify(), "signatures cover the terms");
    let (from, to) = (u.pool.id(), u.carol.id());
    let one_sided = vec![Op::Move { chain: Asset::A, asset: Asset::A, from, to, amount: 1 }];
    assert!(!Request::sign(one_sided, 0, MAX_EXPIRY, &[&u.pool, &u.carol]).verify());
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
        let (pool, carol) = (users().pool, users().carol.id());
        world.transfer(Transfer::sign(&pool, Asset::A, &carol, 5000, 0));
        context.sleep(Duration::from_secs(2)).await;
        world.transfer(Transfer::sign(&pool, Asset::A, &carol, 5, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.balance(&carol) == 5).await);
    });
}

/// Payments that keep blocks different from each other, and a merge every few seconds.
async fn busy(context: &Context, world: &World, nonces: std::ops::Range<u64>) {
    let u = users();
    let dave = PrivateKey::from_seed(103).id();
    for nonce in nonces {
        world.request(&arbitrage(110, nonce));
        for chain in Chain::ALL {
            let done = |s: &State, _: &History| s.lane_height > nonce && s.locks.is_empty();
            let up = world.views(chain);
            assert!(!up.is_empty());
            for _ in 0..900 {
                if world.views(chain).iter().any(|(s, h)| done(s, h)) {
                    break;
                }
                context.sleep(Duration::from_millis(100)).await;
            }
        }
        world.transfer(Transfer::sign(&u.pool, Asset::A, &dave, 1, nonce));
        context.sleep(Duration::from_secs(2)).await;
    }
}

/// A validator that was away for long continues from a proven state instead of old blocks, as does
/// one that was never there. Both take part from then on, also after a restart.
#[test]
fn validators_that_are_far_behind_sync_the_state() {
    run(6, |context| async move {
        let mut world = world(&context).await;
        world.stop(7).await;
        busy(&context, &world, 0..1).await;
        world.stop(5).await;
        busy(&context, &world, 1..5).await;
        // Without lane messages, only a state sync can bring validator 5 up to date.
        world.start_without_lane(5).await;
        let merged =
            |height| move |s: &State, h: &History| s.lane_height >= height && h.height >= height;
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, merged(5)).await);
            assert!(world.synced(5, chain) > 0 && world.synced(2, chain) == 0);
        }
        let views = world.views(Chain::A); // Of validators 0 to 6.
        let known = |i: usize| views[i].1.resolutions.keys().copied().collect::<Vec<_>>();
        assert!(known(5).iter().all(|height| *height <= 1), "skipped the others");
        assert_eq!(known(2), [1, 2, 3, 4, 5]);
        world.stop(5).await;
        world.start(5).await;
        // Validator 7 missed nearly everything. With 4 gone, B needs both that synced.
        world.start(7).await;
        assert!(world.wait(Chain::B, LIMIT, merged(5)).await);
        assert!(world.synced(7, Chain::B) > 0);
        world.stop(4).await;
        world.stop(3).await;
        busy(&context, &world, 5..7).await;
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, merged(7)).await, "{chain:?}");
        }
        // What they skipped is in their logs, so they come back without it.
        for i in [5, 7] {
            world.stop(i).await;
            world.start(i).await;
        }
        busy(&context, &world, 7..8).await;
        for i in [3, 4] {
            world.start(i).await;
        }
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, merged(8)).await, "{chain:?}");
            let views = world.views(chain);
            let top = views.iter().map(|(s, _)| s.height).max().unwrap();
            assert!(world.wait(chain, LIMIT, |s, _| s.height > top).await);
            let dave = PrivateKey::from_seed(103).id();
            let expected = if chain == Chain::A { 8 } else { 0 };
            assert!(world.wait(chain, LIMIT, |s, _| s.balance(&dave) == expected).await);
        }
        assert_supply(&world);
    });
}

/// The process dies at many points of a state sync. Base chain and lane have separate logs, so
/// one may already have moved on while the other has not.
#[test]
fn a_state_sync_survives_crashes() {
    std::thread::scope(|scope| {
        for first in 0..6 {
            scope.spawn(move || (first..24).step_by(6).for_each(crash_during_sync));
        }
    });
}

fn crash_during_sync(seed: u64) {
    run(seed, |context| async move {
        let mut world = world(&context).await;
        world.stop(5).await;
        busy(&context, &world, 0..4).await;
        // Usually takes about a second.
        world.start_without_lane(5).await;
        context.sleep(Duration::from_millis(300 + 50 * seed)).await;
        world.stop(5).await;
        world.start_without_lane(5).await;
        for chain in Chain::ALL {
            let caught_up = |s: &State, h: &History| s.lane_height >= 4 && h.height >= 4;
            assert!(world.wait(chain, LIMIT, caught_up).await, "seed {seed} {chain:?}");
            assert!(world.synced(5, chain) > 0);
        }
        // Two others leave, so both chains need validator 5.
        world.stop(5).await;
        world.start(5).await;
        for i in [3, 4] {
            world.stop(i).await;
        }
        busy(&context, &world, 4..5).await;
        assert_supply(&world);
    });
}

/// The logs do not grow with the chains, and restarts only need what is left of them.
#[test]
fn logs_stay_short() {
    run(7, |context| async move {
        let mut world = world(&context).await;
        busy(&context, &world, 0..2).await;
        for _ in 0..2 {
            assert!(world.wait(Chain::A, LIMIT, |s, _| s.height > 10).await);
            let start = world.views(Chain::A)[0].0.height;
            assert!(world.wait(Chain::A, 2 * LIMIT, |s, _| s.height > start + 150).await);
            for (i, log) in [(0, "chain_a-blocks"), (3, "chain_a-blocks"), (3, "chain_b-blocks")] {
                let (files, first) = world.files(i, log).await;
                assert!(files <= 4 && !first, "validator {i} {log}: {files} files");
            }
            // Everyone at once, so that nothing can come from peers that remember more.
            for i in 0..8 {
                world.stop(i).await;
            }
            for i in 0..8 {
                world.start(i).await;
            }
            world.request(&arbitrage(110, start)); // Any number not used before.
            for chain in Chain::ALL {
                let above = |s: &State, h: &History| {
                    s.height > start + 150 && s.locks.is_empty() && h.height == s.lane_height
                };
                assert!(world.wait(chain, LIMIT, above).await, "{chain:?}");
                assert!(world.synced(3, chain) == 0, "that was no state sync");
            }
        }
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(4)).await, "{chain:?}");
        }
        assert_supply(&world);
    });
}

/// Power loss on every machine at many points while they save states and remove old blocks.
#[test]
fn pruning_survives_power_loss() {
    std::thread::scope(|scope| {
        for first in 0..4 {
            scope.spawn(move || (first..24).step_by(4).for_each(power_loss_while_pruning));
        }
    });
}

fn power_loss_while_pruning(seed: u64) {
    let (before, checkpoint) =
        deterministic::Runner::seeded(seed).start_and_recover(|context| async move {
            let world = world(&context).await;
            world.request(&arbitrage(110, 0));
            // One checkpoint after the other makes a file obsolete from here on.
            assert!(world.wait(Chain::A, LIMIT, |s, _| s.height >= 62).await);
            context.sleep(Duration::from_millis(170 * seed)).await;
            Chain::ALL.map(|chain| world.views(chain))
        });
    deterministic::Runner::from(checkpoint).start(|context| async move {
        let world = world(&context).await;
        world.request(&arbitrage(110, 1));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, settled(2)).await, "seed {seed} {chain:?}");
            let old = before[chain.index()].iter();
            let top = old.map(|(state, _)| state.height).max().unwrap();
            assert!(world.wait(chain, LIMIT, |s, _| s.height > top).await, "seed {seed}");
        }
        assert_supply(&world);
    });
}

/// The blocks that prove a join may be gone before its merge is settled.
#[test]
fn a_waiting_merge_survives_pruning_and_a_restart() {
    run(8, |context| async move {
        let mut world = world(&context).await;
        world.set_patience(Duration::from_secs(60));
        for i in 0..8 {
            world.stop(i).await;
        }
        for i in 0..5 {
            world.start(i).await;
        }
        world.request(&arbitrage(110, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| !s.locks.is_empty()).await);
        let joined = world.views(Chain::A)[0].0.height;
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.height > joined + 120).await);
        assert!(world.views(Chain::A).iter().all(|(s, _)| !s.locks.is_empty()), "still waiting");
        for i in 0..5 {
            assert!(!world.files(i, "chain_a-blocks").await.1, "already pruned");
            world.stop(i).await;
        }
        for i in 0..5 {
            world.start(i).await;
        }
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await, "locked forever");
    });
}

/// Chain A is 0..4 and chain B is 2..6. Both shared validators have to vote for a merge.
async fn half_shared(context: &Context) -> World {
    let u = users();
    let accounts = [BTreeMap::from([(u.pool.id(), 1000)]), BTreeMap::from([(u.maker.id(), 1000)])];
    let graph = Graph::with_few_shared(0..4, 2..6, 0).unwrap();
    let mut world = World::with_graph(context, accounts, Default::default(), graph, 6).await;
    for i in 0..6 {
        world.start(i).await;
    }
    world
}

#[test]
fn chains_that_share_half_of_their_validators_merge() {
    run(20, |context| async move {
        let world = half_shared(&context).await;
        let u = users();
        for nonce in 0..3 {
            world.request(&arbitrage(110, nonce));
            let id = arbitrage(110, nonce).id();
            for chain in Chain::ALL {
                let ran =
                    |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
                assert!(world.wait(chain, LIMIT, ran).await);
            }
        }
        assert!(world.views(Chain::A).iter().all(|(s, _)| s.balance(&u.pool.id()) == 700));
        assert_supply(&world);
    });
}

#[test]
fn half_shared_chains_release_locks_without_a_shared_validator() {
    run(21, |context| async move {
        let mut world = half_shared(&context).await;
        world.set_patience(Duration::from_secs(3));
        // Validator 2 belongs to both chains. Each still has a quorum without it.
        world.stop(2).await;
        world.request(&arbitrage(110, 0));
        let skipped = |s: &State, h: &History| {
            h.height >= 1
                && s.lane_height >= 1
                && s.closed() == h.closed
                && h.closed[0] == h.closed[1]
        };
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, |s, _| !s.locks.is_empty()).await, "{chain:?} joins");
            assert!(world.wait(chain, LIMIT, skipped).await, "{chain:?} gives up");
        }
        let id = arbitrage(110, 0).id();
        assert!(world.views(Chain::A).iter().all(|(_, h)| h.outcome(&id) != Some(true)));
        // Once it is back, the chains merge again.
        world.start(2).await;
        world.request(&arbitrage(110, 1));
        let id = arbitrage(110, 1).id();
        for chain in Chain::ALL {
            let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
            assert!(world.wait(chain, LIMIT, ran).await, "{chain:?} merges");
        }
        assert_supply(&world);
        let [a, b] = Chain::ALL.map(|c| world.views(c)[0].1.closed);
        assert_eq!(a, b);
    });
}

#[test]
fn half_shared_chains_release_locks_without_the_partner() {
    run(22, |context| async move {
        let mut world = half_shared(&context).await;
        // Chain B has no quorum without these. Chain A has all of its validators.
        for i in 4..6 {
            world.stop(i).await;
        }
        world.request(&arbitrage(110, 0));
        assert!(world.wait(Chain::A, LIMIT, |s, _| s.locks.len() == 3).await);
        assert!(world.wait(Chain::A, LIMIT, settled(1)).await);
        for i in 4..6 {
            world.start(i).await;
        }
        // Chain B never made its first join, and continues with the second one.
        let id = arbitrage(110, 0).id();
        for chain in Chain::ALL {
            let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
            assert!(world.wait(chain, LIMIT, ran).await, "{chain:?} merges");
        }
        assert_supply(&world);
    });
}

/// Stops a shared validator this many milliseconds after both chains joined, and returns whether chain B
/// had to give up its say.
fn stop_during_a_merge(seed: u64, after: u64) -> bool {
    let gave_up = Arc::new(AtomicBool::new(false));
    let seen = gave_up.clone();
    run(seed, |context| async move {
        let mut world = half_shared(&context).await;
        world.request(&arbitrage(110, 0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, |s, _| !s.locks.is_empty()).await, "{chain:?} joins");
        }
        context.sleep(Duration::from_millis(after)).await;
        // A merge takes the votes of both shared validators.
        world.stop(2).await;
        let id = arbitrage(110, 0).id();
        for _ in 0..1200 {
            let views = Chain::ALL.map(|chain| world.views(chain));
            if views.iter().flatten().any(|(state, _)| state.yielded()) {
                seen.store(true, Ordering::Relaxed);
            }
            if views.iter().flatten().all(|(state, _)| state.lane_height > 0) {
                break;
            }
            context.sleep(Duration::from_millis(100)).await;
        }
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, |s, _| s.lane_height > 0).await, "{chain:?}: {after}");
        }
        let views = Chain::ALL.map(|chain| world.views(chain));
        let ran: Vec<_> =
            views.iter().flatten().map(|(_, h)| h.outcome(&id) == Some(true)).collect();
        assert!(ran.iter().all(|r| *r == ran[0]), "{after}: {ran:?}");
        assert_supply(&world);
        // The chains go on together.
        world.start(2).await;
        world.request(&arbitrage(110, 1));
        let id = arbitrage(110, 1).id();
        for chain in Chain::ALL {
            let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
            assert!(world.wait(chain, LIMIT, ran).await, "{chain:?} merges");
        }
        assert_supply(&world);
    });
    gave_up.load(Ordering::Relaxed)
}

/// Without the second shared validator, only these chains themselves can settle it. If they are quick enough,
/// the merge still runs.
#[test]
fn chains_settle_a_merge_when_a_shared_validator_stops() {
    let gave_up: Vec<_> = [(30, 0), (100, 58), (30, 80), (30, 200)]
        .map(|(seed, after)| stop_during_a_merge(seed, after))
        .into();
    assert!(gave_up.contains(&true) && gave_up.contains(&false), "{gave_up:?}");
}

/// Chain B runs the merge, and then nobody can show chain A enough votes.
#[test]
fn a_chain_follows_what_its_partner_applied() {
    run(31, |context| async move {
        let mut world = half_shared(&context).await;
        world.request(&arbitrage(110, 0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, |s, _| !s.locks.is_empty()).await, "{chain:?} joins");
        }
        world.isolate(&[0, 1], true).await;
        assert!(world.wait(Chain::B, LIMIT, settled(1)).await);
        world.stop(2).await;
        world.isolate(&[0, 1], false).await;
        let id = arbitrage(110, 0).id();
        let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
        assert!(!world.wait(Chain::A, Duration::from_secs(5), ran).await, "the lane is stuck");
        assert!(world.wait(Chain::A, LIMIT, ran).await, "chain A runs it, too");
        let views = world.views(Chain::A);
        let u = users();
        assert!(views.iter().all(|(s, _)| s.balance(&u.pool.id()) == 900 && !s.yielded()));
        assert_supply(&world);
        world.start(2).await;
        world.request(&arbitrage(110, 1));
        let id = arbitrage(110, 1).id();
        for chain in Chain::ALL {
            let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
            assert!(world.wait(chain, LIMIT, ran).await, "{chain:?} merges");
        }
        assert_supply(&world);
    });
}

/// It gets the state of both chains, which is past what they settled themselves.
#[test]
fn a_validator_that_missed_an_exit_syncs() {
    run(30, |context| async move {
        let mut world = half_shared(&context).await;
        world.request(&arbitrage(110, 0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, |s, _| !s.locks.is_empty()).await, "{chain:?} joins");
        }
        world.stop(2).await;
        let over = |s: &State, _: &History| s.lane_height == 1 && s.locks.is_empty();
        for chain in Chain::ALL {
            assert!(world.wait(chain, 2 * LIMIT, over).await, "{chain:?} skips the merge");
        }
        context.sleep(Duration::from_secs(20)).await;
        world.start(2).await;
        for chain in Chain::ALL {
            // The first program may run by now.
            assert!(world.wait(chain, LIMIT, |s, _| s.lane_height > 0).await);
            assert!(world.synced(2, chain) > 0);
        }
        // Without it, no merge can commit.
        world.request(&arbitrage(110, 1));
        let id = arbitrage(110, 1).id();
        for chain in Chain::ALL {
            let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
            assert!(world.wait(chain, LIMIT, ran).await, "{chain:?} merges");
        }
        assert_supply(&world);
    });
}

/// Chain B gives up its say while chain A is down. Then every machine restarts, twice.
#[test]
fn waiting_chains_survive_restarts() {
    run(30, |context| async move {
        let mut world = half_shared(&context).await;
        world.request(&arbitrage(110, 0));
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, |s, _| !s.locks.is_empty()).await, "{chain:?} joins");
        }
        // Too late to skip the merge and too early to run it.
        world.stop(2).await;
        context.sleep(Duration::from_secs(30)).await;
        assert!(world.views(Chain::A).iter().all(|(s, _)| !s.locks.is_empty()));
        world.stop(0).await;
        assert!(world.wait(Chain::B, LIMIT, |s, _| s.yielded()).await);
        for i in [1, 3, 4, 5] {
            world.stop(i).await;
        }
        for i in [1, 3, 4, 5] {
            world.start(i).await;
        }
        context.sleep(Duration::from_secs(30)).await;
        let waits = |(s, _): &(State, History)| s.yielded() && !s.locks.is_empty();
        assert!(world.views(Chain::B).iter().all(waits), "chain B may not abort by itself");
        world.start(0).await;
        let over = |s: &State, _: &History| s.lane_height == 1 && s.locks.is_empty();
        for chain in Chain::ALL {
            assert!(world.wait(chain, LIMIT, over).await, "{chain:?} skips the merge");
        }
        // They read from their logs how the chains settled it.
        for i in [0, 1, 3, 4, 5] {
            world.stop(i).await;
        }
        for i in 0..6 {
            world.start(i).await;
        }
        // Programs that wait are only in memory.
        world.request(&arbitrage(110, 0));
        let id = arbitrage(110, 0).id();
        for chain in Chain::ALL {
            let ran = |s: &State, h: &History| h.outcome(&id) == Some(true) && s.locks.is_empty();
            assert!(world.wait(chain, LIMIT, ran).await, "{chain:?} merges");
        }
        assert_supply(&world);
        context.sleep(Duration::from_secs(30)).await;
        assert!(!world.merging(), "the connections close");
    });
}
