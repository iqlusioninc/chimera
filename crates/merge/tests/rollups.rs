//! Two rollups with real validators, whose merges are decided on an L1.
use chimera_lane::keys::PrivateKey;
use chimera_lane::{Chain, Graph, Key};
use chimera_merge::{
    market::Slot,
    rollup::{L1, Operator, Refusal},
    sim::World,
    state::State,
    tx::{Asset, MAX_EXPIRY, Op, Request, Transfer, User as _, WITHDRAWN},
};
use commonware_cryptography::Signer as _;
use commonware_runtime::{
    Clock as _, Runner as _,
    deterministic::{self, Context},
};
use std::{collections::BTreeMap, time::Duration};

/// How long after the first proven join a merge can run.
const WAIT: Duration = Duration::from_secs(20);
const L1_BLOCK: Duration = Duration::from_secs(4);

fn alice() -> PrivateKey {
    PrivateKey::from_seed(100)
}

fn bob() -> PrivateKey {
    PrivateKey::from_seed(101)
}

/// Moves 100 of asset A from Alice on rollup A to Bob on rollup B.
fn crossing(nonce: u64) -> Request {
    let (from, payee) = (alice().id(), bob().id());
    let op = Op::Cross { asset: Asset::A, to: Asset::B, from, payee, amount: 100 };
    Request::sign(vec![op], nonce, MAX_EXPIRY, &[&alice(), &bob()])
}

/// Alice has 1000 A on rollup A.
async fn rollups(context: &Context, graph: Graph, count: usize) -> (World, L1, [Operator; 2]) {
    let accounts = [BTreeMap::from([(alice().id(), 1000)]), BTreeMap::new()];
    let mut world = World::with_graph(context, accounts, Default::default(), graph, count).await;
    let l1 = L1::new();
    let operators = world.settle_on(&l1, WAIT, Duration::from_secs(120));
    (world, l1, operators)
}

/// Makes L1 blocks until `done`, but not for more than three minutes.
async fn settle(
    context: &Context,
    (world, l1, operators, last): (&World, &L1, &mut [Operator; 2], usize),
    mut done: impl FnMut() -> bool,
) -> bool {
    for _ in 0..45 {
        world.l1_block(l1, operators, [0, last]);
        if done() {
            return true;
        }
        context.sleep(L1_BLOCK).await;
    }
    false
}

/// Bob uses what a merge brought before the L1 has heard of it.
#[test]
fn a_confirmed_merge_counts_before_the_l1_knows() {
    deterministic::Runner::seeded(1).start(|context| async move {
        let graph = Graph::new(0..7, 1..8).unwrap();
        let (mut world, l1, mut operators) = rollups(&context, graph, 8).await;
        for i in 0..8 {
            world.start(i).await;
        }
        world.l1_block(&l1, &mut operators, [0, 7]);
        world.request(&crossing(0));
        let bobs = |state: &State| state.get(&Slot::balance(Asset::B, Asset::A, &bob().id()));
        assert!(world.wait(Chain::B, Duration::from_secs(5), |s, _| bobs(s) == 100).await);
        // Bob pays Alice there, and withdraws the rest.
        let pay = |to, amount, nonce| {
            let from = bob().id();
            let op = Op::Move { chain: Asset::B, asset: Asset::A, from, to, amount };
            Request::sign(vec![op], nonce, MAX_EXPIRY, &[&alice(), &bob()])
        };
        world.request(&pay(alice().id(), 30, 0));
        world.request(&pay(WITHDRAWN, 70, 1));
        assert!(world.wait(Chain::B, Duration::from_secs(5), |s, _| bobs(s) == 0).await);
        l1.call(|l1| {
            assert_eq!(l1.decided(), 0);
            assert_eq!(l1.bridge(Asset::B, Asset::A), 0);
            assert_eq!(l1.pay(Asset::B, Asset::A, bob().id()), Err(Refusal::Nothing));
        });
        let paid = || l1.call(|l1| l1.pay(Asset::B, Asset::A, bob().id())) == Ok(70);
        assert!(settle(&context, (&world, &l1, &mut operators, 7), paid).await);
        l1.call(|l1| {
            assert_eq!(l1.bridge(Asset::A, Asset::A), 900);
            assert_eq!(l1.bridge(Asset::B, Asset::A), 30);
        });
        // The lane did it, and not the L1.
        for chain in Chain::ALL {
            assert!(world.views(chain).iter().all(|(s, _)| s.lane_height > 0 && !s.from_l1()));
        }
    });
}

/// Payments in the first asset of a rollup can go to the L1, too.
#[test]
fn payments_can_withdraw() {
    deterministic::Runner::seeded(2).start(|context| async move {
        let graph = Graph::new(0..7, 1..8).unwrap();
        let (mut world, l1, mut operators) = rollups(&context, graph, 8).await;
        for i in 0..8 {
            world.start(i).await;
        }
        world.l1_block(&l1, &mut operators, [0, 7]);
        world.transfer(Transfer::sign(&alice(), Asset::A, &WITHDRAWN, 10, 0));
        let paid = || l1.call(|l1| l1.pay(Asset::A, Asset::A, alice().id())) == Ok(10);
        assert!(settle(&context, (&world, &l1, &mut operators, 7), paid).await);
        assert_eq!(l1.call(|l1| l1.bridge(Asset::A, Asset::A)), 990);
    });
}

/// If the committees cannot agree, the L1 ends the merge for both at the deadline. Later they can go on.
#[test]
fn the_l1_unlocks_rollups_whose_lane_is_stuck() {
    deterministic::Runner::seeded(3).start(|context| async move {
        // Both shared validators have to vote for a merge, and one of them cannot.
        let graph = Graph::with_few_shared(0..4, 2..6, 0).unwrap();
        let (mut world, l1, mut operators) = rollups(&context, graph, 6).await;
        // The other one waits for it for longer than the L1 does.
        world.set_patience(Duration::from_secs(300));
        for i in [0, 1, 3, 4, 5] {
            world.start(i).await;
        }
        world.start_without_lane(2).await;
        world.l1_block(&l1, &mut operators, [0, 5]);
        world.request(&crossing(0));
        for chain in Chain::ALL {
            let locked = |s: &State, _: &_| !s.locks.is_empty();
            // Only rollup A has something to lock.
            assert!(chain == Chain::B || world.wait(chain, Duration::from_secs(5), locked).await);
        }
        let settled = |world: &World| {
            let done = |(s, _): &(State, _)| s.lane_height > 0 && s.locks.is_empty();
            Chain::ALL.iter().all(|chain| world.views(*chain).iter().all(done))
        };
        let all = || settled(&world);
        assert!(settle(&context, (&world, &l1, &mut operators, 5), all).await);
        for chain in Chain::ALL {
            assert!(world.views(chain).iter().all(|(s, _)| s.from_l1()), "{chain:?}");
        }
        assert_eq!(l1.call(|l1| l1.bridge(Asset::A, Asset::A)), 1000);
        // With its lane, they merge again.
        world.stop(2).await;
        world.start(2).await;
        world.request(&crossing(1));
        let ran = || l1.call(|l1| l1.bridge(Asset::B, Asset::A)) == 100;
        assert!(settle(&context, (&world, &l1, &mut operators, 5), ran).await);
        for chain in Chain::ALL {
            assert!(world.views(chain).iter().all(|(s, _)| !s.from_l1()), "{chain:?}");
        }
        assert!(l1.call(|l1| l1.decision(&Key { height: 1, parent: l1.origin() }).is_some()));
    });
}
