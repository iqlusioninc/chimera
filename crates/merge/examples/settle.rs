//! Two rollups whose committees confirm a merge before their L1 hears of it, one that the L1 has to end, and one that is
//! undone because it came too late. See `docs/rollups.md`. Everything runs in one process on a simulated network and clock.
//!
//! ```sh
//! cargo run --release -p chimera-merge --example settle
//! ```
use chimera_lane::keys::PrivateKey;
use chimera_lane::{Chain, Graph};
use chimera_merge::{
    market::Slot,
    rollup::L1,
    sim::World,
    tx::{Asset, MAX_EXPIRY, Op, Request, User as _, WITHDRAWN},
};
use commonware_cryptography::Signer as _;
use commonware_runtime::{
    Clock as _, Runner as _,
    deterministic::{self, Context},
};
use std::{collections::BTreeMap, time::Duration};

const STEP: Duration = Duration::from_millis(100);
/// Steps from one L1 block to the next, which is as long as on Ethereum.
const L1_BLOCK: u32 = 120;
/// How long a merge can run after its first join is proven.
const WAIT: Duration = Duration::from_secs(60);

#[derive(Clone, Copy, PartialEq)]
enum Case {
    Good,
    /// One of the shared validators does not vote on merges.
    Stuck,
    /// Nobody brings the blocks of rollup B to the L1.
    Late,
}

fn main() {
    println!("Both validators that the committees share vote:");
    run(Case::Good);
    println!("\nOne of them does not:");
    run(Case::Stuck);
    println!("\nBoth vote, but rollup B does not prove anything in time:");
    run(Case::Late);
}

/// Alice sends 100 to Bob on the other rollup, who withdraws them. In the other cases, they stay with Alice.
fn run(case: Case) {
    let stuck = case == Case::Stuck;
    deterministic::Runner::seeded(1).start(|context: Context| async move {
        let (alice, bob) = (PrivateKey::from_seed(100), PrivateKey::from_seed(101));
        let accounts = [BTreeMap::from([(alice.id(), 1000)]), BTreeMap::new()];
        let graph = Graph::with_few_shared(0..4, 2..6, 0).expect("valid overlap");
        let mut world = World::with_graph(&context, accounts, Default::default(), graph, 6).await;
        world.set_patience(Duration::from_secs(600));
        let l1 = L1::new();
        let mut operators = world.settle_on(&l1, WAIT, Duration::from_secs(3600));
        for i in 0..6 {
            match stuck && i == 2 {
                true => world.start_without_lane(i).await,
                false => world.start(i).await,
            }
        }
        world.l1_block(&l1, &mut operators, [0, 5]);
        context.sleep(Duration::from_secs(3)).await;

        let (from, payee) = (alice.id(), bob.id());
        let cross = Op::Cross { asset: Asset::A, to: Asset::B, from, payee, amount: 100 };
        world.request(&Request::sign(vec![cross], 0, MAX_EXPIRY, &[&alice, &bob]));
        let start = context.current();
        let mut said = Vec::new();
        let mut say = |what: &'static str| {
            if !said.contains(&what) {
                said.push(what);
                let since = context.current().duration_since(start).expect("time goes on");
                println!("{:6.1} s  {what}", since.as_secs_f64());
            }
        };
        let bobs = Slot::balance(Asset::B, Asset::A, &bob.id());
        let out = Slot::balance(Asset::B, Asset::A, &WITHDRAWN);
        let mut withdraws = false;
        for step in 1..=20 * L1_BLOCK {
            context.sleep(STEP).await;
            if step % L1_BLOCK == 0 {
                let up = case != Case::Late;
                world.l1_block_from(&l1, &mut operators, [Some(0), up.then_some(5)]);
            }
            let [a, b] = Chain::ALL.map(|chain| world.views(chain).swap_remove(0).0);
            if !a.locks.is_empty() {
                say("rollup A locks Alice's tokens");
            }
            if b.get(&bobs) == 100 {
                say("Bob has them on rollup B");
                if !withdraws {
                    withdraws = true;
                    let (from, to) = (bob.id(), WITHDRAWN);
                    let (chain, asset) = (Asset::B, Asset::A);
                    let op = Op::Move { chain, asset, from, to, amount: 100 };
                    world.request(&Request::sign(vec![op], 0, MAX_EXPIRY, &[&bob]));
                }
            }
            if b.get(&out) == 100 {
                say("Bob withdraws them");
            }
            let (deadline, decided, bridge, paid) = l1.call(|l1| {
                let paid = l1.pay(Asset::B, Asset::A, bob.id()).is_ok();
                (l1.deadline(), l1.decided(), l1.bridge(Asset::B, Asset::A), paid)
            });
            if deadline.is_some() {
                say("the L1 has a proof of a join, so the clock runs");
            }
            if decided > 0 && (bridge > 0 || paid) {
                say("the L1 runs the merge and moves the tokens behind it");
            } else if decided > 0 && case != Case::Good {
                say("the L1 skips the merge");
            }
            if paid {
                say("the L1 pays Bob");
                return;
            }
            if withdraws && b.from_l1() && b.get(&bobs) + b.get(&out) == 0 {
                say("rollup B undoes its blocks, and Bob has nothing");
            }
            if a.from_l1() && a.locks.is_empty() && (stuck || b.from_l1()) {
                say("Alice can use the tokens again");
                return;
            }
        }
        panic!("nothing more happened");
    });
}
