//! Model checks for `docs/rollups.md`: merges between two rollups that settle on the same L1.
//! Here rollups always wait for the L1. The proofs in `proofs/Rollup` also cover those that go on once a merge is confirmed.
//!
//! This is a model of a proposal. `src/rollup.rs` is a prototype, which differs in how a batch says what it applied.
//!
//! Alice has a token on rollup A. A merge moves it to Bob on rollup B. Anybody can put anything that the
//! contract accepts into the next L1 block, in any order, or leave it out. The L1 may also drop its last blocks, and
//! what was in them can come back later. The search covers every order of events up to a number of L1 blocks.
//!
//! Three things keep it small, and leave nothing out:
//!
//! - The L1 pays a withdrawal as soon as it is proven. That a bridge is short only shows earlier then.
//! - A batch that only reads the L1, without any effect, is left out. It would only limit what the next one can read.
//! - What cannot matter any more is forgotten: blocks that are too old, and what was in blocks that cannot
//!   be dropped, except for what rollups read.
//!
//! What it does leave out: rollups never read an L1 block older than the last three. There is at most one reorg, and a rollup
//! gives up unproven batches at most once.
//!
//! ```sh
//! cargo run --release -p chimera-merge --example rollup
//! ```
use std::{
    collections::{HashSet, VecDeque},
    fmt,
    hash::{BuildHasher as _, BuildHasherDefault, DefaultHasher, Hash},
    process::ExitCode,
    rc::Rc,
    thread,
};

const A: usize = 0;
const B: usize = 1;
const NAMES: [&str; 2] = ["A", "B"];
/// Merges that the rollups can try, one after the other.
const SLOTS: usize = 2;
/// L1 blocks between the first proven join and the deadline.
const WAIT: u8 = 2;
/// How many L1 blocks a reorg can drop.
const DEPTH: usize = 2;
/// Alice's tokens at the start.
const TOKENS: u8 = 1;

/// The rules under test. All of them hold in the proposal.
#[derive(Clone, Copy)]
struct Rules {
    /// A merge that nobody ran by its deadline counts as skipped.
    deadline: bool,
    /// The contract refuses to run a merge at the deadline or later.
    punctual: bool,
    /// A rollup only counts time by the L1 block that it has read.
    l1_time: bool,
    /// The contract refuses batches that read an L1 block which is not on the chain any more.
    canonical: bool,
    /// The contract only runs a merge if both joins are proven.
    proven: bool,
    /// Running a merge also moves the tokens behind it from one bridge to the other.
    backing: bool,
    /// Who leaves a dead rollup gets what the last merge made of its accounts, and waits if it is undecided.
    careful_exit: bool,
}

const PROPOSAL: Rules = Rules {
    deadline: true,
    punctual: true,
    l1_time: true,
    canonical: true,
    proven: true,
    backing: true,
    careful_exit: true,
};

/// How much can happen.
#[derive(Clone, Copy)]
struct Limits {
    blocks: u8,
    reorgs: u8,
    /// How often a rollup can give up batches that it did not prove.
    reverts: u8,
}

/// What the contract knows of one merge.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default, Debug)]
struct Slot {
    deadline: Option<u8>,
    /// The balances that the joins locked, if the merge ran.
    ran: Option<[u8; 2]>,
}

/// The state of a rollup after a batch.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default, Debug)]
struct Rollup {
    /// The last L1 block that it has read.
    origin: u8,
    /// Merges that it has applied, and whether each of them ran.
    closed: u8,
    ran: [bool; SLOTS],
    /// Whether it has joined the next one. Its account is locked then.
    open: bool,
    balance: u8,
    /// Tokens withdrawn to the L1.
    out: u8,
}

/// A batch as the sequencer signed it, with proof that `after` follows from the rest.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct Batch {
    chain: usize,
    before: Rollup,
    /// What it read on the L1.
    read: [Slot; SLOTS],
    after: Rollup,
}

/// The contracts after an L1 block.
#[derive(Clone, PartialEq, Eq, Hash)]
struct L1 {
    slots: [Slot; SLOTS],
    posted: [Rollup; 2],
    proven: [Rollup; 2],
    /// Tokens in the bridge of each rollup.
    bridge: [u8; 2],
    /// Whether the rollup is dead, and its users have left it.
    left: [bool; 2],
    /// A bridge did not have what it owed.
    short: bool,
    /// The batches in this block, in case it is dropped.
    batches: Vec<Batch>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct World {
    /// Number of the block that is being built. It is also its time.
    time: u8,
    /// The latest blocks. The last one is not finished.
    blocks: Vec<L1>,
    /// Batches from dropped blocks.
    dropped: Vec<Batch>,
    reorgs: u8,
    /// How often a rollup gave up batches.
    reverts: u8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Act {
    Nothing,
    Join,
    Withdraw,
}

#[derive(Clone, Copy)]
enum Event {
    Block,
    Reorg(usize),
    Batch(usize, u8, Act),
    Again(usize),
    Prove(usize),
    /// The rollup gives up batches that it did not prove.
    Revert(usize),
    Run(usize),
    Leave(usize),
}

impl fmt::Display for Event {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Block => write!(f, "| "),
            Self::Reorg(n) => write!(f, "the L1 drops {n} | "),
            Self::Batch(c, origin, act) => {
                let act = match act {
                    Act::Nothing => "",
                    Act::Join => " and joins",
                    Act::Withdraw => " and withdraws",
                };
                write!(f, "{} reads block {origin}{act}, ", NAMES[c])
            }
            Self::Again(c) => write!(f, "a dropped batch of {} comes back, ", NAMES[c]),
            Self::Prove(c) => write!(f, "{} proves, ", NAMES[c]),
            Self::Revert(c) => write!(f, "{} reverts, ", NAMES[c]),
            Self::Run(k) => write!(f, "merge {k} runs, "),
            Self::Leave(c) => write!(f, "users leave {}, ", NAMES[c]),
        }
    }
}

impl Rules {
    /// What became of a merge, if that is settled for good at this time.
    fn outcome(&self, slot: &Slot, time: u8) -> Option<bool> {
        if slot.ran.is_some() {
            return Some(true);
        }
        slot.deadline.filter(|at| self.deadline && *at <= time).map(|_| false)
    }

    /// Applies all settled merges.
    fn settle(&self, chain: usize, mut r: Rollup, slots: &[Slot; SLOTS], time: u8) -> Rollup {
        while let Some(slot) = slots.get(r.closed as usize) {
            let Some(ran) = self.outcome(slot, time) else { break };
            if let Some(locked) = slot.ran {
                r.balance = if chain == A { locked[A] - 1 } else { locked[B] + 1 };
            }
            r.ran[r.closed as usize] = ran;
            r.closed += 1;
            r.open = false;
        }
        r
    }

    /// The deadline starts when the contract first sees a join.
    fn note(&self, l1: &mut L1, r: Rollup, time: u8) {
        if r.open && self.deadline {
            l1.slots[r.closed as usize].deadline.get_or_insert(time + WAIT);
        }
    }
}

impl World {
    fn start() -> Self {
        let mut rollups = [Rollup::default(); 2];
        rollups[A].balance = TOKENS;
        let l1 = L1 {
            slots: Default::default(),
            posted: rollups,
            proven: rollups,
            bridge: [TOKENS, 0],
            left: [false; 2],
            short: false,
            batches: vec![],
        };
        // One finished block that the rollups can read.
        Self { time: 1, blocks: vec![l1.clone(), l1], dropped: vec![], reorgs: 0, reverts: 0 }
    }

    fn now(&self) -> &L1 {
        self.blocks.last().expect("never empty")
    }

    /// The finished blocks that are still on the chain, with their numbers.
    fn finished(&self) -> impl Iterator<Item = (u8, &L1)> {
        let first = self.time + 1 - self.blocks.len() as u8;
        (first..self.time).zip(&self.blocks)
    }

    fn next(&self, rules: &Rules, limits: Limits, out: &mut Vec<(Event, Self)>) {
        let (l1, time, start) = (self.now(), self.time, out.len());
        if time < limits.blocks {
            let mut next = self.clone();
            next.time += 1;
            next.blocks.push(L1 { batches: vec![], ..l1.clone() });
            out.push((Event::Block, next));
        }
        for depth in 1..=DEPTH.min(self.blocks.len() - 2) {
            if self.reorgs == limits.reorgs {
                break;
            }
            // The block that is being built is lost, too. The one at `keep` is built again, but empty.
            let mut next = self.clone();
            let gone = next.blocks.split_off(self.blocks.len() - depth);
            let keep = next.blocks.last().expect("one is left").clone();
            next.dropped.extend(gone.iter().flat_map(|block| &block.batches));
            next.dropped.sort_unstable();
            next.dropped.dedup();
            next.blocks.push(L1 { batches: vec![], ..keep });
            next.time = time + 1 - depth as u8;
            next.reorgs += 1;
            out.push((Event::Reorg(depth), next));
        }
        let mut put = |event, l1: L1| {
            let mut next = self.clone();
            *next.blocks.last_mut().expect("never empty") = l1;
            out.push((event, next));
        };
        for chain in [A, B].into_iter().filter(|c| !l1.left[*c]) {
            let before = l1.posted[chain];
            let mut post = |event, batch: Batch| {
                let mut l1 = l1.clone();
                l1.posted[chain] = batch.after;
                l1.batches.push(batch);
                l1.batches.sort_unstable();
                l1.batches.dedup();
                if !rules.proven {
                    rules.note(&mut l1, batch.after, time);
                }
                put(event, l1);
            };
            for (origin, block) in self.finished().filter(|(n, _)| *n >= before.origin) {
                let clock = if rules.l1_time { origin } else { time };
                let read = Rollup { origin, ..before };
                let read = rules.settle(chain, read, &block.slots, clock);
                for act in [Act::Nothing, Act::Join, Act::Withdraw] {
                    let mut after = read;
                    match act {
                        _ if after.open && act != Act::Nothing => continue,
                        Act::Nothing if after.closed == before.closed => continue,
                        Act::Nothing => {}
                        Act::Join if after.closed as usize == SLOTS => continue,
                        Act::Join if chain == A && after.balance == 0 => continue,
                        Act::Join => after.open = true,
                        Act::Withdraw if after.balance == 0 => continue,
                        Act::Withdraw => {
                            after.balance -= 1;
                            after.out += 1;
                        }
                    }
                    let batch = Batch { chain, before, read: block.slots, after };
                    post(Event::Batch(chain, origin, act), batch);
                }
            }
            for batch in self.dropped.iter().filter(|b| b.chain == chain && b.before == before) {
                let mut blocks = self.finished();
                let same = |(n, l1): (u8, &L1)| n == batch.after.origin && l1.slots == batch.read;
                if !rules.canonical || blocks.any(same) {
                    post(Event::Again(chain), *batch);
                }
            }
            if l1.proven[chain] != l1.posted[chain] {
                let mut done = l1.clone();
                done.proven[chain] = l1.posted[chain];
                done.pay(chain, l1.posted[chain].out - l1.proven[chain].out);
                rules.note(&mut done, l1.posted[chain], time);
                put(Event::Prove(chain), done);
            }
            let last = l1.proven[chain];
            let mut rest = last;
            if rules.careful_exit {
                rest = rules.settle(chain, last, &l1.slots, time);
            }
            if !rest.open || !rules.careful_exit {
                let mut l1 = l1.clone();
                l1.left[chain] = true;
                rest.out += rest.balance;
                (rest.balance, rest.open) = (0, false);
                (l1.posted[chain], l1.proven[chain]) = (rest, rest);
                l1.pay(chain, rest.out - last.out);
                put(Event::Leave(chain), l1);
            }
        }
        for chain in [A, B].into_iter().filter(|_| self.reverts < limits.reverts) {
            if l1.proven[chain] != l1.posted[chain] {
                let mut next = self.clone();
                let l1 = next.blocks.last_mut().expect("never empty");
                l1.posted[chain] = l1.proven[chain];
                next.reverts += 1;
                out.push((Event::Revert(chain), next));
            }
        }
        let mut put = |event, l1: L1| {
            let mut next = self.clone();
            *next.blocks.last_mut().expect("never empty") = l1;
            out.push((event, next));
        };
        for k in 0..SLOTS {
            let joins = if rules.proven { l1.proven } else { l1.posted };
            let ready = joins.iter().all(|r| r.open && r.closed as usize == k);
            let late = l1.slots[k].deadline.is_some_and(|at| at <= time);
            if ready && l1.slots[k].ran.is_none() && !(rules.punctual && late) {
                let mut l1 = l1.clone();
                l1.slots[k].ran = Some(joins.map(|r| r.balance));
                if rules.backing {
                    l1.pay(A, 1);
                    l1.bridge[B] += 1;
                }
                put(Event::Run(k), l1);
            }
        }
        out[start..].iter_mut().for_each(|(_, next)| next.forget(limits));
    }

    /// Forgets what cannot matter any more.
    fn forget(&mut self, limits: Limits) {
        let last = self.blocks.len() - 1;
        let extra = last.saturating_sub(DEPTH + 1);
        self.blocks.drain(..extra);
        let last = last - extra;
        let end = if self.reorgs < limits.reorgs { last.saturating_sub(DEPTH) } else { last };
        for block in &mut self.blocks[..end] {
            *block = L1 { slots: block.slots, ..World::start().blocks.remove(0) };
        }
        if self.reorgs == limits.reorgs {
            self.blocks[last].batches.clear();
        }
        // A rollup never goes back behind what is proven.
        let proven = self.now().proven;
        let old = |b: &Batch| {
            let r = proven[b.chain];
            (b.before.closed, b.before.out) < (r.closed, r.out) || b.before.out < r.out
        };
        self.dropped.retain(|b| !old(b));
    }

    /// What is wrong here, if anything.
    fn broken(&self, rules: &Rules) -> Option<&'static str> {
        let l1 = self.now();
        let [a, b] = &l1.posted;
        let both = a.closed.min(b.closed) as usize;
        if a.ran[..both] != b.ran[..both] {
            return Some("one rollup runs the merge, the other skips it");
        }
        if l1.short {
            return Some("a bridge cannot pay what it owes");
        }
        if a.closed == b.closed && a.balance + a.out + b.balance + b.out != TOKENS {
            return Some("tokens appear or disappear");
        }
        // A rollup and the L1 are enough to end every lock. The other rollup does nothing.
        for chain in [A, B].into_iter().filter(|c| l1.posted[*c].open) {
            let (mut l1, r) = (l1.clone(), l1.posted[chain]);
            rules.note(&mut l1, r, self.time);
            let later =
                l1.slots[r.closed as usize].deadline.map_or(u8::MAX, |at| at.max(self.time));
            if rules.settle(chain, r, &l1.slots, later).open {
                return Some("a rollup cannot unlock without its partner");
            }
        }
        None
    }
}

impl L1 {
    fn pay(&mut self, chain: usize, tokens: u8) {
        self.short |= self.bridge[chain] < tokens;
        self.bridge[chain] = self.bridge[chain].saturating_sub(tokens);
    }
}

/// How a state came about.
struct Step(Event, Option<Rc<Step>>);

#[derive(Default)]
struct Findings {
    states: usize,
    broken: Option<(&'static str, String)>,
    /// How often something interesting was over, so that the check is not about nothing: both ran the merge, both
    /// skipped one, a merge ran after a reorg, one ran after another was skipped, users left a rollup that had not
    /// applied a merge that ran.
    seen: [usize; 5],
}

impl Findings {
    fn summary(&self) -> String {
        let [ran, skipped, reorg, second, left] = self.seen;
        format!(
            "Both ran a merge in {ran}, also after a reorg in {reorg}, skipped one in {skipped}, then ran the \
             next in {second}. Users left before their rollup applied one in {left}"
        )
    }
}

/// Visits everything that can happen. With `trace` it goes by the number of steps, so that it finds the shortest way
/// to break the rules, and remembers how it got there. That needs much more memory.
fn check(rules: &Rules, limits: Limits, trace: bool) -> Findings {
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    // Two hashes, because the states themselves need too much memory.
    let short = |w: &World| (hasher.hash_one(w), hasher.hash_one((w, 1u8)));
    let mut found = Findings::default();
    let start = World::start();
    let mut seen = HashSet::from([short(&start)]);
    let mut todo: VecDeque<(World, Option<Rc<Step>>)> = VecDeque::from([(start, None)]);
    let mut next = Vec::new();
    while let Some((world, path)) = if trace { todo.pop_front() } else { todo.pop_back() } {
        found.states += 1;
        if let Some(why) = world.broken(rules) {
            let (mut events, mut at) = (Vec::new(), path.as_ref());
            while let Some(step) = at {
                events.push(step.0.to_string());
                at = step.1.as_ref();
            }
            found.broken = Some((why, events.into_iter().rev().collect()));
            return found;
        }
        let l1 = world.now();
        let all = |f: &dyn Fn(&Rollup) -> bool| l1.posted.iter().all(f);
        found.seen[0] += usize::from(all(&|r| r.ran.contains(&true)));
        found.seen[1] += usize::from(all(&|r| r.closed > 0 && !r.ran[0]));
        found.seen[2] += usize::from(world.reorgs > 0 && all(&|r| r.ran.contains(&true)));
        found.seen[3] += usize::from(all(&|r| r.ran == [false, true]));
        world.next(rules, limits, &mut next);
        for (event, world) in next.drain(..) {
            if let Event::Leave(c) = event {
                found.seen[4] += usize::from(l1.proven[c].ran != world.now().proven[c].ran);
            }
            if seen.insert(short(&world)) {
                todo.push_back((world, trace.then(|| Rc::new(Step(event, path.clone())))));
            }
        }
    }
    found
}

fn main() -> ExitCode {
    let only = std::env::args().nth(1).unwrap_or_default();
    let some = Limits { blocks: 5, reorgs: 1, reverts: 1 };
    let long = |blocks, reorgs, reverts| Limits { blocks, reorgs, reverts };
    let cases = [
        ("proposal", PROPOSAL, long(3, 1, 1), None),
        ("proposal, reorg", PROPOSAL, long(4, 1, 0), None),
        ("proposal, revert", PROPOSAL, long(8, 0, 1), None),
        ("proposal, longer", PROPOSAL, long(10, 0, 0), None),
        // These take minutes, so they only run if named.
        ("deep", PROPOSAL, long(4, 1, 1), None),
        ("deep, reorg", PROPOSAL, long(6, 1, 0), None),
        ("no deadline", Rules { deadline: false, ..PROPOSAL }, some, Some("unlock")),
        ("merges may run late", Rules { punctual: false, ..PROPOSAL }, some, Some("other skips")),
        ("own clock", Rules { l1_time: false, ..PROPOSAL }, some, Some("other skips")),
        ("reorgs are ignored", Rules { canonical: false, ..PROPOSAL }, some, Some("pay")),
        ("joins need no proof", Rules { proven: false, ..PROPOSAL }, some, Some("pay")),
        ("the backing stays", Rules { backing: false, ..PROPOSAL }, some, Some("pay")),
        ("exits ignore merges", Rules { careful_exit: false, ..PROPOSAL }, some, Some("pay")),
    ];
    let wanted =
        |name: &str| if only.is_empty() { !name.starts_with("deep") } else { name.contains(&only) };
    let cases: Vec<_> = cases.into_iter().filter(|(name, ..)| wanted(name)).collect();
    let mut good = true;
    thread::scope(|scope| {
        let threads: Vec<_> = cases
            .iter()
            .map(|(_, rules, limits, expect)| {
                scope.spawn(move || check(rules, *limits, expect.is_some()))
            })
            .collect();
        for ((name, _, limits, expect), thread) in cases.iter().zip(threads) {
            let found = thread.join().expect("no panic");
            let ok = match (expect, &found.broken) {
                (None, None) => {
                    // A second merge needs more blocks.
                    let must = [true, true, limits.reorgs > 0, limits.blocks > 4, true];
                    found.seen.iter().zip(must).all(|(n, must)| *n > 0 || !must)
                }
                (Some(part), Some((why, _))) => why.contains(part),
                _ => false,
            };
            good &= ok;
            let Limits { blocks, reorgs, reverts } = limits;
            println!(
                "{} {name:20} {blocks} blocks, {reorgs} reorgs, {reverts} reverts {:>10} states",
                if ok { "ok " } else { "BAD" },
                found.states
            );
            match found.broken {
                Some((why, how)) => println!("      {why}: {how}"),
                None => println!("      nothing wrong. {}", found.summary()),
            }
        }
    });
    if good { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
