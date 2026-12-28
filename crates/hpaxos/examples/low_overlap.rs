//! Model checks for `docs/low-overlap.md`: merges between chains that share too few validators for today's rule.
//!
//! Covers every order of events in small networks. This is a model of the proposed rules, not of the code in this
//! crate, which does not have them yet.
//!
//! Three things keep it small, and leave nothing out, because more votes never take a quorum away:
//!
//! - Votes on a ballot only depend on it and on earlier ones. So all of them come before those on the next ballot.
//! - A first vote never keeps a validator from anything. So whoever can cast one does. Later votes bind, so there it
//!   tries both.
//! - What the chains write into their own blocks does not change votes. So that is checked afterwards, for each set of
//!   decisions that votes can lead to.
//!
//! ```sh
//! cargo run --release -p chimera-hpaxos --example low_overlap
//! ```
use std::{
    collections::{BTreeSet, HashSet},
    fmt,
    process::ExitCode,
    thread,
};

const A: usize = 0;
const B: usize = 1;
/// Position of the shared validators, after those of A alone and B alone.
const SHARED: usize = 2;
/// Most honest validators of all kinds together.
const MOST: usize = 12;

/// What a ballot proposes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Value {
    Commit,
    Abort,
    /// If an abort names what it releases, there is more than one.
    OtherAbort,
}
use Value::{Abort, Commit, OtherAbort};
const VALUES: [Value; 3] = [Commit, Abort, OtherAbort];

/// How many votes decide.
#[derive(Clone, Copy)]
enum Rule {
    /// `n - f` of the chain. To commit, also this many shared validators. Zero is today's rule.
    Commits(usize),
    /// Shared validators have this many votes in both chains, others have one.
    Boost(usize),
}

/// How a chain can close a merge that the validators of both do not decide.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exit {
    /// Not at all.
    Never,
    /// B gives up its say. Then A decides for both.
    Yield,
    /// A chain just aborts, for example after some time.
    Alone,
    /// Like `Yield`, but B does not wait for what A says.
    Hasty,
}

/// A network. Validators of a kind are interchangeable.
#[derive(Clone, Copy)]
struct Net {
    /// Validators of A alone, B alone, and both.
    size: [usize; 3],
    faulty: [usize; 3],
    rule: Rule,
    ballots: usize,
}

/// Votes of one honest validator, some bits for each ballot.
type Votes = u32;
const BITS: usize = 6;
/// A first vote. It respects what either chain may have decided.
const FIRST: u32 = 1;
/// A first vote that only respects chain A, after evidence that the partner is captured.
const FIRST_A: u32 = 2;
/// Saw a quorum of A, or of B, with first votes.
const SECOND: [u32; 2] = [4, 8];
/// Saw a quorum of A with second votes.
const THIRD: u32 = 16;

/// Votes of honest validators, sorted within each kind, on the ballots until now.
#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    votes: [Votes; MOST],
    ballots: usize,
}

/// Which values the votes decided, for A and for B.
type Decided = [[bool; 3]; 2];

/// What the two chains wrote into their own blocks.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Blocks {
    closed: [Option<Value>; 2],
    yielded: bool,
}

impl Net {
    fn members(&self, chain: usize) -> usize {
        self.size[chain] + self.size[SHARED]
    }

    fn faults(&self, chain: usize) -> usize {
        (self.members(chain) - 1) / 3
    }

    fn honest(&self, kind: usize) -> std::ops::Range<usize> {
        let count = |k: usize| self.size[k] - self.faulty[k];
        let start = (0..kind).map(count).sum();
        start..start + count(kind)
    }

    /// Whether that many validators of the chain alone, and shared ones, decide.
    fn enough(&self, chain: usize, value: Value, own: usize, shared: usize) -> bool {
        match self.rule {
            Rule::Commits(more) => {
                own + shared >= self.members(chain) - self.faults(chain)
                    && (value != Commit || shared >= more)
            }
            Rule::Boost(times) => {
                let total = self.size[chain] + times * self.size[SHARED];
                own + times * shared >= total - (total - 1) / 3
            }
        }
    }

    /// Shared validators that may be faulty before the chains can disagree.
    fn margin(&self) -> Option<usize> {
        let Rule::Commits(more) = self.rule else { return None };
        // A quorum of either chain that aborts misses at most `f` shared ones, and one that commits misses fewer.
        let shared = self.size[SHARED];
        let misses = |chain| self.faults(chain).min(shared);
        let commits = |chain| misses(chain).min(shared - more);
        let missed = (misses(A) + commits(B)).max(misses(B) + commits(A));
        (shared.checked_sub(missed)?).checked_sub(1)
    }
}

/// A network with the values of its ballots, in the order of the ballots.
struct Run {
    net: Net,
    values: Vec<Value>,
    exit: Exit,
    /// B is captured. Only what A does matters.
    captured: bool,
    /// Decide without third votes.
    early: bool,
}

fn has(votes: Votes, ballot: usize, kinds: u32) -> bool {
    votes >> (ballot * BITS) & kinds != 0
}

/// Highest ballot with such a vote, counted from 1.
fn last(votes: Votes, ballots: usize, kinds: u32) -> usize {
    (1..=ballots).rev().find(|b| has(votes, b - 1, kinds)).unwrap_or(0)
}

#[derive(Default, Clone, Debug)]
struct Findings {
    states: usize,
    /// Both chains committed somewhere, so the check is not about nothing.
    commits: bool,
    aborts: bool,
    broken: Option<String>,
    /// What an honest quorum of A can do when everybody else is silent.
    alone: Alone,
    /// Whether the two chains can always close it without the shared validators.
    together: bool,
}

#[derive(Default, Clone, Copy, Debug)]
struct Alone {
    /// It could not close the merge, although nothing showed that a commit was possible.
    stuck_early: usize,
    /// It could not, because the partner may have committed.
    stuck_late: usize,
    /// It closed the merge differently from what the partner had decided.
    wrong: usize,
}

impl Run {
    fn count(&self, s: &State, kind: usize, ballot: usize, votes: u32) -> usize {
        self.net.honest(kind).filter(|i| has(s.votes[*i], ballot, votes)).count()
    }

    /// Whether a quorum can show such votes, with those of all faulty validators.
    fn quorum(&self, s: &State, chain: usize, ballot: usize, votes: u32) -> bool {
        let of = |kind| self.count(s, kind, ballot, votes) + self.net.faulty[kind];
        self.net.enough(chain, self.values[ballot], of(chain), of(SHARED))
    }

    /// First votes that count for a chain. Votes that ignore B carry the evidence against it.
    fn firsts(&self, chain: usize) -> u32 {
        if chain == A { FIRST | FIRST_A } else { FIRST }
    }

    fn decided(&self, s: &State, chain: usize, value: Value) -> bool {
        let votes = if self.captured && !self.early { THIRD } else { SECOND[chain] };
        (0..s.ballots).any(|b| self.values[b] == value && self.quorum(s, chain, b, votes))
    }

    /// Fewest faulty shared validators that a quorum needs to show such votes.
    fn fewest(&self, s: &State, chain: usize, ballot: usize, votes: u32) -> Option<usize> {
        let own = self.count(s, chain, ballot, votes) + self.net.faulty[chain];
        let shared = self.count(s, SHARED, ballot, votes);
        (0..=self.net.faulty[SHARED])
            .find(|more| self.net.enough(chain, self.values[ballot], own, shared + more))
    }

    /// Whether a quorum of B at `later` overrules what this validator knows of A at earlier ballots. If the validator
    /// saw second votes of a quorum of A for something else, it also sees which shared validators signed both.
    fn overrules(&self, s: &State, me: Votes, later: usize) -> bool {
        let Some(new) = self.fewest(s, B, later, FIRST) else { return false };
        let conflicts = (0..later).filter(|b| self.values[*b] != self.values[later]);
        conflicts.filter(|b| has(me, *b, THIRD)).all(|b| {
            let old = self.fewest(s, A, b, SECOND[A]).unwrap_or(0);
            let caught = (old + new).saturating_sub(self.net.faulty[SHARED]);
            caught <= self.net.margin().unwrap_or(0)
        })
    }

    /// Whether an honest validator can cast such a first vote. It knows its own votes, and may know anything that
    /// a quorum can show.
    fn may_start(&self, s: &State, me: Votes, ballot: usize, linked: bool) -> bool {
        let n = self.net.ballots;
        let [own, partner] = [last(me, n, SECOND[A]), last(me, n, SECOND[B])];
        // Its own vote for B does not count either once it knows that B is captured.
        if linked && self.captured && partner > own && !self.overrules(s, me, partner - 1) {
            return false;
        }
        let bound = if linked { own.max(partner) } else { own };
        let same = |b: usize| self.values[b] == self.values[ballot];
        bound == 0
            || same(bound - 1)
            || (bound..ballot).filter(|b| same(*b)).any(|b| {
                self.quorum(s, A, b, self.firsts(A))
                    || linked && self.quorum(s, B, b, FIRST) && self.overrules(s, me, b)
            })
    }

    /// Starts the next ballot. Everyone who can casts a first vote.
    fn start(&self, s: &State) -> State {
        let mut t = State { ballots: s.ballots + 1, ..s.clone() };
        for kind in [A, B, SHARED] {
            let range = self.net.honest(kind);
            for i in range.clone() {
                // One that respects both chains counts for both.
                let vote = if self.may_start(s, s.votes[i], s.ballots, true) {
                    FIRST
                } else if self.captured && self.may_start(s, s.votes[i], s.ballots, false) {
                    FIRST_A
                } else {
                    0
                };
                t.votes[i] |= vote << (s.ballots * BITS);
            }
            t.votes[range].sort_unstable();
        }
        t
    }

    fn next(&self, s: &State, out: &mut Vec<State>) {
        if s.ballots < self.net.ballots {
            out.push(self.start(s));
        }
        let Some(b) = s.ballots.checked_sub(1) else { return };
        for kind in [A, B, SHARED] {
            let range = self.net.honest(kind);
            for i in range.clone() {
                let me = s.votes[i];
                if i > range.start && s.votes[i - 1] == me {
                    continue; // The same as the last one.
                }
                let mut cast = |vote: u32| {
                    let mut t = s.clone();
                    t.votes[i] |= vote << (b * BITS);
                    t.votes[range.clone()].sort_unstable();
                    out.push(t);
                };
                for chain in [A, B].into_iter().filter(|c| kind == SHARED || kind == *c) {
                    if !has(me, b, SECOND[chain]) && self.quorum(s, chain, b, self.firsts(chain)) {
                        cast(SECOND[chain]);
                    }
                }
                if self.captured
                    && has(me, b, SECOND[A])
                    && !has(me, b, THIRD)
                    && self.quorum(s, A, b, SECOND[A])
                {
                    cast(THIRD);
                }
            }
        }
    }

    /// What the chains can write into their own blocks next.
    fn close(&self, blocks: Blocks, decided: Decided) -> Vec<Blocks> {
        let mut out = Vec::new();
        for chain in [A, B].into_iter().filter(|c| blocks.closed[*c].is_none()) {
            for value in VALUES {
                // What the partner wrote always counts. After B gave up its say, nothing else does.
                let follows = blocks.closed[1 - chain] == Some(value);
                let told = decided[chain][value as usize] && !(chain == B && blocks.yielded);
                let quits = value == Abort
                    && (self.exit == Exit::Alone
                        || blocks.yielded && (chain == A || self.exit == Exit::Hasty));
                if follows || told || quits {
                    let mut next = blocks;
                    next.closed[chain] = Some(value);
                    out.push(next);
                }
            }
        }
        let can = matches!(self.exit, Exit::Yield | Exit::Hasty) && blocks.closed[B].is_none();
        if can && !blocks.yielded {
            out.push(Blocks { yielded: true, ..blocks });
        }
        out
    }

    /// Everything that the chains can write, starting here.
    fn reach(&self, start: Blocks, decided: Decided) -> HashSet<Blocks> {
        let (mut seen, mut todo) = (HashSet::from([start]), vec![start]);
        while let Some(blocks) = todo.pop() {
            todo.extend(self.close(blocks, decided).into_iter().filter(|next| seen.insert(*next)));
        }
        seen
    }

    /// Checks the blocks of both chains. Returns whether they can always close the merge by themselves, even if no
    /// shared validator ever votes again.
    fn blocks(&self, decided: Decided) -> Result<bool, String> {
        let start = Blocks { closed: [None; 2], yielded: false };
        let all = self.reach(start, decided);
        let differ =
            |b: &&Blocks| b.closed.iter().all(Option::is_some) && b.closed[A] != b.closed[B];
        if let Some(blocks) = all.iter().find(differ) {
            return Err(if blocks.closed.contains(&Some(Commit)) {
                "one chain commits, the other aborts".into()
            } else {
                "the chains abort differently".into()
            });
        }
        let silent = [[false; 3]; 2];
        let done = |b: &Blocks| b.closed.iter().all(Option::is_some);
        Ok(all.iter().all(|b| self.reach(*b, silent).iter().any(done)))
    }

    fn broken(&self, decided: Decided) -> Option<String> {
        let chains = if self.captured { 1 } else { 2 };
        (0..chains)
            .find(|c| decided[*c].iter().filter(|d| **d).count() > 1)
            .map(|c| format!("chain {} contradicts itself", ["A", "B"][c]))
    }

    /// Lets an honest quorum of A finish by itself: `own` and `shared` validators talk to each other, everybody else
    /// is silent. A leader among them proposes what the newest quorum they know of requires, else to abort.
    fn alone(&self, s: &State, alone: &mut Alone) {
        let (own, shared) = (self.net.honest(A), self.net.honest(SHARED));
        let need = self.net.members(A) - self.net.faults(A);
        // The newest quorum that anybody could show them.
        let newest = (0..s.ballots)
            .rev()
            .find(|b| self.quorum(s, A, *b, self.firsts(A)) || self.quorum(s, B, *b, FIRST));
        let value = newest.map_or(Abort, |b| self.values[b]);
        // Who is there does not matter for that, only how many.
        for there in 0..=shared.len() {
            if own.len() + there < need {
                continue;
            }
            if !self.net.enough(A, value, own.len(), there) {
                if value == Commit { alone.stuck_late += 1 } else { alone.stuck_early += 1 }
            } else if !self.captured && VALUES.iter().any(|v| *v != value && self.decided(s, B, *v))
            {
                alone.wrong += 1;
            }
        }
    }

    fn check(&self) -> Findings {
        let mut found = Findings { together: true, ..Default::default() };
        let start = State { votes: [0; MOST], ballots: 0 };
        let mut seen = HashSet::from([start.clone()]);
        let (mut todo, mut next) = (vec![start], Vec::new());
        let mut outcomes = BTreeSet::new();
        while let Some(s) = todo.pop() {
            found.states += 1;
            let decided = [A, B].map(|chain| VALUES.map(|v| self.decided(&s, chain, v)));
            if outcomes.insert(decided) {
                found.commits |= decided[A][0];
                found.aborts |= decided[A][1];
                found.broken = self.broken(decided);
                if found.broken.is_none() && !self.captured {
                    match self.blocks(decided) {
                        Ok(together) => found.together &= together,
                        Err(why) => found.broken = Some(why),
                    }
                }
                if found.broken.is_some() {
                    return found;
                }
            }
            self.alone(&s, &mut found.alone);
            self.next(&s, &mut next);
            for t in next.drain(..) {
                if seen.insert(t.clone()) {
                    todo.push(t);
                }
            }
        }
        found
    }
}

/// What a case should show.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Expect {
    /// Chains agree, and an honest quorum of A can always finish alone.
    Free,
    /// Chains agree. A quorum of A can abort alone until a commit is possible. After that it may have to wait.
    Waits,
    /// Chains agree, but A cannot always abort alone, even early.
    Stuck,
    /// Something goes wrong.
    Breaks,
}

struct Case {
    name: &'static str,
    net: Net,
    exit: Exit,
    captured: bool,
    early: bool,
    /// How many different aborts there are.
    aborts: usize,
    expect: Expect,
}

impl fmt::Display for Net {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ([a, b, both], [fa, fb, fs]) = (self.size, self.faulty);
        write!(f, "{a}+{both}+{b}, faulty {fa}+{fs}+{fb}")
    }
}

impl Case {
    /// Runs it with every combination of values, and returns what it found, and whether that was expected.
    fn run(&self) -> (Findings, Expect) {
        let n = self.net.ballots;
        let mut all = Findings { together: true, ..Default::default() };
        let kinds = 1 + self.aborts;
        for which in 0..kinds.pow(n as u32) {
            let values = (0..n).map(|b| VALUES[which / kinds.pow(b as u32) % kinds]).collect();
            let Self { net, exit, captured, early, .. } = *self;
            let found = Run { net, values, exit, captured, early }.check();
            all.states += found.states;
            all.commits |= found.commits;
            all.aborts |= found.aborts;
            all.together &= found.together;
            all.alone.stuck_early += found.alone.stuck_early;
            all.alone.stuck_late += found.alone.stuck_late;
            all.alone.wrong += found.alone.wrong;
            if found.broken.is_some() {
                all.broken = found.broken;
                break;
            }
        }
        let expect = match &all {
            all if all.broken.is_some() || all.alone.wrong > 0 => Expect::Breaks,
            all if all.alone.stuck_early > 0 => Expect::Stuck,
            all if all.alone.stuck_late > 0 => Expect::Waits,
            _ => Expect::Free,
        };
        (all, expect)
    }
}

fn cases() -> Vec<Case> {
    let net = |size, faulty, rule, ballots| Net { size, faulty, rule, ballots };
    let case = |name, net, expect| Case {
        name,
        net,
        exit: Exit::Yield,
        captured: false,
        early: false,
        aborts: 1,
        expect,
    };
    let captured =
        |name, net, expect| Case { captured: true, exit: Exit::Never, ..case(name, net, expect) };
    let more = Rule::Commits;
    use Expect::{Breaks, Free, Stuck, Waits};
    vec![
        // Today's rule.
        case("today, enough overlap", net([1, 1, 3], [0, 0, 0], more(0), 3), Free),
        case("today, enough overlap, faults", net([1, 1, 3], [1, 1, 0], more(0), 3), Free),
        case("today, too little overlap", net([2, 2, 2], [0, 0, 0], more(0), 2), Breaks),
        // The proposal.
        case("half shared", net([2, 2, 2], [0, 0, 0], more(2), 3), Waits),
        case("half shared, faults", net([2, 2, 2], [1, 1, 0], more(2), 3), Free),
        case("half shared, one lies", net([2, 2, 2], [0, 0, 1], more(2), 2), Breaks),
        case("half shared, one too few", net([2, 2, 2], [0, 0, 0], more(1), 2), Breaks),
        case("4 of 7 shared, one lies", net([3, 3, 4], [1, 1, 1], more(4), 2), Waits),
        case("4 of 7 shared, one too few", net([3, 3, 4], [1, 1, 1], more(3), 2), Breaks),
        case("3 of 4 shared, one lies", net([1, 1, 3], [0, 0, 1], more(3), 3), Waits),
        case("same, with today's rule", net([1, 1, 3], [0, 0, 1], more(0), 2), Breaks),
        Case {
            aborts: 2,
            ..case("half shared, two aborts", net([2, 2, 2], [0, 0, 0], more(2), 3), Breaks)
        },
        Case {
            aborts: 2,
            ..case("today, two aborts", net([1, 1, 3], [1, 1, 0], more(0), 3), Free)
        },
        // Ways out.
        Case {
            exit: Exit::Never,
            ..case("half shared, no way out", net([2, 2, 2], [0, 0, 0], more(2), 3), Waits)
        },
        Case {
            exit: Exit::Alone,
            ..case("aborts after a while", net([2, 2, 2], [0, 0, 0], more(2), 2), Breaks)
        },
        Case {
            exit: Exit::Hasty,
            ..case("yields and aborts", net([2, 2, 2], [0, 0, 0], more(2), 2), Breaks)
        },
        // The partner is captured, with as many faults in A as it tolerates.
        captured("captured, today", net([1, 1, 3], [0, 1, 1], more(0), 3), Free),
        captured("captured, half shared", net([2, 2, 2], [0, 2, 1], more(2), 3), Waits),
        captured("captured, 3 of 4 shared", net([1, 1, 3], [0, 1, 1], more(3), 3), Waits),
        Case {
            early: true,
            ..captured("captured, two votes only", net([1, 1, 3], [0, 1, 1], more(0), 3), Breaks)
        },
        // More votes for shared validators instead.
        case("boost", net([2, 2, 2], [0, 0, 0], Rule::Boost(3), 2), Stuck),
        captured("boost, 3 of 10 lie", net([5, 5, 5], [0, 5, 3], Rule::Boost(3), 2), Breaks),
        captured("same, with the proposal", net([5, 5, 5], [0, 5, 3], more(5), 2), Waits),
    ]
}

fn main() -> ExitCode {
    let filter = std::env::args().nth(1).unwrap_or_default();
    let cases: Vec<_> = cases().into_iter().filter(|c| c.name.contains(&filter)).collect();
    let results: Vec<_> = thread::scope(|scope| {
        let threads: Vec<_> = cases.iter().map(|case| scope.spawn(|| case.run())).collect();
        threads.into_iter().map(|t| t.join().expect("no panic")).collect()
    });
    let mut good = true;
    println!("A alone + shared + B alone");
    for (case, (found, result)) in cases.iter().zip(results) {
        let mut ok = result == case.expect;
        if result != Expect::Breaks {
            ok &= found.commits && found.aborts;
            ok &= found.together == (case.exit == Exit::Yield || case.captured);
        }
        good &= ok;
        println!(
            "{} {:30} {:28} margin {:?} {:>9} states  {result:?}{}{}",
            if ok { "ok " } else { "BAD" },
            case.name,
            case.net.to_string(),
            case.net.margin(),
            found.states,
            found.broken.map(|b| format!(": {b}")).unwrap_or_default(),
            if found.alone.stuck_late > 0 {
                format!(", waits in {} cases", found.alone.stuck_late)
            } else {
                String::new()
            },
        );
    }
    if good { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
