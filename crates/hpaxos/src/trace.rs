//! Records random runs, including malformed and equivocating messages. `proofs/compare.sh` replays
//! the record through the Lean model, so that the model and this crate cannot drift apart.
use crate::{Acceptor, Ballot, Body, Chain, Dag, Graph, Info, Message};
use std::fmt::Write as _;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}

/// How often each interesting outcome occurred.
#[derive(Debug, Default)]
struct Coverage {
    rejected: usize,
    repeated: usize,
    caught: usize,
    fresh_for_one_chain: usize,
    decided: [usize; 2],
}

/// The value that aborts, if the chains share few validators.
const ABORT: u64 = 0;

type Shape = ([usize; 2], [usize; 2], Option<usize>);

/// The graph, and what the model needs to build the same one.
fn build((a, b, survives): Shape) -> (Graph, String) {
    let graph = match survives {
        None => Graph::new(a[0]..a[1], b[0]..b[1]),
        Some(faults) => Graph::with_few_shared(a[0]..a[1], b[0]..b[1], faults),
    };
    let (graph, n) = (graph.unwrap(), a[1].max(b[1]));
    let text = format!("{n} {} {} {} {} {ABORT} {}", a[0], a[1], b[0], b[1], graph.needed());
    (graph, text)
}

struct Recorder {
    dag: Dag<u64>,
    text: String,
    coverage: Coverage,
}

impl Recorder {
    /// `one_round` decides at depth 1, which is unsafe, to compare the rules there too.
    fn begin(&mut self, shape: Shape, one_round: bool) {
        let (mut graph, text) = build(shape);
        if one_round {
            graph = graph.with_max_depth([1, 1]);
        }
        let [x, y] = Chain::ALL.map(|c| graph.max_depth(c));
        writeln!(self.text, "G {text} {} = {x} {y}", u8::from(one_round)).unwrap();
        self.dag = Dag::new(graph).aborting(ABORT);
    }

    fn insert(&mut self, message: Message<u64>) {
        write!(self.text, "M {} =", describe(&message)).unwrap();

        let id = message.id;
        let mut result = vec![];
        if self.dag.contains(&id) {
            self.coverage.repeated += 1;
            self.dag.insert(message).unwrap();
            result.push(2);
        } else if let Ok(info) = self.dag.insert(message).cloned() {
            result.push(1);
            result.extend(self.show(id, &info));
        } else {
            self.coverage.rejected += 1;
            result.push(0);
        }
        for chain in Chain::ALL {
            match self.dag.decision(chain) {
                Some(o) => result.extend([1, o.ballot.round, o.ballot.value]),
                None => result.push(0),
            }
        }
        writeln!(self.text, " {}", numbers(&result)).unwrap();
    }

    fn show(&mut self, id: u64, info: &Info<u64>) -> Vec<u64> {
        let all = self.dag.messages().iter().map(|m| m.id);
        let mut history: Vec<u64> = all.filter(|m| self.dag.precedes(m, &id)).collect();
        history.sort_unstable();
        let caught: Vec<u64> = info.caught.iter().map(|i| i as u64).collect();
        self.coverage.caught += usize::from(!caught.is_empty());
        self.coverage.fresh_for_one_chain += usize::from(info.fresh[0] != info.fresh[1]);
        let mut result = vec![history.len() as u64];
        result.extend(history);
        result.extend([info.ballot.round, info.ballot.value, caught.len() as u64]);
        result.extend(caught);
        result.extend(info.fresh.map(u64::from));
        result.extend(info.depth.map(u64::from));
        result
    }

    fn end(&mut self) {
        for chain in Chain::ALL {
            let decided = self.dag.decision(chain).is_some();
            self.coverage.decided[chain.index()] += usize::from(decided);
        }
    }
}

fn describe(message: &Message<u64>) -> String {
    let (proposal, ballot) = match message.body {
        Body::Proposal(ballot) => (1, ballot),
        Body::Vote => (0, Ballot { round: 0, value: 0 }),
    };
    let mut line = vec![message.id, message.signer as u64, proposal];
    line.extend([ballot.round, ballot.value, message.refs.len() as u64]);
    line.extend(&message.refs);
    numbers(&line)
}

fn numbers(list: &[u64]) -> String {
    list.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")
}

/// Who takes part in a run.
struct Cast {
    n: usize,
    /// Validators that ignore their own earlier messages.
    faulty: Vec<usize>,
    /// Validators currently sending. Leaving some out lets one chain get ahead of the other.
    active: Vec<usize>,
}

/// Usually a valid message, because most random votes would prove nothing.
fn random_message(r: &mut Rng, dag: &Dag<u64>, cast: &Cast, step: u64) -> Message<u64> {
    let mut message = attempt(r, dag, cast, step);
    for _ in 0..r.below(8) {
        if dag.evaluate(message.signer, message.body, &message.refs).is_ok() {
            break;
        }
        message = attempt(r, dag, cast, step);
    }
    message
}

fn attempt(r: &mut Rng, dag: &Dag<u64>, cast: &Cast, step: u64) -> Message<u64> {
    let all: Vec<u64> = dag.messages().iter().map(|m| m.id).collect();
    let signer = if r.below(60) == 0 { cast.n } else { cast.active[r.below(cast.active.len())] };
    let propose = all.is_empty() || r.below(12) == 0;
    let (keep, window) = (3 + r.below(3), 1 + r.below(14));
    let mut refs: Vec<u64> = if r.below(3) == 0 {
        all.clone()
    } else {
        all.iter().rev().take(window).filter(|_| r.below(6) < keep).copied().collect()
    };
    if !cast.faulty.contains(&signer) {
        // An honest validator references its own earlier messages.
        refs.extend(dag.messages().iter().filter(|m| m.signer == signer).map(|m| m.id));
    }
    if r.below(80) == 0 {
        refs.push(1 << 40); // Unknown.
    }
    refs.sort_unstable();
    refs.dedup();
    if r.below(80) == 0 {
        refs.reverse();
    }
    let body = if propose {
        let round = dag.highest_ballot().map_or(0, |b| b.round) + r.below(2) as u64;
        Body::Proposal(Ballot { round, value: r.below(2) as u64 })
    } else {
        Body::Vote
    };
    let repeat = r.below(80) == 0 && !all.is_empty();
    let id = if repeat { all[0] } else { (r.below(1 << 20) as u64) << 6 | step };
    Message { id, signer, body, refs }
}

#[test]
fn trace() {
    let shapes = [
        ([0, 4], [1, 5], None),
        ([0, 4], [0, 4], None),
        ([0, 5], [1, 7], None),
        ([0, 4], [1, 5], None),
        ([0, 7], [2, 9], None),
        ([0, 7], [2, 9], None),
        ([0, 4], [0, 7], None),
        ([0, 1], [0, 1], None),
        ([0, 2], [0, 5], None),
        ([0, 4], [2, 6], Some(0)),
        ([0, 4], [2, 6], Some(0)),
        ([0, 4], [1, 5], Some(1)),
        ([0, 7], [3, 10], Some(1)),
        ([0, 5], [3, 7], Some(0)),
    ];
    let dag = Dag::new(Graph::new(0..1, 0..1).unwrap());
    let mut recorder = Recorder { dag, text: String::new(), coverage: Coverage::default() };
    for seed in 0..4000 {
        let mut r = Rng(seed);
        let shape = shapes[r.below(shapes.len())];
        let (a, b, _) = shape;
        recorder.begin(shape, r.below(4) == 0);
        let n = a[1].max(b[1]);
        let faulty = (0..r.below(4)).map(|_| r.below(n)).collect();
        let mut cast = Cast { n, faulty, active: vec![] };
        for step in 0..45 {
            if step % 11 == 0 {
                let skipped = r.below(n);
                cast.active = (0..n).filter(|i| *i != skipped || n == 1).collect();
            }
            let message = random_message(&mut r, &recorder.dag, &cast, step);
            recorder.insert(message);
        }
        recorder.end();
    }
    let c = &recorder.coverage;
    let least =
        [c.rejected, c.repeated, c.caught, c.fresh_for_one_chain, c.decided[0], c.decided[1]];
    assert!(least.iter().all(|n| *n >= 25), "the traces miss cases: {c:?}");
    if let Some(dir) = std::env::var_os("CHIMERA_TRACE_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("voting"), recorder.text).unwrap();
    }
}

/// Records which votes an acceptor asks for. `trace` covers how it reads messages.
#[test]
fn trace_acceptors() {
    let shapes = [
        ([0, 4], [1, 5], None),
        ([0, 4], [0, 4], None),
        ([0, 5], [1, 7], None),
        ([0, 2], [0, 5], None),
        ([0, 4], [2, 6], Some(0)),
    ];
    let mut text = String::new();
    let (mut first, mut again, mut withheld, mut rejected, mut repeated) = (0, 0, 0, 0, 0);
    for seed in 0..1000 {
        let mut r = Rng(seed);
        let shape = shapes[r.below(shapes.len())];
        let (a, b, _) = shape;
        let n = a[1].max(b[1]);
        let me = r.below(n);
        let (graph, setup) = build(shape);
        writeln!(text, "A {setup} {me} =").unwrap();
        let mut acceptor = Acceptor::new(me, graph).aborting(ABORT);
        let faulty = (0..r.below(3)).map(|_| r.below(n)).collect();
        // Sometimes a vote of its own arrives from elsewhere, as when it replays a log.
        let active = (0..n).filter(|i| *i != me || r.below(4) == 0).collect();
        let cast = Cast { n, faulty, active };
        let (mut votes, mut round) = (0, 0);
        for step in 0..45 {
            if r.below(12) == 0 {
                let highest = acceptor.dag().highest_ballot().map_or(0, |b| b.round);
                round = round.max(highest + r.below(2) as u64);
                acceptor.enter(round);
            }
            // Not casting a vote at once is what a crash looks like.
            let message = match acceptor.poll() {
                Some(draft) if r.below(5) > 0 => {
                    if votes == 0 {
                        first += 1
                    } else {
                        again += 1
                    }
                    votes += 1;
                    let id = (r.below(1 << 20) as u64) << 6 | step;
                    Message { id, signer: me, body: Body::Vote, refs: draft.refs }
                }
                _ => random_message(&mut r, acceptor.dag(), &cast, step),
            };
            write!(text, "R {} {round} =", describe(&message)).unwrap();
            let known = acceptor.dag().contains(&message.id);
            let received = acceptor.receive(message);
            let result = match &received {
                _ if known => 2,
                Ok(_) => 1,
                Err(_) => 0,
            };
            rejected += usize::from(result == 0);
            repeated += usize::from(known);
            let tips = acceptor.proposal_refs();
            let mut line = vec![result, tips.len() as u64];
            line.extend(tips);
            let draft = acceptor.poll();
            if result == 1 {
                assert_eq!(received.unwrap(), draft);
                withheld += usize::from(draft.is_none());
            }
            match draft {
                Some(draft) => {
                    line.extend([1, draft.refs.len() as u64]);
                    line.extend(draft.refs);
                }
                None => line.push(0),
            }
            writeln!(text, " {}", numbers(&line)).unwrap();
        }
    }
    let least = [first, again, withheld, rejected, repeated];
    assert!(least.iter().all(|n| *n >= 25), "the traces miss cases: {least:?}");
    if let Some(dir) = std::env::var_os("CHIMERA_TRACE_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("acceptors"), text).unwrap();
    }
}
