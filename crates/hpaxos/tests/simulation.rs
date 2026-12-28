//! Randomized adversarial runs: arbitrary delays, equivocating voters and leaders, dead chains.
use chimera_hpaxos::*;
use std::collections::{BTreeMap, HashMap};

type D = u64;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

fn message(signer: usize, body: Body<D>, mut refs: Vec<D>) -> Message<D> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    refs.sort_unstable();
    refs.dedup();
    let mut h = DefaultHasher::new();
    signer.hash(&mut h);
    if let Body::Proposal(b) = body {
        (b.round, b.value).hash(&mut h);
    }
    refs.hash(&mut h);
    Message { id: h.finish(), signer, body, refs }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Honest,
    Dead,
    Byzantine,
}

/// The value that aborts, in networks with few shared validators.
const ABORT: D = 1;

struct Net {
    kinds: Vec<Kind>,
    nodes: Vec<Acceptor<D>>,
    /// Everything ever sent. Faulty validators know all of it.
    all: Dag<D>,
    inbox: Vec<Vec<Message<D>>>,
    waiting: Vec<BTreeMap<D, Message<D>>>,
    rng: Rng,
    votes: HashMap<usize, usize>,
    /// How often, in percent, correct leaders propose to abort if they are free to choose.
    aborts: usize,
}

impl Net {
    fn new(graph: &Graph, kinds: Vec<Kind>, seed: u64) -> Self {
        let n = kinds.len();
        Self {
            nodes: (0..n).map(|i| Acceptor::new(i, graph.clone()).aborting(ABORT)).collect(),
            all: Dag::new(graph.clone()).aborting(ABORT),
            inbox: vec![vec![]; n],
            waiting: vec![BTreeMap::new(); n],
            kinds,
            rng: Rng(seed),
            votes: HashMap::new(),
            aborts: 0,
        }
    }

    fn honest(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.kinds.len()).filter(|&i| self.kinds[i] == Kind::Honest)
    }

    fn send(&mut self, m: Message<D>, to: Option<&[usize]>) {
        self.all.insert(m.clone()).unwrap();
        for i in 0..self.kinds.len() {
            if self.kinds[i] == Kind::Honest && to.is_none_or(|t| t.contains(&i)) {
                self.inbox[i].push(m.clone());
            }
        }
    }

    /// Delivers one message; missing references are fetched, as a real node would.
    fn deliver(&mut self, i: usize, k: usize) {
        let m = self.inbox[i].swap_remove(k);
        self.waiting[i].insert(m.id, m);
        loop {
            let mut progressed = false;
            for id in self.waiting[i].keys().copied().collect::<Vec<_>>() {
                let m = self.waiting[i][&id].clone();
                match self.nodes[i].receive(m) {
                    Ok(draft) => {
                        self.waiting[i].remove(&id);
                        self.vote(i, draft);
                        progressed = true;
                    }
                    Err(InsertError::Missing(ids)) => {
                        for id in ids {
                            if !self.waiting[i].contains_key(&id) {
                                let m = self.all.get(&id).unwrap().0.clone();
                                self.waiting[i].insert(id, m);
                                progressed = true;
                            }
                        }
                    }
                    Err(e) => panic!("{e}"),
                }
            }
            if !progressed {
                return;
            }
        }
    }

    fn vote(&mut self, i: usize, mut draft: Option<Draft<D>>) {
        while let Some(d) = draft {
            let m = message(i, Body::Vote, d.refs);
            *self.votes.entry(i).or_default() += 1;
            draft = self.nodes[i].sent(m.clone()).unwrap();
            self.send(m, None);
        }
    }

    fn propose(&mut self, i: usize, round: u64, target: Chain) {
        let own = 1000 + self.rng.next() % 1000;
        if self.kinds[i] == Kind::Honest {
            let own = if self.rng.below(100) < self.aborts { ABORT } else { own };
            let value = self.nodes[i].dag().required_value(target).unwrap_or(own);
            let refs = self.nodes[i].proposal_refs();
            let m = message(i, Body::Proposal(Ballot { round, value }), refs);
            if self.all.evaluate(i, m.body, &m.refs).is_ok() {
                self.send(m, None);
            }
        } else if self.kinds[i] == Kind::Byzantine {
            // Two different values, each shown to a random subset first.
            let second = if self.aborts > 0 { ABORT } else { own + 5000 };
            for value in [own, second] {
                let refs = self.random_refs();
                let m = message(i, Body::Proposal(Ballot { round, value }), refs);
                let to: Vec<usize> =
                    (0..self.kinds.len()).filter(|_| self.rng.chance(50)).collect();
                if self.all.evaluate(i, m.body, &m.refs).is_ok() {
                    self.send(m, Some(&to));
                }
            }
        }
    }

    fn random_refs(&mut self) -> Vec<D> {
        let len = self.all.messages().len();
        let count = self.rng.below(6);
        // Prefer recent messages: they carry the useful quorums.
        (0..count.min(len))
            .map(|_| self.all.messages()[len - 1 - self.rng.below(len.min(14))].id)
            .collect()
    }

    /// A faulty validator signs a vote over any history that gives it a valid message.
    fn attack(&mut self) {
        let byz: Vec<usize> =
            (0..self.kinds.len()).filter(|&i| self.kinds[i] == Kind::Byzantine).collect();
        if byz.is_empty() || self.all.messages().is_empty() {
            return;
        }
        let i = byz[self.rng.below(byz.len())];
        for _ in 0..8 {
            let m = message(i, Body::Vote, self.random_refs());
            if !self.all.contains(&m.id) && self.all.evaluate(i, m.body, &m.refs).is_ok() {
                let to: Vec<usize> =
                    (0..self.kinds.len()).filter(|_| self.rng.chance(60)).collect();
                self.send(m, Some(&to));
                return;
            }
        }
    }

    /// Runs `rounds` leader rounds. Before `gst` most messages stay undelivered.
    fn run(&mut self, rounds: u64, gst: u64) {
        let n = self.kinds.len();
        for round in 1..=rounds {
            let stable = round > gst;
            if stable {
                self.drain();
                self.enter(round);
            }
            let target = Chain::ALL[self.rng.below(2)];
            self.propose((round as usize) % n, round, target);
            // Faulty validators keep interfering once the network is stable.
            let steps = self.rng.below(150);
            for _ in 0..steps {
                if self.rng.chance(15) {
                    self.attack();
                }
                let i = self.rng.below(n);
                if !self.inbox[i].is_empty() {
                    let k = self.rng.below(self.inbox[i].len());
                    self.deliver(i, k);
                }
            }
            if stable {
                self.drain();
            }
        }
    }

    fn enter(&mut self, round: u64) {
        for node in &mut self.nodes {
            node.enter(round);
        }
    }

    fn drain(&mut self) {
        while let Some(i) = (0..self.kinds.len()).find(|&i| !self.inbox[i].is_empty()) {
            let k = self.rng.below(self.inbox[i].len());
            self.deliver(i, k);
        }
    }

    /// Every decision honest members of `chain` reached.
    fn decisions(&self, chain: Chain, graph: &Graph) -> Vec<Option<D>> {
        self.honest()
            .filter(|&i| graph.is_member(chain, i))
            .map(|i| self.nodes[i].dag().decision(chain).map(|o| o.ballot.value))
            .collect()
    }
}

fn faulty(kinds: &[Kind], kind: Kind) -> Bits {
    (0..kinds.len()).filter(|&i| kinds[i] == kind).collect()
}

/// Checks both guarantees for every honest view, including late decisions.
fn check(net: &Net, graph: &Graph, live: &[Chain], tag: &str) -> usize {
    let bad = faulty(&net.kinds, Kind::Byzantine);
    let mut undecided = 0;
    for c in Chain::ALL {
        if !graph.connected(c, c, &bad) {
            continue;
        }
        let d = net.decisions(c, graph);
        let mut values: Vec<D> = d.iter().flatten().copied().collect();
        if graph.connected(c, c.other(), &bad) {
            values.extend(net.decisions(c.other(), graph).iter().flatten());
        }
        values.sort_unstable();
        values.dedup();
        assert!(values.len() <= 1, "{tag}: chain {c:?} disagrees: {values:?}");
        undecided += usize::from(live.contains(&c) && d.iter().any(Option::is_none));
    }
    undecided
}

const RUNS: u64 = 400;

#[test]
fn agreement_and_termination_within_fault_bounds() {
    // 7 per chain, 6 shared: each chain tolerates 2 faults, atomicity 1 shared fault.
    let graph = Graph::new(0..7, 1..8).unwrap();
    assert_eq!(graph.cross_faults(), 1);
    for seed in 0..RUNS {
        let mut kinds = vec![Kind::Honest; 8];
        kinds[1 + (seed as usize) % 6] = Kind::Byzantine;
        kinds[0] = [Kind::Honest, Kind::Dead, Kind::Byzantine][seed as usize % 3];
        let mut net = Net::new(&graph, kinds, seed);
        net.run(24, 6);
        assert_eq!(check(&net, &graph, &Chain::ALL, &format!("seed {seed}")), 0, "seed {seed}");
    }
}

#[test]
fn a_chain_keeps_deciding_when_its_partner_dies() {
    // 6 per chain, 4 shared, so A alone still has its quorum of 5 with every B-only node dead.
    let graph = Graph::new(0..6, 2..8).unwrap();
    for seed in 0..RUNS {
        let mut kinds = vec![Kind::Honest; 8];
        kinds[6] = Kind::Dead;
        kinds[7] = Kind::Dead;
        let mut net = Net::new(&graph, kinds, seed);
        net.run(16, 4);
        assert_eq!(check(&net, &graph, &[Chain::A], &format!("seed {seed}")), 0, "seed {seed}");
        assert!(net.decisions(Chain::B, &graph).iter().all(Option::is_none));
    }
}

#[test]
fn a_captured_partner_cannot_fork_or_stall_a_chain() {
    // B (1..8) has three faulty validators, more than it tolerates. A has only two.
    let graph = Graph::new(0..7, 1..8).unwrap();
    for seed in 0..RUNS {
        let mut kinds = vec![Kind::Honest; 8];
        for i in [7, 1 + (seed as usize) % 3, 4 + (seed as usize) % 3] {
            kinds[i] = Kind::Byzantine;
        }
        let mut net = Net::new(&graph, kinds, seed);
        net.run(30, 6);
        assert_eq!(check(&net, &graph, &[Chain::A], &format!("seed {seed}")), 0, "seed {seed}");
    }
}

/// Like the first two tests, for chains that share only four of seven validators.
#[test]
fn few_shared_validators_agree_and_decide() {
    // Four shared validators have to vote for anything but the abort, so none may be missing.
    let graph = Graph::with_few_shared(0..7, 3..10, 1).unwrap();
    assert_eq!((graph.needed(), graph.max_depth(Chain::A)), (4, 2));
    let mut committed = 0;
    for seed in 0..RUNS / 4 {
        let mut kinds = vec![Kind::Honest; 10];
        // A faulty shared one can sign two histories, but also refuse to help.
        let liar = seed % 2 == 0;
        kinds[3 + (seed as usize) % 4] = if liar { Kind::Byzantine } else { Kind::Honest };
        kinds[0] = [Kind::Honest, Kind::Dead, Kind::Byzantine][seed as usize % 3];
        kinds[9] = [Kind::Dead, Kind::Honest, Kind::Byzantine][seed as usize % 3];
        let mut net = Net::new(&graph, kinds, seed);
        net.aborts = 50;
        net.run(24, 6);
        let live: &[Chain] = if liar { &[] } else { &Chain::ALL };
        assert_eq!(check(&net, &graph, live, &format!("seed {seed}")), 0, "seed {seed}");
        let decided = net.decisions(Chain::A, &graph);
        committed += usize::from(decided.iter().flatten().any(|value| *value != ABORT));
    }
    assert!(committed > 15, "only {committed} runs committed");
}

/// Votes arrive one after the other. The last ones that count have to include enough shared validators,
/// even though the votes before them did.
#[test]
fn few_shared_validators_all_confirm_a_decision() {
    let graph = Graph::with_few_shared(0..4, 2..6, 0).unwrap();
    for (value, order, needs) in [
        (ABORT, [0, 1, 2, 3, 4, 5], 3),
        (ABORT + 1, [0, 1, 2, 3, 4, 5], 4),
        (ABORT + 1, [2, 3, 0, 1, 4, 5], 3),
    ] {
        let mut dag = Dag::new(graph.clone()).aborting(ABORT);
        let ballot = Ballot { round: 1, value };
        dag.insert(Message { id: 0, signer: 0, body: Body::Proposal(ballot), refs: vec![] })
            .unwrap();
        let (mut last, mut confirmed) = (vec![0], 0);
        for layer in 1..=4 {
            let mut votes = vec![];
            for signer in order {
                let id = 10 * layer + signer as D;
                let vote = Message { id, signer, body: Body::Vote, refs: last.clone() };
                let info = dag.insert(vote).unwrap();
                confirmed += usize::from(info.depth[0] >= graph.max_depth(Chain::A));
                votes.push(id);
                assert_eq!(dag.decision(Chain::A).is_some(), confirmed >= needs, "{value} {id}");
            }
            votes.sort_unstable();
            last = votes;
        }
        assert!(confirmed >= needs);
    }
}

/// So do the votes before the last ones.
#[test]
fn few_shared_validators_all_support_each_step() {
    let graph = Graph::with_few_shared(0..4, 2..6, 0).unwrap();
    let next = |value, voters: usize| {
        let mut dag = Dag::new(graph.clone()).aborting(ABORT);
        let ballot = Ballot { round: 1, value };
        dag.insert(Message { id: 0, signer: 0, body: Body::Proposal(ballot), refs: vec![] })
            .unwrap();
        for signer in 0..voters {
            let id = 1 + signer as D;
            dag.insert(Message { id, signer, body: Body::Vote, refs: vec![0] }).unwrap();
        }
        let refs = (0..=voters as D).collect();
        dag.insert(Message { id: 9, signer: 0, body: Body::Vote, refs }).is_ok()
    };
    // Validators 2 and 3 are shared. A second vote is only valid if it proves something new.
    assert_eq!([2, 3, 4].map(|voters| next(ABORT, voters)), [false, true, true]);
    assert_eq!([2, 3, 4].map(|voters| next(ABORT + 1, voters)), [false, false, true]);
}

/// A chain's usual quorum aborts without its partner, but does nothing else.
#[test]
fn few_shared_validators_let_a_chain_abort_alone() {
    let graph = Graph::with_few_shared(0..4, 2..6, 0).unwrap();
    let kinds = |shared: usize| {
        let mut kinds = vec![Kind::Dead; 6];
        kinds[..2 + shared].fill(Kind::Honest);
        kinds
    };
    for (shared, aborts, live) in [(1, 100, true), (1, 0, false), (2, 0, true)] {
        for seed in 0..RUNS / 4 {
            let mut net = Net::new(&graph, kinds(shared), seed);
            net.aborts = aborts;
            net.run(16, 4);
            let decided = net.decisions(Chain::A, &graph);
            assert!(decided.iter().all(|value| value.is_some() == live), "seed {seed}");
        }
    }
}

/// A captured partner with a faulty shared validator cannot make a chain contradict itself.
#[test]
fn few_shared_validators_survive_a_captured_partner() {
    let graph = Graph::with_few_shared(0..4, 2..6, 0).unwrap();
    for seed in 0..2 * RUNS {
        let mut kinds = vec![Kind::Honest; 6];
        kinds[2..].copy_from_slice(&[
            Kind::Byzantine,
            Kind::Honest,
            Kind::Byzantine,
            Kind::Byzantine,
        ]);
        let mut net = Net::new(&graph, kinds, seed);
        net.aborts = 50;
        net.run(24, 12);
        check(&net, &graph, &[], &format!("seed {seed}"));
    }
}

#[test]
fn honest_traffic_is_bounded() {
    let graph = Graph::new(0..7, 1..8).unwrap();
    let mut net = Net::new(&graph, vec![Kind::Honest; 8], 7);
    net.run(1, 0);
    assert_eq!(check(&net, &graph, &Chain::ALL, "good case"), 0);
    // One first vote plus at most one vote per depth gained, per chain.
    assert!(net.votes.values().all(|&v| v <= 5), "{:?}", net.votes);
}

/// The good case takes four message delays: proposal, first vote, depth 1, depth 2.
#[test]
fn good_case_is_four_message_delays() {
    let graph = Graph::new(0..7, 1..8).unwrap();
    let mut net = Net::new(&graph, vec![Kind::Honest; 8], 1);
    net.propose(0, 1, Chain::A);
    let mut delays = 0;
    while !Chain::ALL.iter().all(|c| net.decisions(*c, &graph).iter().all(Option::is_some)) {
        delays += 1;
        let batch: Vec<_> = net.inbox.iter_mut().map(std::mem::take).collect();
        for (i, messages) in batch.into_iter().enumerate() {
            // Deliver only what was in flight when this delay began.
            let later = std::mem::replace(&mut net.inbox[i], messages);
            while !net.inbox[i].is_empty() {
                net.deliver(i, 0);
            }
            net.inbox[i] = later;
        }
        assert!(delays < 10);
    }
    assert_eq!(delays, 4);
}

/// Two faulty shared validators, one more than atomicity allows, help A decide 1 and then use a
/// second history to make B support 2. A must notice the forged history and refuse to follow B.
#[test]
fn a_forged_partner_quorum_cannot_release_a_decided_value() {
    // A = 0..7 and B = 1..8. Faulty: 1 and 2 (shared) and 7 (B only).
    let graph = Graph::new(0..7, 1..8).unwrap();
    let mut kinds = vec![Kind::Honest; 8];
    for i in [1, 2, 7] {
        kinds[i] = Kind::Byzantine;
    }
    let mut net = Net::new(&graph, kinds, 0);
    let ballot = |round, value| Body::Proposal(Ballot { round, value });

    // Runs one ballot among `group`, cut off from everyone else. Faulty members vote honestly
    // within it, using `split`: fresh state that hides what they signed elsewhere.
    fn isolated(net: &mut Net, graph: &Graph, proposal: Message<D>, group: &[usize]) {
        let mut split: BTreeMap<usize, Acceptor<D>> = group
            .iter()
            .filter(|&&i| net.kinds[i] != Kind::Honest)
            .map(|&i| (i, Acceptor::new(i, graph.clone())))
            .collect();
        net.all.insert(proposal.clone()).unwrap();
        let mut queue = vec![proposal];
        while !queue.is_empty() {
            let mut next = vec![];
            for m in queue {
                for i in group {
                    let node = split.get_mut(i).unwrap_or(&mut net.nodes[*i]);
                    let mut draft = node.receive(m.clone()).unwrap();
                    while let Some(d) = draft {
                        let vote = message(*i, Body::Vote, d.refs);
                        draft = node.sent(vote.clone()).unwrap();
                        net.all.insert(vote.clone()).unwrap();
                        next.push(vote);
                    }
                }
            }
            queue = next;
        }
    }

    isolated(&mut net, &graph, message(0, ballot(1, 1), vec![]), &[0, 1, 2, 3, 4]);
    let decided = net.nodes[0].dag().decision(Chain::A).unwrap();
    assert_eq!((decided.ballot.value, decided.partner_bound), (1, true));
    isolated(&mut net, &graph, message(7, ballot(2, 2), vec![]), &[1, 2, 5, 6, 7]);
    assert_eq!(net.nodes[5].dag().decision(Chain::B).unwrap().ballot.value, 2);

    // Everyone now sees both histories, and a leader pushes B's value.
    let tips = net.all.messages().iter().rev().take(3).map(|m| m.id).collect();
    net.send(message(5, ballot(3, 2), tips), None);
    net.drain();
    for round in 4..12 {
        net.propose([0, 3, 4, 5, 6][round as usize % 5], round, Chain::ALL[round as usize % 2]);
        net.drain();
    }
    // The chains split, which is allowed beyond the shared fault limit. Neither forks.
    for i in [0, 3, 4, 5, 6] {
        let dag = net.nodes[i].dag();
        assert_eq!(dag.decision(Chain::A).unwrap().ballot.value, 1, "validator {i}");
        assert!(!graph.connected(Chain::A, Chain::B, &dag.known_caught()));
    }
}

/// A faulty leader gets two validators to vote for many ballots, and completes each quorum in
/// secret. Then it reveals one to a single voter just before each honest proposal arrives.
#[test]
fn hidden_quorums_cannot_stall_a_chain() {
    let graph = Graph::new(0..4, 0..4).unwrap();
    let kinds = vec![Kind::Honest, Kind::Honest, Kind::Honest, Kind::Byzantine];
    let mut net = Net::new(&graph, kinds, 0);
    let deliver = |net: &mut Net, i: usize, m: &Message<D>| {
        let k = net.inbox[i].iter().position(|x| x == m).unwrap();
        net.deliver(i, k);
    };
    let mut hidden = vec![];
    for value in 1..=20 {
        let p = message(3, Body::Proposal(Ballot { round: 0, value }), vec![]);
        net.send(p.clone(), Some(&[1, 2]));
        let mut refs = vec![];
        for i in [1, 2] {
            deliver(&mut net, i, &p);
            refs.push(net.all.messages().last().unwrap().id);
        }
        let first = message(3, Body::Vote, vec![p.id]);
        refs.push(first.id);
        net.send(first, Some(&[]));
        hidden.push(message(3, Body::Vote, refs));
    }
    // The next leader has not received those votes yet, and proposes something else.
    for (round, secret) in (1..).zip(hidden) {
        net.enter(round);
        let leader = round as usize % 3;
        let voter = (leader + 1) % 3;
        net.propose(leader, round, Chain::A);
        let p = net.all.messages().last().unwrap().clone();
        net.send(secret.clone(), Some(&[voter]));
        deliver(&mut net, voter, &secret);
        for i in 0..3 {
            deliver(&mut net, i, &p);
        }
        net.drain();
        if net.decisions(Chain::A, &graph).iter().all(Option::is_some) {
            // Votes from round 0 reach the first leader too late, so it may take a second one.
            assert!(round <= 2, "stalled for {round} rounds");
            return;
        }
    }
    panic!("no decision");
}
