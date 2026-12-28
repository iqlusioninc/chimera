//! What one validator takes in from faulty ones, without a network.
use bytes::Bytes;
use chimera_lane::keys::{Name, PrivateKey, name};
use chimera_lane::*;
use commonware_codec::Encode as _;
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, sha256::Digest};
use std::time::{Duration, SystemTime};

const NAMESPACE: &[u8] = b"limits-test";
const START: SystemTime = SystemTime::UNIX_EPOCH;

/// Accepts every block and empty items, and counts submissions.
#[derive(Default)]
struct App(usize);

impl Application for App {
    fn verify(&self, _: &Key, _: &[u8]) -> bool {
        true
    }
    fn propose(&mut self, _: &Key) -> Option<Bytes> {
        None
    }
    fn submit(&mut self, item: Bytes) -> Submission {
        self.0 += 1;
        if item.is_empty() { Submission::New } else { Submission::Invalid }
    }
    fn pending(&self) -> Vec<Bytes> {
        vec![]
    }
    fn decided(&mut self, _: Decided) {}
    fn restore(&mut self, _: Chain, _: &Key, _: Bytes) {}
}

fn private(i: usize) -> PrivateKey {
    PrivateKey::from_seed(i as u64)
}

fn peer(i: usize) -> Name {
    name(&private(i).public_key())
}

fn key() -> Key {
    Key { height: 1, parent: Sha256::hash(&[b"genesis"]) }
}

/// Validator 0 of eight, where chain A is 0..7 and chain B is 1..8.
fn node(log: Vec<Signed>) -> Node<App> {
    restart(log.into_iter().map(Record::from).collect())
}

fn restart(log: Vec<Record>) -> Node<App> {
    let config = Config {
        namespace: NAMESPACE.to_vec(),
        signer: private(0),
        validators: (0..8).map(|i| private(i).public_key()).collect(),
        graph: Graph::new(0..7, 1..8).unwrap(),
        genesis: key().parent,
        timeout: Duration::from_secs(1),
        max_timeout: Duration::from_secs(8),
        retention: 10,
    };
    Node::new(config, App::default(), 0, log, START)
}

fn sign(signer: usize, content: Content, refs: &[&Signed]) -> Signed {
    let mut refs: Vec<Digest> = refs.iter().map(|m| m.id()).collect();
    refs.sort_unstable();
    Signed::sign(NAMESPACE, &private(signer), signer as u32, key(), content, refs)
}

fn vote(signer: usize, refs: &[&Signed]) -> Signed {
    sign(signer, Content::Vote, refs)
}

/// Two proposals of validator 1 for round 0. The first has the lower ballot.
fn proposals() -> [Signed; 2] {
    let mut payloads = [1u64, 2].map(|i| i.encode());
    payloads.sort_by_key(|p| block_digest(&key(), p));
    payloads.map(|payload| sign(1, Content::Proposal { round: 0, payload }, &[]))
}

/// Delivers a message from its signer and returns what the node logs in response.
fn deliver(node: &mut Node<App>, message: &Signed) -> Vec<Signed> {
    let from = peer(message.signer as usize);
    node.receive(&from, Packet::Message(message.clone()), START);
    messages(node.take_output())
}

fn messages(output: Output) -> Vec<Signed> {
    let message = |record| match record {
        Record::Message(signed) => Some(signed),
        Record::Skip { .. } => None,
    };
    output.records.into_iter().filter_map(message).collect()
}

#[test]
fn conflicting_messages_are_taken_in_only_when_needed() {
    let [low, high] = proposals();
    let mut node = node(vec![]);
    assert_eq!(deliver(&mut node, &high).len(), 2, "the proposal and a vote");
    assert_eq!(deliver(&mut node, &low), [], "conflicts");
    // Another validator voted for it, so now it is needed. It is asked for again.
    let other = vote(2, &[&low]);
    node.receive(&peer(2), Packet::Message(other.clone()), START);
    let output = node.take_output();
    let request = Packet::Request(key(), vec![low.id()]);
    assert!(output.packets.contains(&(Target::One(peer(2)), request)));
    assert_eq!(output.records, []);
    assert_eq!(deliver(&mut node, &low), [low, other]);
}

#[test]
fn only_one_ballot_per_round_gets_a_vote() {
    let [low, high] = proposals();
    let mut node = node(vec![]);
    assert_eq!(deliver(&mut node, &low).len(), 2, "the proposal and a vote");
    let other = vote(2, &[&high]);
    deliver(&mut node, &other);
    assert_eq!(deliver(&mut node, &high), [high, other], "no second vote");
}

#[test]
fn messages_built_on_misconduct_are_refused() {
    let [low, high] = proposals();
    let Content::Proposal { payload, .. } = high.content else { unreachable!() };
    // Valid for the voting rules, but a leader has only one proposal per round.
    let above = sign(1, Content::Proposal { round: 0, payload }, &[&low]);
    let accomplice = vote(2, &[&above]);
    let mut node = node(vec![]);
    deliver(&mut node, &accomplice);
    deliver(&mut node, &above);
    // This completes the history of both. Its signer is not trusted any more, so the first proposal
    // may have to wait until a correct validator needs it.
    let mut records = deliver(&mut node, &low);
    let honest = vote(3, &[&low]);
    records.extend(deliver(&mut node, &honest));
    records.extend(deliver(&mut node, &low));
    assert!(records.contains(&low) && records.contains(&honest));
    assert!(records.iter().any(|m| m.signer == 0), "votes");
    for refused in [above, accomplice, vote(2, &[&low])] {
        assert_eq!(deliver(&mut node, &refused), []);
        assert!(!records.contains(&refused));
    }
}

#[test]
fn a_crash_while_logging_a_conflict_is_harmless() {
    let [low, high] = proposals();
    let first = vote(1, &[&high]);
    let other = vote(2, &[&low]);
    let second = vote(1, &[&high, &other]);
    // Validator 0 logged `second` for the sake of a later message, and crashed before logging that.
    let own = vote(0, &[&high]);
    let log = [&high, &own, &first, &low, &other, &second].map(Clone::clone);
    let mut node = node(log.to_vec());
    let _ = node.take_output();
    let mut records = Vec::new();
    for i in 3..7 {
        records.extend(deliver(&mut node, &vote(i, &[&high])));
    }
    // With a quorum of first votes it votes again. Both votes of validator 1 would spoil that.
    let next = records.iter().find(|m| m.signer == 0).expect("votes again");
    assert!(next.refs.contains(&first.id()) && !next.refs.contains(&second.id()));
    // The rest of the log still replays to the same state.
    let mut log = log.to_vec();
    log.extend(records.clone());
    let mut again = self::node(log);
    assert_eq!(again.take_output().records, []);
    assert_eq!(deliver(&mut again, next), [], "known");
}

#[test]
fn a_peer_that_sends_forgeries_is_ignored() {
    let [_, high] = proposals();
    let mut node = node(vec![]);
    let mut forged = high.clone();
    forged.signature = vote(1, &[]).signature;
    node.receive(&peer(3), Packet::Message(forged), START);
    node.receive(&peer(3), Packet::Message(high.clone()), START);
    assert_eq!(node.take_output().records, []);
    assert_eq!(deliver(&mut node, &high).len(), 2, "others are not affected");
}

#[test]
fn a_peer_that_submits_invalid_items_is_ignored() {
    let mut node = node(vec![]);
    let mut submit = |from: usize, item: &'static [u8]| {
        node.receive(&peer(from), Packet::Submit(Bytes::from_static(item)), START);
        node.app().0
    };
    assert_eq!(submit(3, b""), 1);
    assert_eq!(submit(3, b"invalid"), 2);
    assert_eq!(submit(3, b""), 2, "ignored");
    assert_eq!(submit(4, b""), 3, "others are not affected");
}

#[test]
fn each_peer_gets_a_limited_share() {
    const MIB: usize = 1 << 20;
    // A large proposal, so that few of them use up the limit.
    let payload = Bytes::from(vec![7; MIB / 4]);
    let large = sign(1, Content::Proposal { round: 0, payload }, &[]);
    let mut node = node(vec![]);
    deliver(&mut node, &large);
    let request = Packet::Request(key(), vec![large.id(); 100]);
    let summary =
        Packet::Have(Have { key: key(), round: 0, tips: vec![], heights: [0; 2], reply: false });
    let sent = |node: &mut Node<App>, from: usize, packet: &Packet, times: usize, now| {
        for _ in 0..times {
            node.receive(&peer(from), packet.clone(), now);
        }
        let packets = node.take_output().packets;
        packets.iter().filter(|(to, _)| *to == Target::One(peer(from))).count()
    };
    // Answers to summaries, large answers, and submissions so far.
    let mut ask = |from: usize, now: SystemTime| {
        let summaries = sent(&mut node, from, &summary, 5000, now);
        let large = sent(&mut node, from, &request, 1000, now);
        sent(&mut node, from, &Packet::Submit(Bytes::new()), 5000, now);
        (summaries, large, node.app().0)
    };
    assert_eq!(ask(3, START), (1000, 16, 1000), "sixteen of them are 4 MiB");
    assert_eq!(ask(3, START), (0, 0, 1000));
    assert_eq!(ask(4, START), (1000, 16, 2000), "peers do not share a limit");
    assert_eq!(ask(3, START + Duration::from_millis(500)), (500, 8, 2500));
    // Answers to summaries count toward the same bytes.
    assert_eq!(sent(&mut node, 5, &request, 1000, START), 16);
    assert_eq!(sent(&mut node, 5, &summary, 1, START), 0);
    // This one asks for so much that the bytes run out before the number of summaries does.
    let tips = (0..4096u32).map(|i| Sha256::hash(&[&i.to_be_bytes()])).collect();
    let long = Packet::Have(Have { key: key(), round: 0, tips, heights: [0; 2], reply: true });
    let answers = sent(&mut node, 6, &long, 1000, START);
    assert!((200..400).contains(&answers), "{answers}");
}

/// Packets that are dropped must not hide that it is time to act.
#[test]
fn an_ignored_peer_cannot_make_a_leader_miss_its_turn() {
    let mut node = node(vec![]);
    node.receive(&peer(3), Packet::Submit(Bytes::from_static(b"invalid")), START);
    // Validator 0 leads round 7 of the first height, and waits a while before it proposes.
    for i in 1..8 {
        let summary = Have { key: key(), round: 7, tips: vec![], heights: [0; 2], reply: true };
        node.receive(&peer(i), Packet::Have(summary), START);
    }
    let turn = node.next_tick();
    assert!(turn > START);
    let late = turn + Duration::from_millis(1);
    for from in [peer(3), name(&PrivateKey::from_seed(99).public_key())] {
        node.receive(&from, Packet::Submit(Bytes::new()), late);
        assert_eq!(node.next_tick(), turn, "still has to propose");
    }
}

/// A summary from a peer whose chains are at these heights.
fn at(heights: u64) -> Packet {
    let heights = [heights; 2];
    Packet::Have(Have { key: key(), round: 0, tips: vec![], heights, reply: true })
}

/// Whom the node asked for whole blocks since the last call.
fn asked(node: &mut Node<App>) -> Vec<Target> {
    let packets = node.take_output().packets.into_iter();
    packets.filter(|(_, p)| matches!(p, Packet::Fetch(1))).map(|(to, _)| to).collect()
}

#[test]
fn peers_that_claim_to_be_ahead_are_asked_in_turn() {
    let mut node = node(vec![]);
    node.receive(&peer(3), at(2), START);
    assert_eq!(asked(&mut node), [], "one block behind is normal");
    for _ in 0..1000 {
        node.receive(&peer(3), at(u64::MAX), START);
    }
    assert_eq!(asked(&mut node), [Target::One(peer(3))], "one at a time");
    // It never sends a block, so others get their turn.
    node.receive(&peer(4), at(3), START);
    node.receive(&peer(7), at(3), START);
    for expected in [4, 3, 4] {
        assert_eq!(asked(&mut node), []);
        while node.next_tick() < START + Duration::from_secs(1) {
            node.tick(node.next_tick());
        }
        let due = node.next_tick();
        node.tick(due);
        let asked = asked(&mut node);
        assert_eq!(asked, [Target::One(peer(expected))], "validator 7 is only in chain B");
    }
}

#[test]
fn a_fetched_conflict_is_not_requested_again() {
    let [low, high] = proposals();
    let vote = vote(2, &[&high]);
    let mut node = node(vec![]);
    node.receive(&peer(3), at(5), START);
    let _ = node.take_output();
    for message in [&low, &high, &vote] {
        node.receive(&peer(3), Packet::Message(message.clone()), START);
    }
    let output = node.take_output();
    let has = |m: &Signed| output.records.contains(&m.clone().into());
    assert!(has(&high) && has(&vote));
    let requests = output.packets.iter().filter(|(_, p)| matches!(p, Packet::Request(..)));
    assert_eq!(requests.count(), 0);
}

#[test]
fn whole_blocks_count_toward_the_limit_on_answers() {
    let payload = Bytes::from(vec![7; 1 << 18]);
    let large = sign(1, Content::Proposal { round: 0, payload }, &[]);
    let mut node = node(vec![]);
    assert_eq!(deliver(&mut node, &large).len(), 2, "the proposal and a vote");
    let mut ask = |from: usize, height: u64| {
        for _ in 0..100 {
            node.receive(&peer(from), Packet::Fetch(height), START);
        }
        node.take_output().stored
    };
    let answers = ask(3, 1);
    assert_eq!(answers, vec![(peer(3), vec![0, 1]); 16], "4 MiB");
    assert!(ask(4, 2).iter().all(|(_, positions)| positions.is_empty()), "nothing there yet");
}

/// After skipping blocks, a validator that restarts still knows how it voted since.
#[test]
fn votes_after_a_skip_survive_a_restart() {
    let next = Key { height: 9, parent: Sha256::hash(&[b"block 8"]) };
    let sign = |signer: usize, content| {
        Signed::sign(NAMESPACE, &private(signer), signer as u32, next, content, vec![])
    };
    // Validator 1 leads round 0 of height 9, too, and proposes twice.
    let [low, high] =
        [1u64, 2].map(|i| sign(1, Content::Proposal { round: 0, payload: i.encode() }));
    let mut first = node(vec![]);
    let state = Bytes::from_static(b"state");
    first.skip(Chain::A, next, state.clone(), START);
    assert_eq!(first.cursor(Chain::A), Some(next));
    let output = first.take_output();
    let skip = Record::Skip { chain: Chain::A, next, state: state.clone() };
    assert!(output.sync && output.records == [skip.clone()], "durable before any vote");
    let voted = deliver(&mut first, &low);
    assert_eq!(voted.len(), 2, "the proposal and a vote");
    // It has done this already, or was not in the chain.
    let earlier = Key { height: 4, ..next };
    for (chain, key) in [(Chain::A, next), (Chain::A, earlier), (Chain::B, next)] {
        first.skip(chain, key, state.clone(), START);
        assert_eq!(first.take_output().records, []);
        assert_eq!(first.cursor(Chain::A), Some(next));
    }
    let log = [skip].into_iter().chain(voted.into_iter().map(Record::from)).collect();
    let mut again = restart(log);
    assert_eq!(again.take_output().prune, Some(0), "all of it is needed");
    assert_eq!(again.cursor(Chain::A), Some(next));
    let _ = again.take_output();
    assert_eq!(deliver(&mut again, &high), [], "no second vote in the round");
}

/// Has one way to abort, and may have decided other blocks than the chain says.
struct Astray {
    agrees: bool,
}

impl Application for Astray {
    fn verify(&self, _: &Key, _: &[u8]) -> bool {
        true
    }
    fn propose(&mut self, _: &Key) -> Option<Bytes> {
        None
    }
    fn abort(&self) -> Option<Bytes> {
        Some("abort".into())
    }
    fn submit(&mut self, _: Bytes) -> Submission {
        Submission::Unneeded
    }
    fn pending(&self) -> Vec<Bytes> {
        vec![]
    }
    fn news(&mut self) -> Vec<Bytes> {
        vec!["news".into()]
    }
    fn agrees(&self, _: Chain, _: &Key) -> bool {
        self.agrees
    }
    fn decided(&mut self, _: Decided) {}
    fn restore(&mut self, _: Chain, _: &Key, _: Bytes) {}
}

fn astray(agrees: bool, log: Vec<Record>) -> Node<Astray> {
    let config = Config {
        namespace: NAMESPACE.to_vec(),
        signer: private(1),
        validators: (0..8).map(|i| private(i).public_key()).collect(),
        graph: Graph::with_few_shared(0..7, 1..8, 1).unwrap(),
        genesis: key().parent,
        timeout: Duration::from_secs(1),
        max_timeout: Duration::from_secs(8),
        retention: 0,
    };
    Node::new(config, Astray { agrees }, 0, log, START)
}

/// A chain can settle a block without the lane, which may be somewhere else then. Wherever it goes, a
/// validator still knows how it voted there.
#[test]
fn votes_survive_when_a_chain_goes_back() {
    let on = |height, block: &[u8]| Key { height, parent: Sha256::hash(&[block]) };
    let (here, other, far) = (on(2, b"x"), on(2, b"y"), on(50, b"z"));
    let [low, high] = [1u64, 2].map(|i| {
        let content = Content::Proposal { round: 0, payload: i.encode() };
        Signed::sign(NAMESPACE, &private(2), 2, here, content, vec![])
    });
    let deliver = |node: &mut Node<Astray>, message: &Signed| {
        node.receive(&peer(2), Packet::Message(message.clone()), START);
        messages(node.take_output())
    };
    let mut node = astray(false, vec![]);
    for chain in Chain::ALL {
        node.realign(chain, here, Bytes::new(), START);
        assert_eq!(node.cursor(chain), Some(here));
    }
    assert_eq!(node.take_output().records, [], "the chain says it again after a restart");
    let voted = deliver(&mut node, &low);
    assert_eq!(voted.len(), 2, "the proposal and a vote");
    for next in [other, far, here] {
        for chain in Chain::ALL {
            node.realign(chain, next, Bytes::new(), START);
            assert_eq!(node.cursor(chain), Some(next));
        }
    }
    assert_eq!(deliver(&mut node, &high), [], "no second vote in the round");

    let log: Vec<Record> = voted.into_iter().map(Record::from).collect();
    let mut again = astray(true, log);
    let _ = again.take_output();
    for chain in Chain::ALL {
        again.realign(chain, here, Bytes::new(), START);
    }
    assert_eq!(deliver(&mut again, &high), [], "nor after a restart");
    // It stays where it is if it only knows more than the chain.
    for next in [far, here] {
        again.realign(Chain::A, next, Bytes::new(), START);
        assert_eq!(again.cursor(Chain::A), Some(far));
    }
}

#[test]
fn news_goes_out_while_the_lane_is_idle() {
    let mut node = astray(true, vec![]);
    let _ = node.take_output();
    for _ in 0..3 {
        let due = node.next_tick();
        node.tick(due);
        let news = (Target::All, Packet::Submit("news".into()));
        assert_eq!(node.take_output().packets.iter().filter(|p| **p == news).count(), 1);
    }
}
