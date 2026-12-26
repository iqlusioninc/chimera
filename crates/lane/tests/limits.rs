//! What one validator takes in from faulty ones, without a network.
use bytes::Bytes;
use chimera_lane::*;
use commonware_codec::Encode as _;
use commonware_cryptography::{
    Hasher as _, Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
    sha256::Digest,
};
use std::time::{Duration, SystemTime};

const NAMESPACE: &[u8] = b"limits-test";
const START: SystemTime = SystemTime::UNIX_EPOCH;

/// Accepts everything and counts submissions.
#[derive(Default)]
struct App(usize);

impl Application for App {
    fn verify(&self, _: &Key, _: &[u8]) -> bool {
        true
    }
    fn propose(&mut self, _: &Key) -> Option<Bytes> {
        None
    }
    fn submit(&mut self, _: Bytes) -> bool {
        self.0 += 1;
        true
    }
    fn pending(&self) -> Vec<Bytes> {
        vec![]
    }
    fn decided(&mut self, _: Decided) {}
}

fn private(i: usize) -> PrivateKey {
    PrivateKey::from_seed(i as u64)
}

fn peer(i: usize) -> PublicKey {
    private(i).public_key()
}

fn key() -> Key {
    Key { height: 1, parent: Sha256::hash(&[b"genesis"]) }
}

/// Validator 0 of eight, where chain A is 0..7 and chain B is 1..8.
fn node(log: Vec<Signed>) -> Node<App> {
    let config = Config {
        namespace: NAMESPACE.to_vec(),
        signer: private(0),
        validators: (0..8).map(peer).collect(),
        graph: Graph::new(0..7, 1..8).unwrap(),
        genesis: key().parent,
        timeout: Duration::from_secs(1),
        max_timeout: Duration::from_secs(8),
        retention: 10,
    };
    Node::new(config, App::default(), log, START)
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
    node.take_output().records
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
fn each_peer_gets_a_limited_share() {
    let [_, high] = proposals();
    let mut node = node(vec![]);
    deliver(&mut node, &high);
    let sent = |node: &mut Node<App>, from: usize| {
        let output = node.take_output();
        output.packets.iter().filter(|(to, _)| *to == Target::One(peer(from))).count()
    };
    let request = Packet::Request(key(), vec![high.id()]);
    let summary = Have { key: key(), round: 0, tips: vec![], reply: false };
    let mut ask = |from: usize, now: SystemTime| {
        for _ in 0..10_000 {
            node.receive(&peer(from), request.clone(), now);
        }
        let replies = sent(&mut node, from);
        for _ in 0..10_000 {
            node.receive(&peer(from), Packet::Have(summary.clone()), now);
            node.receive(&peer(from), Packet::Submit(Bytes::new()), now);
        }
        (replies, sent(&mut node, from), node.app().0)
    };
    assert_eq!(ask(3, START), (4096, 1000, 100));
    assert_eq!(ask(3, START), (0, 0, 100));
    assert_eq!(ask(4, START), (4096, 1000, 200), "peers do not share a limit");
    let later = START + Duration::from_millis(500);
    assert_eq!(ask(3, later), (2048, 500, 250));
}
