//! Whole engines on a simulated network, with real signatures and a real write-ahead log.
use bytes::Bytes;
use chimera_lane::keys::{PrivateKey, PublicKey};
use chimera_lane::*;
use commonware_codec::{Decode as _, Encode as _};
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, sha256::Digest};
use commonware_p2p::{
    Receiver as _, Recipients, Sender as _,
    simulated::{self, Link, Network, Oracle},
};
use commonware_runtime::{
    Clock as _, Handle, Quota, Runner as _, Spawner as _, Storage as _, Supervisor as _,
    buffer::paged::CacheRef,
    deterministic::{self, Context},
};
use commonware_utils::{NZU16, NZU32, NZU64, NZUsize, probability};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Mutex},
    time::Duration,
};

const NAMESPACE: &[u8] = b"lane-test";
const MAX_PAYLOAD: usize = 1024;

/// Orders 8-byte items, one block per batch of up to four.
#[derive(Default)]
struct Log {
    pool: BTreeSet<Bytes>,
    done: [BTreeSet<Bytes>; 2],
    blocks: Arc<Mutex<Vec<Decided>>>,
}

impl Application for Log {
    fn verify(&self, _: &Key, payload: &[u8]) -> bool {
        !payload.is_empty() && payload.len().is_multiple_of(8)
    }
    fn propose(&mut self, _: &Key) -> Option<Bytes> {
        let items: Vec<u8> = self.pool.iter().take(4).flatten().copied().collect();
        (!items.is_empty()).then(|| items.into())
    }
    fn submit(&mut self, item: Bytes) -> Submission {
        if item.len() != 8 {
            Submission::Invalid
        } else if !self.done.iter().any(|d| d.contains(&item)) && self.pool.insert(item) {
            Submission::New
        } else {
            Submission::Unneeded
        }
    }
    fn pending(&self) -> Vec<Bytes> {
        self.pool.iter().take(4).cloned().collect()
    }
    fn decided(&mut self, block: Decided) {
        for item in block.payload.chunks(8) {
            self.pool.remove(item);
            self.done[block.chain.index()].insert(Bytes::copy_from_slice(item));
        }
        self.blocks.lock().unwrap().push(block);
    }
    /// The state is all items so far.
    fn restore(&mut self, chain: Chain, _: &Key, state: Bytes) {
        for item in state.chunks(8) {
            self.pool.remove(item);
            self.done[chain.index()].insert(Bytes::copy_from_slice(item));
        }
    }
}

struct Validator {
    mailbox: Mailbox,
    handle: Handle<()>,
    blocks: Arc<Mutex<Vec<Decided>>>,
}

impl Validator {
    fn chain(&self, chain: Chain) -> Vec<Decided> {
        self.blocks.lock().unwrap().iter().filter(|b| b.chain == chain).cloned().collect()
    }
}

/// Eight validators: A is 0..7 and B is 1..8, so six are shared.
struct Cluster {
    context: Context,
    keys: Vec<PrivateKey>,
    graph: Graph,
    oracle: Oracle<PublicKey, Context>,
    nodes: Vec<Option<Validator>>,
    starts: u64,
    retention: u64,
}

fn link(success: u64) -> Link {
    Link {
        latency: Duration::from_millis(20),
        jitter: Duration::from_millis(10),
        success_rate: probability!(success, 10),
    }
}

impl Cluster {
    async fn new(context: &Context, success: u64) -> Self {
        let keys: Vec<_> = (0..8).map(PrivateKey::from_seed).collect();
        let peers: Vec<_> = keys.iter().map(|k| k.public_key()).collect();
        let config = simulated::Config {
            max_size: 1 << 20,
            max_peers_per_set: NZUsize!(8),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(1),
        };
        let (network, oracle) =
            Network::new_with_peers(context.child("network"), config, peers.clone()).await;
        network.start();
        for a in &peers {
            for b in peers.iter().filter(|b| *b != a) {
                oracle.add_link(a.clone(), b.clone(), link(success)).await.unwrap();
            }
        }
        Self {
            context: context.child("cluster"),
            keys,
            graph: Graph::new(0..7, 1..8).unwrap(),
            oracle,
            nodes: (0..8).map(|_| None).collect(),
            starts: 0,
            retention: 100,
        }
    }

    fn config(&self, i: usize) -> Config {
        Config {
            namespace: NAMESPACE.to_vec(),
            signer: self.keys[i].clone(),
            validators: self.keys.iter().map(|k| k.public_key()).collect(),
            graph: self.graph.clone(),
            genesis: Sha256::hash(&[b"genesis"]),
            timeout: Duration::from_millis(400),
            max_timeout: Duration::from_secs(4),
            retention: self.retention,
        }
    }

    async fn network(
        &self,
        i: usize,
    ) -> (simulated::Sender<PublicKey, Context>, simulated::Receiver<PublicKey>) {
        let quota = Quota::per_second(NZU32!(100_000));
        self.oracle.control(self.keys[i].public_key()).register(0, quota).await.unwrap()
    }

    async fn start(&mut self, i: usize) {
        self.starts += 1;
        let config = EngineConfig {
            lane: self.config(i),
            max_payload: MAX_PAYLOAD,
            partition: format!("lane-{i}"),
            section: NZU64!(8),
            page_cache: CacheRef::new(NZU16!(4096), NZUsize!(64)),
            mailbox_size: NZUsize!(64),
        };
        let app = Log::default();
        let blocks = app.blocks.clone();
        let context = self
            .context
            .child("engine")
            .with_attribute("node", i)
            .with_attribute("run", self.starts);
        let (engine, mailbox) = Engine::new(context, config, app);
        let handle = engine.start(self.network(i).await);
        self.nodes[i] = Some(Validator { mailbox, handle, blocks });
    }

    async fn stop(&mut self, i: usize) {
        let node = self.nodes[i].take().unwrap();
        node.handle.abort();
        let _ = node.handle.await;
    }

    fn node(&self, i: usize) -> &Validator {
        self.nodes[i].as_ref().unwrap()
    }

    fn submit(&self, i: usize, item: u64) {
        assert!(self.node(i).mailbox.submit(item.encode()).accepted());
    }

    /// Waits until every running member of `chain` has decided exactly these items.
    async fn wait(&self, chain: Chain, items: u64) {
        let expected: BTreeSet<Bytes> = (0..items).map(|i| i.encode()).collect();
        for _ in 0..1200 {
            let done = self.members(chain).all(|node| {
                let blocks = node.chain(chain);
                blocks
                    .iter()
                    .flat_map(|b| b.payload.chunks(8))
                    .map(Bytes::copy_from_slice)
                    .collect::<BTreeSet<_>>()
                    == expected
            });
            if done {
                return;
            }
            self.context.sleep(Duration::from_millis(100)).await;
        }
        let progress: Vec<_> = (0..8)
            .map(|i| {
                let blocks = self.nodes[i].as_ref().map(|n| n.chain(chain)).unwrap_or_default();
                let bytes = blocks.iter().flat_map(|b| b.payload.chunks(8));
                let done: BTreeSet<_> = bytes.map(Bytes::copy_from_slice).collect();
                (blocks.len(), expected.difference(&done).map(|b| b[7]).collect::<Vec<_>>())
            })
            .collect();
        panic!("{chain:?} did not decide everything: (height, missing) {progress:?}");
    }

    fn members(&self, chain: Chain) -> impl Iterator<Item = &Validator> {
        (0..8)
            .filter(move |&i| self.graph.is_member(chain, i))
            .filter_map(|i| self.nodes[i].as_ref())
    }

    /// Every pair of decisions at one height matches, across nodes and chains.
    fn assert_atomic(&self) {
        self.assert_agreement();
        let bound = |node: &Validator, chain| node.chain(chain).iter().all(|b| b.partner_bound);
        assert!(self.nodes.iter().flatten().all(|n| Chain::ALL.iter().all(|c| bound(n, *c))));
    }

    fn assert_agreement(&self) {
        let mut agreed: Vec<Decided> = Vec::new();
        for node in self.nodes.iter().flatten() {
            for chain in Chain::ALL {
                for (i, block) in node.chain(chain).iter().enumerate() {
                    assert_eq!(block.key.height, i as u64 + 1, "heights are consecutive");
                    match agreed.get(i) {
                        Some(first) => assert_eq!(first.digest, block.digest, "height {}", i + 1),
                        None => agreed.push(block.clone()),
                    }
                }
            }
        }
    }
}

fn run<F: Future<Output = ()>>(seed: u64, test: impl FnOnce(Context) -> F) {
    let config =
        deterministic::Config::new().with_seed(seed).with_timeout(Some(Duration::from_secs(600)));
    deterministic::Runner::new(config).start(test);
}

#[test]
fn both_chains_decide_the_same_blocks() {
    run(1, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        for i in 0..8 {
            cluster.start(i).await;
        }
        for item in 0..40 {
            cluster.submit(item as usize % 8, item);
            context.sleep(Duration::from_millis(50)).await;
        }
        cluster.wait(Chain::A, 40).await;
        cluster.wait(Chain::B, 40).await;
        cluster.assert_atomic();
        // With nothing submitted, no blocks are produced.
        let height = cluster.node(1).chain(Chain::A).len();
        context.sleep(Duration::from_secs(60)).await;
        assert_eq!(cluster.node(1).chain(Chain::A).len(), height);
    });
}

#[test]
fn one_chain_survives_and_the_other_catches_up() {
    run(2, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        // Three of B's seven are down, so B cannot decide. A has lost only two of seven.
        for i in 0..5 {
            cluster.start(i).await;
        }
        for item in 0..12 {
            cluster.submit(item as usize % 5, item);
            context.sleep(Duration::from_millis(200)).await;
        }
        cluster.wait(Chain::A, 12).await;
        assert!(cluster.members(Chain::B).all(|n| n.chain(Chain::B).is_empty()));
        // B returns and adopts the blocks A decided without it.
        for i in 5..8 {
            cluster.start(i).await;
        }
        cluster.wait(Chain::B, 12).await;
        cluster.wait(Chain::A, 12).await;
        cluster.assert_atomic();
    });
}

/// A validator only removes blocks that both of its chains are done with. So a chain that was down
/// finds them with its own validators, even if everyone removed all they could and restarted.
#[test]
fn a_chain_that_was_down_still_finds_old_blocks() {
    for seed in 0..8 {
        pruned_while_the_partner_was_down(seed);
    }
}

fn pruned_while_the_partner_was_down(seed: u64) {
    run(seed, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        cluster.retention = 2;
        for i in 0..5 {
            cluster.start(i).await;
        }
        for item in 0..24 {
            cluster.submit(item as usize % 5, item);
            context.sleep(Duration::from_millis(200)).await;
        }
        cluster.wait(Chain::A, 24).await;
        let files = async |i: usize| context.scan(&format!("lane-{i}_data")).await.unwrap().len();
        let forget = |cluster: &Cluster, i: usize, chain, blocks: &[Decided]| {
            let top = blocks.last().unwrap();
            let next = Key { height: top.key.height + 1, parent: top.digest };
            let items: Vec<u8> = blocks.iter().flat_map(|b| b.payload.to_vec()).collect();
            let _ = cluster.node(i).mailbox.skip(chain, next, items.into());
        };
        let blocks = cluster.node(0).chain(Chain::A);
        let (alone, shared) = (files(0).await, files(1).await);
        assert!(blocks.len() > 8 && alone > 8, "{} blocks, {alone} files", blocks.len());
        for i in 0..5 {
            forget(&cluster, i, Chain::A, &blocks);
        }
        context.sleep(Duration::from_secs(1)).await;
        assert!(files(0).await <= alone / 2, "only in chain A");
        assert!(files(1).await >= shared, "chain B may need them");
        // These votes for later blocks come before anything that chain B decides.
        for item in 24..28 {
            cluster.submit(item as usize % 5, item);
        }
        cluster.wait(Chain::A, 28).await;
        let blocks = cluster.node(0).chain(Chain::A);
        for i in 0..5 {
            cluster.stop(i).await;
        }
        for i in 0..8 {
            cluster.start(i).await;
        }
        cluster.wait(Chain::B, 28).await;
        for item in 28..32 {
            cluster.submit(item as usize % 8, item);
        }
        cluster.wait(Chain::B, 32).await;
        for node in cluster.nodes.iter().flatten() {
            for block in Chain::ALL.into_iter().flat_map(|chain| node.chain(chain)) {
                let expected = blocks.get(block.key.height as usize - 1);
                assert!(block.partner_bound && expected.is_none_or(|b| b.digest == block.digest));
            }
        }
        let (before, blocks) = (files(1).await, cluster.node(7).chain(Chain::B));
        forget(&cluster, 1, Chain::A, &blocks);
        forget(&cluster, 1, Chain::B, &blocks);
        context.sleep(Duration::from_secs(1)).await;
        assert!(files(1).await <= before / 2, "no chain needs them now");
    });
}

#[test]
fn restarts_recover_from_the_log() {
    for seed in 0..8 {
        restarts(seed);
    }
}

fn restarts(seed: u64) {
    run(seed, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        for i in 0..8 {
            cluster.start(i).await;
        }
        for item in 0..30 {
            // Restart a different validator in the middle of consensus each time.
            let victim = item as usize % 8;
            cluster.submit((victim + 1) % 8, item);
            context.sleep(Duration::from_millis(15 + item * 7 % 90)).await;
            cluster.stop(victim).await;
            context.sleep(Duration::from_millis(30)).await;
            cluster.start(victim).await;
        }
        // Queued items live in memory, so users resubmit what a restart lost.
        for item in 0..30 {
            cluster.submit(item as usize % 8, item);
        }
        cluster.wait(Chain::A, 30).await;
        cluster.wait(Chain::B, 30).await;
        cluster.assert_atomic();
        // Stop everything. The log alone must reproduce every decision.
        let before: Vec<_> = (0..8).map(|i| cluster.node(i).chain(Chain::A)).collect();
        for i in 0..8 {
            cluster.stop(i).await;
        }
        for i in 0..8 {
            cluster.start(i).await;
        }
        context.sleep(Duration::from_secs(5)).await;
        for (i, blocks) in before.iter().enumerate() {
            assert_eq!(*blocks, cluster.node(i).chain(Chain::A), "validator {i}");
        }
    });
}

#[test]
fn lost_messages_are_recovered() {
    for seed in 0..12 {
        run(seed, |context| async move {
            let mut cluster = Cluster::new(&context, 7).await;
            for i in 0..8 {
                cluster.start(i).await;
            }
            for item in 0..10 {
                cluster.submit(item as usize % 8, item);
                context.sleep(Duration::from_millis(300)).await;
            }
            cluster.wait(Chain::A, 10).await;
            cluster.wait(Chain::B, 10).await;
            cluster.assert_atomic();
        });
    }
}

/// Validator 1 is shared. It leads round 0 of height 1, proposes two blocks to two halves of the
/// network, signs conflicting votes for both, and also sends garbage.
#[test]
fn an_equivocating_leader_cannot_split_the_chains() {
    for seed in 0..24 {
        run(seed, |context| async move {
            let mut cluster = Cluster::new(&context, 10).await;
            for i in (0..8).filter(|&i| i != 1) {
                cluster.start(i).await;
            }
            let (mut sender, mut receiver) = cluster.network(1).await;
            context.child("drain").spawn(|_| async move { while receiver.recv().await.is_ok() {} });
            let config = cluster.config(1);
            let key = Key { height: 1, parent: config.genesis };
            let sign =
                |content, refs| Signed::sign(NAMESPACE, &config.signer, 1, key, content, refs);
            for (half, peers) in [[0, 2, 3, 4], [5, 6, 7, 4]].iter().enumerate() {
                let peers: Vec<_> = peers.iter().map(|&i| config.validators[i].clone()).collect();
                let payload = (half as u64).encode();
                let proposal = sign(Content::Proposal { round: 0, payload }, vec![]);
                let vote = sign(Content::Vote, vec![proposal.id()]);
                for message in [proposal, vote] {
                    let bytes = Packet::Message(message).encode();
                    sender.send(Recipients::Some(peers.clone()), bytes, true);
                }
                sender.send(Recipients::Some(peers), Bytes::from_static(b"\xff\xff"), true);
            }
            cluster.submit(2, 0);
            cluster.submit(3, 1);
            cluster.wait(Chain::A, 2).await;
            cluster.wait(Chain::B, 2).await;
            cluster.assert_atomic();
        });
    }
}

/// Power loss on every machine at once: whatever was not made durable is gone. A validator that
/// had sent a vote it no longer remembers would contradict itself afterwards.
#[test]
fn power_loss_never_makes_a_validator_contradict_itself() {
    for seed in 0..40 {
        let config = deterministic::Config::new().with_seed(seed);
        let (before, checkpoint) =
            deterministic::Runner::new(config).start_and_recover(|context| async move {
                let mut cluster = Cluster::new(&context, 10).await;
                for i in 0..8 {
                    cluster.start(i).await;
                }
                for item in 0..4 {
                    cluster.submit(item as usize, item);
                }
                // Cut the power somewhere in the first few blocks.
                context.sleep(Duration::from_millis(20 + seed * 9)).await;
                (0..8).map(|i| cluster.nodes[i].take().unwrap().blocks).collect::<Vec<_>>()
            });
        deterministic::Runner::from(checkpoint).start(|context| async move {
            let mut cluster = Cluster::new(&context, 10).await;
            for i in 0..8 {
                cluster.start(i).await;
            }
            // Different items, so any forgotten vote is likely to be contradicted.
            for item in 0..8 {
                cluster.submit(item as usize, 7 - item);
            }
            cluster.wait(Chain::A, 8).await;
            cluster.wait(Chain::B, 8).await;
            cluster.assert_atomic();
            for (i, blocks) in before.iter().enumerate() {
                for old in blocks.lock().unwrap().iter() {
                    let new = &cluster.node(i).chain(old.chain)[old.key.height as usize - 1];
                    assert_eq!(new.digest, old.digest, "seed {seed}: decision changed");
                }
            }
        });
    }
}

/// Validator 0 waits alone for a long time, so it is many rounds ahead when others appear.
#[test]
fn a_validator_that_ran_ahead_does_not_block_the_others() {
    run(3, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        cluster.start(0).await;
        cluster.submit(0, 0);
        context.sleep(Duration::from_secs(200)).await;
        // Validators 5, 6 and 7 stay down, so chain A needs all of the other five.
        for i in 1..5 {
            cluster.start(i).await;
        }
        cluster.wait(Chain::A, 1).await;
        cluster.assert_atomic();
    });
}

/// Runs chain A with exactly a quorum of honest validators, while faulty validator 1, the leader of
/// round 0, sends `messages` to each of `victims`.
fn flooded(seed: u64, victims: &[usize], messages: impl Fn(&Config) -> Vec<Signed>) {
    run(seed, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        let honest = [0, 2, 3, 4, 5];
        for i in honest {
            cluster.start(i).await;
        }
        let (mut sender, mut receiver) = cluster.network(1).await;
        let config = cluster.config(1);
        let flood = messages(&config);
        for i in victims {
            for message in &flood {
                let bytes = Packet::Message(message.clone()).encode();
                sender.send(Recipients::One(config.validators[*i].clone()), bytes, true);
            }
        }
        // Validator 1 also answers requests, so that nobody waits for what it withholds.
        context.child("faulty").spawn(|_| async move {
            while let Ok((peer, bytes)) = receiver.recv().await {
                let Ok(Packet::Request(_, ids)) = Packet::decode_cfg(bytes, &MAX_PAYLOAD) else {
                    continue;
                };
                for message in flood.iter().filter(|m| ids.contains(&m.id())) {
                    let bytes = Packet::Message(message.clone()).encode();
                    sender.send(Recipients::One(peer.clone()), bytes, true);
                }
            }
        });
        cluster.submit(2, 0);
        let start = context.current();
        let item = 0u64.encode();
        let decided = |i: usize| {
            let blocks = cluster.node(i).chain(Chain::A);
            blocks.iter().any(|b| b.payload.chunks(8).any(|c| c == item))
        };
        while !honest.iter().all(|&i| decided(i)) {
            context.sleep(Duration::from_millis(100)).await;
            let took = context.current().duration_since(start).unwrap();
            assert!(took < Duration::from_secs(20), "stalled");
        }
        cluster.assert_atomic();
    });
}

/// `n` proposals for round 0 of the first height, in increasing order of their ballots.
fn payloads(config: &Config, n: u64) -> (Key, Vec<Bytes>) {
    let key = Key { height: 1, parent: config.genesis };
    let mut payloads: Vec<Bytes> = (1..=n).map(|i| (i << 32).encode()).collect();
    payloads.sort_by_key(|p| block_digest(&key, p));
    (key, payloads)
}

/// Competing proposals that nothing else references would each need a reference in later votes.
#[test]
fn a_wide_flood_does_not_stall_a_chain() {
    flooded(4, &[0, 2, 3, 4, 5], |config| {
        let (key, payloads) = payloads(config, 5000);
        let sign = |payload| {
            let content = Content::Proposal { round: 0, payload };
            Signed::sign(NAMESPACE, &config.signer, 1, key, content, vec![])
        };
        payloads.into_iter().map(sign).collect()
    });
}

/// Only validator 0 gets a long chain of proposals. The others would need all of it, one step per
/// round trip, to understand what validator 0 says next.
#[test]
fn a_deep_flood_does_not_stall_a_chain() {
    flooded(5, &[0], |config| {
        let (key, payloads) = payloads(config, 3000);
        let mut chain: Vec<Signed> = Vec::new();
        for payload in payloads {
            let refs = chain.last().map(Signed::id).into_iter().collect();
            let content = Content::Proposal { round: 0, payload };
            chain.push(Signed::sign(NAMESPACE, &config.signer, 1, key, content, refs));
        }
        chain
    });
}

/// Validators 1 and 6 show every validator a different proposal, and different votes for it, while
/// the correct ones keep restarting. The correct ones pass the conflicts on to each other.
#[test]
fn conflicting_messages_do_not_stall_a_chain() {
    for seed in 0..6 {
        run(seed, |context| async move {
            let mut cluster = Cluster::new(&context, 10).await;
            let honest = [0, 2, 3, 4, 5];
            for i in honest {
                cluster.start(i).await;
            }
            let (mut sender, mut receiver) = cluster.network(1).await;
            context.child("drain").spawn(|_| async move { while receiver.recv().await.is_ok() {} });
            let config = cluster.config(1);
            let (key, payloads) = payloads(&config, 40);
            let sign = |signer: usize, content, mut refs: Vec<Digest>| {
                refs.sort_unstable();
                let private = &cluster.keys[signer];
                Signed::sign(NAMESPACE, private, signer as u32, key, content, refs)
            };
            for (i, payload) in payloads.into_iter().enumerate() {
                let proposal = sign(1, Content::Proposal { round: 0, payload }, vec![]);
                let first = sign(1, Content::Vote, vec![proposal.id()]);
                let second = sign(6, Content::Vote, vec![proposal.id()]);
                let to = config.validators[honest[i % 5]].clone();
                for message in [proposal, first, second] {
                    let bytes = Packet::Message(message).encode();
                    sender.send(Recipients::One(to.clone()), bytes, true);
                }
            }
            for victim in honest {
                context.sleep(Duration::from_millis(20 + 13 * seed)).await;
                cluster.stop(victim).await;
                cluster.start(victim).await;
            }
            cluster.submit(2, 0);
            let item = 0u64.encode();
            for wait in 0.. {
                let decided = |i: &usize| {
                    let blocks = cluster.node(*i).chain(Chain::A);
                    blocks.iter().any(|b| b.payload.chunks(8).any(|c| c == item))
                };
                if honest.iter().all(decided) {
                    break;
                }
                assert!(wait < 600, "stalled with seed {seed}");
                context.sleep(Duration::from_millis(100)).await;
            }
            // Two faulty shared validators are one more than what binds the partner chain.
            cluster.assert_agreement();
        });
    }
}

/// Validator 5 is away while the others decide far more blocks than they keep in memory. When it
/// returns, new blocks keep coming, and `faulty` says what validator 1 does.
fn returns(seed: u64, faulty: Faulty) {
    run(seed, |context| async move {
        let mut cluster = Cluster::new(&context, 10).await;
        cluster.retention = 3;
        let correct = (0..8).filter(|&i| i != 1);
        for i in correct {
            cluster.start(i).await;
        }
        if faulty == Faulty::No {
            cluster.start(1).await;
        } else {
            misbehave(&context, &cluster, faulty).await;
        }
        let mut item = 0;
        let mut busy = async |cluster: &Cluster, time: Duration| {
            let end = context.current() + time;
            while context.current() < end {
                for i in [2, 3] {
                    cluster.submit(i, item);
                    item += 1;
                }
                context.sleep(Duration::from_millis(25)).await;
            }
        };
        busy(&cluster, Duration::from_secs(1)).await;
        cluster.stop(5).await;
        busy(&cluster, Duration::from_secs(20)).await;
        let height = |cluster: &Cluster, i: usize| cluster.node(i).chain(Chain::A).len();
        let missed = height(&cluster, 2);
        assert!(missed > 20, "{missed}");
        cluster.start(5).await;
        busy(&cluster, Duration::from_secs(5)).await;
        // From now on it keeps up.
        let mut most = 0;
        for _ in 0..100 {
            busy(&cluster, Duration::from_millis(50)).await;
            most = most.max(height(&cluster, 2).saturating_sub(height(&cluster, 5)));
        }
        let end = height(&cluster, 2);
        assert!(end > missed + 8, "still busy: {missed} to {end}");
        assert!(most <= 3, "{most} behind, seed {seed}, {missed} to {end}");
        cluster.assert_atomic();
    });
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Faulty {
    /// Is correct.
    No,
    /// Does nothing, so every eighth block needs a second round.
    Silent,
    /// Sends conflicting votes in every block, claims to be far ahead, and never sends a block.
    Liar,
}

async fn misbehave(context: &Context, cluster: &Cluster, faulty: Faulty) {
    const OTHERS: [usize; 6] = [0, 2, 3, 4, 6, 7];
    let (mut sender, mut receiver) = cluster.network(1).await;
    let config = cluster.config(1);
    context.child("faulty").spawn(move |_| async move {
        let have = |key| {
            let heights = [u64::MAX; 2];
            Packet::Have(Have { key, round: 0, tips: vec![], heights, reply: true })
        };
        // The first vote of each validator for each proposal.
        let mut votes: BTreeMap<Digest, BTreeMap<usize, Digest>> = BTreeMap::new();
        while let Ok((peer, bytes)) = receiver.recv().await {
            if faulty != Faulty::Liar {
                continue;
            }
            let mut send =
                |to, packet: Packet| sender.send(Recipients::One(to), packet.encode(), true);
            match Packet::decode_cfg(bytes, &MAX_PAYLOAD) {
                Ok(Packet::Message(m)) => {
                    let sign = |mut refs: Vec<Digest>| {
                        refs.sort_unstable();
                        Signed::sign(NAMESPACE, &config.signer, 1, m.key, Content::Vote, refs)
                    };
                    if let Content::Proposal { .. } = m.content
                        && !votes.contains_key(&m.id())
                    {
                        let vote = sign(vec![m.id()]);
                        votes.insert(m.id(), BTreeMap::from([(1, vote.id())]));
                        for i in OTHERS {
                            send(config.validators[i].clone(), Packet::Message(vote.clone()));
                        }
                    }
                    let [proposal] = m.refs[..] else { continue };
                    let Some(votes) = votes.get_mut(&proposal) else { continue };
                    let new = votes.insert(m.signer as usize, m.id()).is_none();
                    if new && OTHERS.iter().all(|i| votes.contains_key(i)) {
                        // Every validator gets a second vote that leaves out a different first vote.
                        for i in OTHERS {
                            let refs = votes.iter().filter(|(j, _)| **j != i && **j != 5);
                            let vote = sign(refs.map(|(_, id)| *id).collect());
                            send(config.validators[i].clone(), Packet::Message(vote));
                        }
                    }
                }
                Ok(Packet::Have(h)) if !h.reply => {
                    send(peer, have(h.key));
                }
                Ok(Packet::Fetch(height)) => {
                    send(peer, have(Key { height, parent: config.genesis }));
                }
                _ => {}
            }
        }
    });
}

#[test]
fn a_returning_validator_catches_up_while_blocks_keep_coming() {
    returns(1, Faulty::No);
}

#[test]
fn a_silent_validator_does_not_stop_others_from_catching_up() {
    returns(2, Faulty::Silent);
}

#[test]
fn a_lying_validator_does_not_stop_others_from_catching_up() {
    returns(3, Faulty::Liar);
}
