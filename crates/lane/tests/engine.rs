//! Whole engines on a simulated network, with real signatures and a real write-ahead log.
use bytes::Bytes;
use chimera_lane::*;
use commonware_codec::Encode as _;
use commonware_cryptography::{
    Hasher as _, Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::{
    Receiver as _, Recipients, Sender as _,
    simulated::{self, Link, Network, Oracle},
};
use commonware_runtime::{
    Clock as _, Handle, Quota, Runner as _, Spawner as _, Supervisor as _,
    buffer::paged::CacheRef,
    deterministic::{self, Context},
};
use commonware_utils::{NZU16, NZU32, NZUsize, probability};
use std::{
    collections::BTreeSet,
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
    fn submit(&mut self, item: Bytes) -> bool {
        item.len() == 8 && !self.done.iter().any(|d| d.contains(&item)) && self.pool.insert(item)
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
            retention: 100,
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
        let mut agreed: Vec<Decided> = Vec::new();
        for node in self.nodes.iter().flatten() {
            for chain in Chain::ALL {
                for (i, block) in node.chain(chain).iter().enumerate() {
                    assert_eq!(block.key.height, i as u64 + 1, "heights are consecutive");
                    assert!(block.partner_bound);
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
