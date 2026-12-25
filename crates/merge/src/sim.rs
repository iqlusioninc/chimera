//! Runs every validator of both chains in one process, on a simulated network and clock.
use crate::{
    base::{self, Base, Gossip, State},
    merger::{History, Host, MAX_PAYLOAD, Merger},
    tx::{Asset, Request, Scheme, Transfer},
};
use chimera_lane::{Chain, Config, Engine, EngineConfig, Graph, Mailbox};
use commonware_consensus::{
    simplex::{self, ForwardPolicy, SkipBudget, SkipPolicy, elector::RoundRobin},
    types::{Epoch, ViewDelta},
};
use commonware_cryptography::{
    Hasher as _, Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::{
    Manager as _,
    simulated::{self, Link, Network, Oracle},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock as _, Handle, Quota, Supervisor as _, buffer::paged::CacheRef, deterministic::Context,
};
use commonware_utils::{
    NZDuration, NZU16, NZU32, NZU64, NZUsize, TryCollect as _,
    ordered::{BiMap, Set},
    probability,
};
use std::{
    collections::BTreeMap,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

/// Number of validators. Chain A is 0..7 and chain B is 1..8, so six are shared.
pub const VALIDATORS: usize = 8;

type Sender = simulated::Sender<PublicKey, Context>;
type Receiver = simulated::Receiver<PublicKey>;

/// One running validator.
pub struct Validator {
    /// Its lane application.
    pub merger: Merger,
    /// The base chains it validates.
    pub bases: [Option<Base>; 2],
    _lane: Mailbox,
    handles: Vec<Handle<()>>,
}

/// Two chains, their lane, and the network.
pub struct World {
    context: Context,
    keys: Vec<PrivateKey>,
    graph: Graph,
    oracle: Oracle<PublicKey, Context>,
    accounts: [BTreeMap<PublicKey, u64>; 2],
    gossip: [Gossip; 2],
    validators: Vec<Option<Validator>>,
    patience: Duration,
    peer_sets: Arc<AtomicU64>,
    starts: u64,
}

impl World {
    /// Sets up the network. `accounts` are the initial balances on each chain.
    pub async fn new(context: &Context, accounts: [BTreeMap<PublicKey, u64>; 2]) -> Self {
        let keys: Vec<_> = (0..VALIDATORS as u64).map(PrivateKey::from_seed).collect();
        let peers: Vec<_> = keys.iter().map(|k| k.public_key()).collect();
        let config = simulated::Config {
            max_size: 2 * MAX_PAYLOAD as u32,
            max_peers_per_set: NZUsize!(VALIDATORS),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(1),
        };
        let (network, oracle) =
            Network::new_with_peers(context.child("network"), config, peers.clone()).await;
        network.start();
        for a in &peers {
            for b in peers.iter().filter(|b| *b != a) {
                let link = Link {
                    latency: Duration::from_millis(40),
                    jitter: Duration::from_millis(10),
                    success_rate: probability!(1.0),
                };
                oracle.add_link(a.clone(), b.clone(), link).await.expect("fresh link");
            }
        }
        Self {
            context: context.child("world"),
            keys,
            graph: Graph::new(0..7, 1..8).expect("valid overlap"),
            oracle,
            accounts,
            gossip: Default::default(),
            validators: (0..VALIDATORS).map(|_| None).collect(),
            patience: Duration::from_secs(10),
            peer_sets: Arc::new(AtomicU64::new(1)),
            starts: 0,
        }
    }

    fn committee(&self, chain: Chain) -> BiMap<PublicKey, PublicKey> {
        let members = (0..VALIDATORS).filter(|&i| self.graph.is_member(chain, i));
        let set: Set<PublicKey> =
            members.map(|i| self.keys[i].public_key()).try_collect().expect("distinct keys");
        BiMap::from(set)
    }

    async fn channel(&self, i: usize, channel: u64) -> (Sender, Receiver) {
        let quota = Quota::per_second(NZU32!(100_000));
        let control = self.oracle.control(self.keys[i].public_key());
        control.register(channel, quota).await.expect("network is running")
    }

    /// Starts or restarts a validator, with a lane engine and one Simplex engine per chain.
    pub async fn start(&mut self, i: usize) {
        self.starts += 1;
        let context = self
            .context
            .child("validator")
            .with_attribute("index", i)
            .with_attribute("run", self.starts);
        let page_cache = CacheRef::new(NZU16!(4096), NZUsize!(256));
        let genesis = Sha256::hash(&[b"chimera-merge-lane"]);
        let verifiers = Chain::ALL.map(|c| Scheme::verifier(&namespace(c), self.committee(c)));
        let clock = context.child("clock");
        let host = Host {
            now: Box::new(move || clock.current()),
            connect: self.connector(i),
            patience: self.patience,
        };
        (host.connect)(false);
        let merger = Merger::new(host, verifiers, genesis);
        let config = EngineConfig {
            lane: Config {
                namespace: b"chimera-merge-lane".to_vec(),
                signer: self.keys[i].clone(),
                validators: self.keys.iter().map(|k| k.public_key()).collect(),
                graph: self.graph.clone(),
                genesis,
                timeout: Duration::from_millis(500),
                max_timeout: Duration::from_secs(5),
                retention: 100,
            },
            max_payload: MAX_PAYLOAD,
            partition: format!("lane-{i}"),
            page_cache: page_cache.clone(),
            mailbox_size: NZUsize!(1024),
        };
        let (engine, lane) = Engine::new(context.child("lane"), config, merger.clone());
        let mut handles = vec![engine.start(self.channel(i, 0).await)];

        let mut bases = [None, None];
        for chain in Chain::ALL.into_iter().filter(|c| self.graph.is_member(*c, i)) {
            let index = chain.index();
            let base = Base::new(
                chain,
                self.accounts[index].clone(),
                self.gossip[index].clone(),
                merger.clone(),
                lane.clone(),
            );
            let signer = self.keys[i].clone();
            let config = simplex::Config {
                scheme: Scheme::signer(&namespace(chain), self.committee(chain), signer)
                    .expect("is a member"),
                elector: RoundRobin::<Sha256>::default(),
                blocker: self.oracle.control(self.keys[i].public_key()),
                automaton: base.clone(),
                relay: base.clone(),
                reporter: base.clone(),
                partition: format!("base-{index}-{i}"),
                mailbox_size: NZUsize!(1024),
                epoch: Epoch::zero(),
                floor: simplex::Floor::Genesis(base::genesis(chain)),
                views_per_section: NZU64!(1024),
                replay_buffer: NZUsize!(1 << 16),
                write_buffer: NZUsize!(1 << 16),
                leader_timeout: NZDuration!(Duration::from_secs(1)),
                certification_timeout: Duration::from_secs(2),
                timeout_retry: NZDuration!(Duration::from_secs(5)),
                fetch_timeout: NZDuration!(Duration::from_secs(1)),
                fetch_retry_delay: Duration::from_millis(100),
                view_retention: ViewDelta::new(10),
                skip: SkipPolicy::Enabled {
                    timeout: Duration::from_secs(11),
                    budget: SkipBudget::Participants,
                },
                page_cache: page_cache.clone(),
                strategy: Sequential,
                forward: ForwardPolicy::Disabled,
                track_historical_votes: false,
            };
            let label = ["base_a", "base_b"][index];
            let engine = simplex::Engine::new(context.child(label), config);
            let first = 1 + 3 * index as u64;
            handles.push(engine.start(
                self.channel(i, first).await,
                self.channel(i, first + 1).await,
                self.channel(i, first + 2).await,
            ));
            bases[index] = Some(base);
        }
        self.validators[i] = Some(Validator { merger, bases, _lane: lane, handles });
    }

    /// Kills a validator. Its storage survives.
    pub async fn stop(&mut self, i: usize) {
        for handle in self.validators[i].take().expect("running").handles {
            handle.abort();
            let _ = handle.await;
        }
    }

    /// Submits a payment to its chain.
    pub fn transfer(&self, transfer: Transfer) {
        self.gossip[transfer.asset as usize].transfer(transfer);
    }

    /// Asks both chains for a merged block.
    pub fn request(&self, request: &Request) {
        for gossip in &self.gossip {
            gossip.request(request.clone());
        }
    }

    /// Whether any validator currently holds connections to the partner chain.
    pub fn merging(&self) -> bool {
        self.validators.iter().flatten().any(|v| v.merger.connected())
    }

    /// Lets validator `i` widen its peer set to both chains, and narrow it to its own.
    fn connector(&self, i: usize) -> Box<dyn Fn(bool) + Send> {
        let manager = self.oracle.control(self.keys[i].public_key()).manager();
        let member = |chain, j| self.graph.is_member(chain, j);
        let own = |j: &usize| Chain::ALL.iter().any(|c| member(*c, i) && member(*c, *j));
        let set = |peers: Vec<usize>| -> Set<PublicKey> {
            peers.iter().map(|&j| self.keys[j].public_key()).try_collect().expect("distinct keys")
        };
        let narrow = set((0..VALIDATORS).filter(own).collect());
        let wide = set((0..VALIDATORS).collect());
        let ids = self.peer_sets.clone();
        Box::new(move |merging| {
            let peers = if merging { wide.clone() } else { narrow.clone() };
            let _ = manager.clone().track(ids.fetch_add(1, Ordering::Relaxed), peers);
        })
    }

    /// Every running member's view of a chain: its finalized accounts and its merged blocks.
    pub fn views(&self, chain: Chain) -> Vec<(State, History)> {
        let running = self.validators.iter().flatten();
        running
            .filter_map(|v| {
                Some((v.bases[chain.index()].as_ref()?.finalized()?, v.merger.history(chain)))
            })
            .collect()
    }

    /// Waits until every running member of `chain` satisfies `check`. Returns whether it did
    /// within `limit`.
    pub async fn wait(
        &self,
        chain: Chain,
        limit: Duration,
        check: impl Fn(&State, &History) -> bool,
    ) -> bool {
        let members = (0..VALIDATORS)
            .filter(|&i| self.graph.is_member(chain, i) && self.validators[i].is_some())
            .count();
        let end = self.context.current() + limit;
        while self.context.current() < end {
            let views = self.views(chain);
            if views.len() == members && views.iter().all(|(state, history)| check(state, history))
            {
                return true;
            }
            self.context.sleep(Duration::from_millis(100)).await;
        }
        false
    }
}

/// Signature namespace of a base chain's consensus.
pub fn namespace(chain: Chain) -> Vec<u8> {
    let name: &[u8] = match Asset::from(chain) {
        Asset::A => b"chimera-merge-chain-a",
        Asset::B => b"chimera-merge-chain-b",
    };
    name.to_vec()
}
