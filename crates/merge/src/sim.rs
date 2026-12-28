//! Runs every validator of both chains in one process, on a simulated network and clock.
use crate::{
    market::Contracts,
    merger::History,
    rollup::{L1, Operator, Refusal},
    state::State,
    tx::{Merge, Request, Transfer, UserId},
    validator::{CHANNELS, MAX_MESSAGE_SIZE, Setup, Validator},
};
use chimera_lane::keys::{Name, PrivateKey, name};
use chimera_lane::{Chain, Graph};
use commonware_codec::DecodeExt as _;
use commonware_cryptography::Signer as _;
use commonware_p2p::{
    Manager as _,
    simulated::{self, Link, Network, Oracle},
};
use commonware_runtime::{
    Clock as _, Quota, Storage as _, Supervisor as _, buffer::paged::CacheRef,
    deterministic::Context,
};
use commonware_utils::{NZU16, NZU32, NZUsize, TryCollect as _, ordered::Set, probability};
use std::{
    collections::BTreeMap,
    num::NonZeroUsize,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};

/// Number of validators, unless a test chooses. Chain A is 0..7 and chain B is 1..8, so six are shared.
pub const VALIDATORS: usize = 8;

type Sender = simulated::Sender<Name, Context>;
type Receiver = simulated::Receiver<Name>;

fn link() -> Link {
    Link {
        latency: Duration::from_millis(40),
        jitter: Duration::from_millis(10),
        success_rate: probability!(1.0),
    }
}

/// Two chains, their lane, and the network.
pub struct World {
    context: Context,
    keys: Vec<PrivateKey>,
    setup: Setup,
    oracle: Oracle<Name, Context>,
    validators: Vec<Option<Validator>>,
    peer_sets: Arc<AtomicU64>,
    starts: u64,
}

impl World {
    /// Sets up the network. `accounts` are the initial balances on each chain.
    pub async fn new(context: &Context, accounts: [BTreeMap<UserId, u64>; 2]) -> Self {
        Self::with_contracts(context, accounts, Default::default()).await
    }

    /// Like [`Self::new`], with swap pools, lending markets and assets that are on the other chain.
    pub async fn with_contracts(
        context: &Context,
        accounts: [BTreeMap<UserId, u64>; 2],
        contracts: [Contracts; 2],
    ) -> Self {
        let graph = Graph::new(0..7, 1..8).expect("valid overlap");
        Self::with_graph(context, accounts, contracts, graph, VALIDATORS).await
    }

    /// The same with these validators.
    pub async fn with_graph(
        context: &Context,
        accounts: [BTreeMap<UserId, u64>; 2],
        contracts: [Contracts; 2],
        graph: Graph,
        count: usize,
    ) -> Self {
        let keys: Vec<_> = (0..count as u64).map(PrivateKey::from_seed).collect();
        let validators = keys.iter().map(|k| k.public_key()).collect();
        let peers: Vec<_> = keys.iter().map(|k| name(&k.public_key())).collect();
        let config = simulated::Config {
            max_size: MAX_MESSAGE_SIZE,
            max_peers_per_set: NonZeroUsize::new(count).expect("has validators"),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(1),
        };
        let (network, oracle) =
            Network::new_with_peers(context.child("network"), config, peers.clone()).await;
        network.start();
        for a in &peers {
            for b in peers.iter().filter(|b| *b != a) {
                oracle.add_link(*a, *b, link()).await.expect("fresh link");
            }
        }
        Self {
            context: context.child("world"),
            keys,
            setup: Setup {
                validators,
                graph,
                accounts,
                contracts,
                block_time: Duration::from_millis(100),
                merge_timeout: Duration::from_millis(500),
                patience: Duration::from_secs(10),
                give_up: Duration::from_secs(60),
                l1: None,
                checkpoint: 16,
                max_open: 5000,
            },
            oracle,
            validators: (0..count).map(|_| None).collect(),
            peer_sets: Arc::new(AtomicU64::new(1)),
            starts: 0,
        }
    }

    /// Sets how long validators that start from now on wait for the partner's join.
    pub fn set_patience(&mut self, patience: Duration) {
        self.setup.patience = patience;
    }

    /// Sets how long chain B waits before it gives up its say. Has to happen before any validator starts.
    pub fn set_give_up(&mut self, give_up: Duration) {
        self.setup.give_up = give_up;
    }

    /// Sets how many blocks rollups make on a merge that the L1 has not decided. Has to happen before
    /// [`Self::settle_on`].
    pub fn set_max_open(&mut self, max_open: u64) {
        self.setup.max_open = max_open;
    }

    /// Makes the chains rollups on this L1. Has to happen before any validator starts. See
    /// [`Setup::deploy`] for the rest.
    pub fn settle_on(&mut self, l1: &L1, wait: Duration, patience: Duration) -> [Operator; 2] {
        self.setup.l1 = Some(l1.clone());
        self.setup.deploy(wait.as_millis() as u64, patience.as_millis() as u64)
    }

    /// The next L1 block. The operators post, settle and prove what they can, going by these validators, one for
    /// each rollup. Has to be called first right after these validators started.
    pub fn l1_block(&self, l1: &L1, operators: &mut [Operator; 2], sources: [usize; 2]) {
        self.l1_block_from(l1, operators, sources.map(Some));
    }

    /// The same if some operators are down, which have no source here. They catch up later.
    pub fn l1_block_from(
        &self,
        l1: &L1,
        operators: &mut [Operator; 2],
        sources: [Option<usize>; 2],
    ) {
        let time = self.context.current().duration_since(std::time::UNIX_EPOCH);
        let time = time.expect("after 1970").as_millis() as u64;
        for (chain, (operator, source)) in
            Chain::ALL.into_iter().zip(operators.iter_mut().zip(sources))
        {
            if let Some(source) = source {
                self.inform(source, operator, chain);
            }
        }
        let up = operators.iter_mut().zip(sources).filter(|(_, source)| source.is_some());
        let mut operators: Vec<_> = up.map(|(operator, _)| operator).collect();
        l1.call(|contract| -> Result<(), Refusal> {
            contract.block(time);
            for operator in operators.iter_mut() {
                operator.post(contract)?;
                operator.prove(contract)?;
            }
            // The first one that has a merge brings it. Then there is more to prove.
            while operators.iter_mut().try_fold(false, |done, o| Ok(done || o.settle(contract)?))? {
                for operator in operators.iter_mut() {
                    operator.prove(contract)?;
                }
            }
            Ok(())
        })
        .expect("the rollups only finalize what the contract accepts");
    }

    /// Tells the operator of a rollup what validator `i` saw since the last time.
    fn inform(&self, i: usize, operator: &mut Operator, chain: Chain) {
        let validator = self.validators[i].as_ref().expect("running");
        let base = validator.bases[chain.index()].as_ref().expect("a member");
        let merges = validator.merger.owed(chain).into_iter().map(|(height, (_, merge))| {
            (height, Merge::decode(merge).expect("encoded by this validator"))
        });
        operator.learn(base.feed(), merges);
    }

    async fn channel(&self, i: usize, channel: u64) -> (Sender, Receiver) {
        // Simplex reserves a queue for this many messages from every peer, so keep it small.
        let quota = Quota::per_second(NZU32!(1_000));
        let control = self.oracle.control(name(&self.keys[i].public_key()));
        control.register(channel, quota).await.expect("network is running")
    }

    /// Starts or restarts a validator.
    pub async fn start(&mut self, i: usize) {
        self.start_with(i, 0).await;
    }

    /// Starts a validator that cannot exchange lane messages with the others, only base chain
    /// blocks and states.
    pub async fn start_without_lane(&mut self, i: usize) {
        self.start_with(i, CHANNELS).await;
    }

    async fn start_with(&mut self, i: usize, lane: u64) {
        self.starts += 1;
        let context = self
            .context
            .child("validator")
            .with_attribute("index", i)
            .with_attribute("run", self.starts);
        let mut network = Vec::new();
        for channel in 0..CHANNELS {
            let channel = if channel == 0 { lane } else { channel };
            network.push(self.channel(i, channel).await);
        }
        self.validators[i] = Some(Validator::start(
            context,
            &self.setup,
            self.keys[i].clone(),
            &format!("validator-{i}"),
            network,
            self.oracle.control(name(&self.keys[i].public_key())),
            self.connector(i),
            CacheRef::new(NZU16!(4096), NZUsize!(256)),
        ));
    }

    /// Kills a validator. Its storage survives.
    pub async fn stop(&mut self, i: usize) {
        for handle in self.validators[i].take().expect("running").handles {
            handle.abort();
            let _ = handle.await;
        }
    }

    /// Cuts these validators off from everyone, or connects them again.
    pub async fn isolate(&self, alone: &[usize], cut: bool) {
        let names: Vec<_> = self.keys.iter().map(|key| name(&key.public_key())).collect();
        for (i, from) in names.iter().enumerate() {
            for (j, to) in names.iter().enumerate() {
                if i == j || !alone.contains(&i) && !alone.contains(&j) {
                    continue;
                }
                let changed = match cut {
                    true => self.oracle.remove_link(*from, *to).await,
                    false => self.oracle.add_link(*from, *to, link()).await,
                };
                changed.expect("the link changes");
            }
        }
    }

    /// How many files the log called `name` of validator `i` has, and whether the first one of
    /// all is still there.
    pub async fn files(&self, i: usize, name: &str) -> (usize, bool) {
        let partition = format!("validator-{i}-{name}_data");
        let files = self.context.scan(&partition).await.expect("the log exists");
        (files.len(), files.iter().any(|file| file.iter().all(|byte| *byte == 0)))
    }

    /// Submits a payment through one validator of its chain.
    pub fn transfer(&self, transfer: Transfer) {
        let _ = self.validators.iter().flatten().any(|v| v.transfer(transfer.clone()));
    }

    /// Asks both chains for a merged block, or one to run a program, through one validator that
    /// belongs to both.
    pub fn request(&self, request: &Request) {
        let shared = |v: &&Validator| v.bases.iter().all(Option::is_some);
        self.validators.iter().flatten().find(shared).expect("one is running").request(request);
    }

    /// Whether any validator currently holds connections to the partner chain.
    pub fn merging(&self) -> bool {
        self.validators.iter().flatten().any(|v| v.merger.connected())
    }

    /// Lets validator `i` widen its peer set to both chains, and narrow it to its own.
    fn connector(&self, i: usize) -> Box<dyn Fn(bool) + Send> {
        let manager = self.oracle.control(name(&self.keys[i].public_key())).manager();
        let set = |peers: Vec<usize>| -> Set<Name> {
            peers
                .iter()
                .map(|&j| name(&self.keys[j].public_key()))
                .try_collect()
                .expect("distinct keys")
        };
        let narrow = set((0..self.keys.len()).filter(|&j| self.setup.neighbors(i, j)).collect());
        let wide = set((0..self.keys.len()).collect());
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
                let state = v.bases[chain.index()].as_ref()?.finalized();
                Some((State::clone(&state), v.merger.history(chain)))
            })
            .collect()
    }

    /// Height from which validator `i` synced the state of `chain`, or zero.
    pub fn synced(&self, i: usize, chain: Chain) -> u64 {
        let validator = self.validators[i].as_ref().expect("running");
        validator.bases[chain.index()].as_ref().expect("a member").synced()
    }

    /// Waits until every running member of `chain` satisfies `check`. Returns whether it did
    /// within `limit`.
    pub async fn wait(
        &self,
        chain: Chain,
        limit: Duration,
        check: impl Fn(&State, &History) -> bool,
    ) -> bool {
        let members = (0..self.keys.len())
            .filter(|&i| self.setup.graph.is_member(chain, i) && self.validators[i].is_some())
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
