//! Assembles one validator: the lane, and a Simplex engine per base chain it belongs to.
use crate::{
    base::{self, Actor, Base},
    market::{self, Contracts},
    merger::{Decisions, Host, MAX_ITEM, Merger},
    rollup::{Contract, Operator},
    state::State,
    tx::{Asset, MAX_VALIDATORS, Request, Scheme, Transfer, UserId},
};
use chimera_lane::keys::{Name, PrivateKey, PublicKey, name};
use chimera_lane::{Chain, Engine, EngineConfig, Graph};
use commonware_codec::Encode as _;
use commonware_consensus::{
    simplex::{self, ForwardPolicy, SkipBudget, SkipPolicy, elector::RoundRobin},
    types::{Epoch, ViewDelta},
};
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, sha256::Digest};
use commonware_p2p::{Blocker, Receiver, Sender};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, Handle, Metrics, Spawner, Storage, buffer::paged::CacheRef};
use commonware_utils::{NZDuration, NZU64, NZUsize, TryCollect as _, ordered::BiMap};
use rand::CryptoRng;
use std::{
    collections::BTreeMap,
    num::{NonZeroU64, NonZeroUsize},
    time::Duration,
};

/// Network channels every validator must register, numbered from zero.
pub const CHANNELS: u64 = 9;
/// Largest message on any channel, in bytes.
pub const MAX_MESSAGE_SIZE: u32 = base::MAX_MESSAGE as u32 + 1024;
const MAILBOX: NonZeroUsize = NZUsize!(1024);

/// What all validators of both chains agree on.
#[derive(Clone)]
pub struct Setup {
    /// Validators of both chains. Positions are the indices used by `graph`.
    pub validators: Vec<PublicKey>,
    /// Who belongs to which chain.
    pub graph: Graph,
    /// Initial balances on each chain.
    pub accounts: [BTreeMap<UserId, u64>; 2],
    /// What else each chain starts with.
    pub contracts: [Contracts; 2],
    /// Time a leader waits before offering a block. Must be well below one second.
    pub block_time: Duration,
    /// First round length of a merged block. Should exceed five network delays.
    pub merge_timeout: Duration,
    /// How long to wait for the partner's join before proposing to abort.
    pub patience: Duration,
    /// How long after a join chain B gives up its say on a merge that is not decided, see
    /// [`Exit`](crate::tx::Exit). It depends on chain A then, so this should be much longer than
    /// `patience`. Only matters if the chains share few validators.
    pub give_up: Duration,
    /// The contract that decides about merges, if both chains are [rollups](crate::rollup).
    pub l1: Option<crate::rollup::L1>,
    /// Base chain blocks from one state commitment to the next. Must be positive. Validators that
    /// miss more than twice as many skip them with a state sync.
    pub checkpoint: u64,
    /// How many blocks a rollup makes at most on top of a merge that the L1 has not decided. Then it waits
    /// for the L1. It joins no more merges after half of that. Validators have to keep all these blocks, and
    /// a missed deadline undoes them. Should be much more than it makes until the deadline.
    pub max_open: u64,
}

impl Setup {
    /// Whether validators `i` and `j` share a chain, and so are always connected.
    pub fn neighbors(&self, i: usize, j: usize) -> bool {
        Chain::ALL.iter().any(|c| self.graph.is_member(*c, i) && self.graph.is_member(*c, j))
    }

    fn committee(&self, chain: Chain) -> BiMap<Name, PublicKey> {
        let members =
            self.validators.iter().enumerate().filter(|(i, _)| self.graph.is_member(chain, *i));
        let set: BiMap<Name, PublicKey> =
            members.map(|(_, key)| (name(key), key.clone())).try_collect().expect("distinct keys");
        assert!(set.len() <= MAX_VALIDATORS, "too many validators");
        set
    }

    /// # Panics
    ///
    /// If there is more than `u64::MAX` of an asset.
    fn genesis(&self) -> [State; 2] {
        let mut states = market::genesis(&self.accounts, &self.contracts).expect("the supply fits");
        if self.graph.needed() > 0 {
            let give_up = self.give_up.as_millis().max(1) as u64;
            states.iter_mut().for_each(|state| state.give_up = give_up);
        }
        if self.l1.is_some() {
            // If the committees are stuck, the L1 settles the merge.
            for state in &mut states {
                (state.rollup, state.give_up) = (true, 0);
            }
        }
        states
    }

    /// Puts the contract for these rollups on their L1. `wait` and `patience` are in milliseconds, see
    /// [`Contract::new`](crate::rollup::Contract::new). Returns an operator for each.
    ///
    /// # Panics
    ///
    /// If they are not rollups.
    pub fn deploy(&self, wait: u64, patience: u64) -> [Operator; 2] {
        let (states, origin) = (self.genesis(), self.digest());
        let committees =
            Chain::ALL.map(|c| Scheme::verifier(&self.chain_namespace(c), self.committee(c)));
        let contract = Contract::new(committees, origin, &states, wait, patience);
        self.l1.as_ref().expect("they have an L1").deploy(contract);
        let [a, b] = states;
        [Operator::new(Asset::A, origin, a), Operator::new(Asset::B, origin, b)]
    }

    /// Commits to everything the chains start from, so that validators with different settings
    /// cannot mistake each other's signatures.
    fn digest(&self) -> Digest {
        let mut hasher = Sha256::default();
        hasher.update(&(self.validators.len() as u64).to_be_bytes());
        for (i, key) in self.validators.iter().enumerate() {
            let [a, b] = Chain::ALL.map(|c| self.graph.is_member(c, i) as u8);
            hasher.update(key).update(&[a, b]);
        }
        for state in self.genesis() {
            let state = state.encode();
            hasher.update(&(state.len() as u64).to_be_bytes()).update(&state);
        }
        hasher.update(&self.checkpoint.to_be_bytes());
        if self.l1.is_some() {
            hasher.update(&self.max_open.to_be_bytes());
        }
        if self.graph.needed() > 0 {
            hasher.update(&(self.graph.needed() as u64).to_be_bytes());
        }
        hasher.finalize().1
    }

    /// Entries per file of the logs. A chain adds about two per block, so that every other
    /// checkpoint makes a file obsolete.
    fn section(&self) -> NonZeroU64 {
        NonZeroU64::new(self.checkpoint.saturating_mul(4)).expect("checkpoints are above zero")
    }

    fn namespace(&self, name: &[u8]) -> Vec<u8> {
        [b"chimera-merge-", name, b"-", self.digest().as_ref()].concat()
    }

    fn chain_namespace(&self, chain: Chain) -> Vec<u8> {
        self.namespace(match Asset::from(chain) {
            Asset::A => b"chain-a",
            Asset::B => b"chain-b",
        })
    }
}

/// One running validator.
pub struct Validator {
    /// Its lane application.
    pub merger: Merger,
    /// The base chains it validates.
    pub bases: [Option<Base>; 2],
    /// Its tasks. None of them ends while the validator is healthy.
    pub handles: Vec<Handle<()>>,
}

impl Validator {
    /// Starts validator `signer`. `network` holds [`CHANNELS`] channels in order, and `connect`
    /// opens (`true`) and closes connections to the partner chain's validators.
    ///
    /// Storage lives under partitions that start with `name`.
    ///
    /// # Panics
    ///
    /// If the signer is not in `setup`, or the number of channels is wrong.
    #[allow(clippy::too_many_arguments)]
    pub fn start<E, S, R, B>(
        context: E,
        setup: &Setup,
        signer: PrivateKey,
        name: &str,
        network: Vec<(S, R)>,
        blocker: B,
        connect: Box<dyn Fn(bool) + Send>,
        page_cache: CacheRef,
    ) -> Self
    where
        E: Clock + CryptoRng + Spawner + Storage + Metrics,
        S: Sender<Name = Name>,
        R: Receiver<Name = Name>,
        B: Blocker<Name = Name>,
    {
        assert_eq!(network.len() as u64, CHANNELS);
        let mut network = network.into_iter();
        let mut channel = || network.next().expect("counted");
        let public = signer.public_key();
        let index = setup.validators.iter().position(|v| *v == public).expect("not a validator");
        let genesis = setup.digest();
        let start = setup.genesis();
        let verifiers =
            Chain::ALL.map(|c| Scheme::verifier(&setup.chain_namespace(c), setup.committee(c)));
        let clock = context.child("clock");
        connect(false);
        let host = Host {
            now: Box::new(move || clock.current()),
            connect,
            patience: setup.patience,
            skips: setup.graph.needed() > 0 || setup.l1.is_some(),
            l1: setup.l1.clone().map(|l1| -> Box<dyn Decisions> { Box::new(l1) }),
        };
        let merger = Merger::new(host, verifiers, genesis);
        let config = EngineConfig {
            lane: chimera_lane::Config {
                namespace: setup.namespace(b"lane"),
                signer: signer.clone(),
                validators: setup.validators.clone(),
                graph: setup.graph.clone(),
                genesis,
                timeout: setup.merge_timeout,
                max_timeout: setup.merge_timeout * 10,
                retention: 100,
            },
            max_payload: MAX_ITEM,
            partition: format!("{name}-lane"),
            section: setup.section(),
            page_cache: page_cache.clone(),
            mailbox_size: MAILBOX,
        };
        let (engine, lane) = Engine::new(context.child("lane"), config, merger.clone());
        let mut handles = vec![engine.start(channel())];

        let bases = Chain::ALL.map(|chain| {
            let [blocks, votes, certificates, resolver] = std::array::from_fn(|_| channel());
            if !setup.graph.is_member(chain, index) {
                // The partner's validators address everyone they are connected to.
                for (_, receiver) in [blocks, votes, certificates, resolver] {
                    handles.push(discard(context.child("discard"), receiver));
                }
                return None;
            }
            let label = ["chain_a", "chain_b"][chain.index()];
            let context = context.child(label);
            let config = base::Config {
                chain,
                genesis: start[chain.index()].clone(),
                block_time: setup.block_time,
                checkpoint: setup.checkpoint,
                max_open: setup.max_open,
                partition: format!("{name}-{label}-blocks"),
                section: setup.section(),
                page_cache: page_cache.clone(),
                mailbox_size: MAILBOX,
            };
            let (actor, base) =
                Actor::new(context.child("blocks"), config, merger.clone(), lane.clone());
            handles.push(actor.start(blocks));
            let namespace = setup.chain_namespace(chain);
            let config = simplex::Config {
                scheme: Scheme::signer(&namespace, setup.committee(chain), signer.clone())
                    .expect("is a member"),
                elector: RoundRobin::<Sha256>::default(),
                blocker: blocker.clone(),
                automaton: base.clone(),
                relay: base.clone(),
                reporter: base.clone(),
                partition: format!("{name}-{label}-votes"),
                mailbox_size: MAILBOX,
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
            let engine = simplex::Engine::new(context.child("consensus"), config);
            handles.push(engine.start(votes, certificates, resolver));
            Some(base)
        });
        Self { merger, bases, handles }
    }

    /// Queues a payment. Returns whether this validator belongs to the payment's chain.
    pub fn transfer(&self, transfer: Transfer) -> bool {
        let base = &self.bases[transfer.asset as usize];
        base.as_ref().map(|base| base.transfer(transfer)).is_some()
    }

    /// Asks every chain this validator belongs to for a merged block. If the program only concerns
    /// one chain, asks just that one to run it.
    pub fn request(&self, request: &Request) {
        let local = request.local();
        for (base, chain) in self.bases.iter().zip(Chain::ALL) {
            if let Some(base) = base
                && local.is_none_or(|only| only == chain.into())
            {
                base.request(request.clone());
            }
        }
    }
}

fn discard(context: impl Spawner, mut receiver: impl Receiver) -> Handle<()> {
    context.spawn(move |_| async move { while receiver.recv().await.is_ok() {} })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn networks_that_start_differently_do_not_mix() {
        let key = |seed| PrivateKey::from_seed(seed).public_key();
        let setup = Setup {
            validators: (0..8).map(key).collect(),
            graph: Graph::new(0..7, 1..8).unwrap(),
            accounts: [[(UserId::new(&key(9)), 5)].into(), BTreeMap::new()],
            contracts: Default::default(),
            block_time: Duration::ZERO,
            merge_timeout: Duration::ZERO,
            patience: Duration::ZERO,
            give_up: Duration::ZERO,
            l1: None,
            checkpoint: 1,
            max_open: 1,
        };
        let changes: [fn(&mut Setup); 13] = [
            |s| s.l1 = Some(Default::default()),
            |s| (s.l1, s.max_open) = (Some(Default::default()), 2),
            |s| s.accounts[0].clear(),
            |s| s.accounts.swap(0, 1),
            |s| s.contracts[0].cash = 1,
            |s| s.contracts[1].reserves = [1, 1],
            |s| s.contracts[0].price = 1,
            |s| s.contracts[0].oracle = Some(UserId::new(&s.validators[0])),
            |s| s.contracts[0].treasurer = Some(UserId::new(&s.validators[0])),
            |s| s.contracts[0].min_fee = 1,
            |s| s.contracts[0].key_fee = 1,
            |s| s.graph = Graph::with_few_shared(0..7, 1..8, 0).unwrap(),
            |s| s.graph = Graph::with_few_shared(0..7, 1..8, 3).unwrap(),
        ];
        let mut digests = std::collections::HashSet::new();
        for change in changes {
            let mut other = setup.clone();
            change(&mut other);
            assert_ne!(other.digest(), setup.digest());
            assert!(digests.insert(other.digest()));
        }
    }
}
