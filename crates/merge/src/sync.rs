//! State sync: how a validator that is far behind gets a chain's accounts without its old blocks.
//!
//! Every so many blocks, a block commits to the state after it. A certificate for that block, or
//! for a later one, then proves the state. It travels in chunks that can be checked one by one, so
//! different peers can send them and a faulty one cannot spoil the rest.
use crate::{
    state::State,
    tx::{Asset, Header, MAX_ITEMS, MAX_VALIDATORS, Scheme, record},
};
use bytes::{Buf as _, BufMut, Bytes, BytesMut};
use chimera_lane::keys::Name;
use commonware_codec::{
    Buf, DecodeExt as _, Encode as _, EncodeSize, Error, RangeCfg, Read, Write,
};
use commonware_consensus::simplex::types::Finalization;
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
use std::{
    collections::BTreeMap,
    time::{Duration, SystemTime},
};

/// Size of all chunks but the last.
const CHUNK: usize = 128 * 1024;
/// Most chunks in a state, so that a manifest fits into one message. Allows 1 GiB.
const MAX_CHUNKS: usize = 8192;
/// Chunks to wait for at a time.
const WINDOW: usize = 8;
/// How long to collect offers before choosing one.
const COLLECT: Duration = Duration::from_millis(500);
/// How long to wait for a chunk before asking someone else.
const PATIENCE: Duration = Duration::from_secs(1);
/// How long to go on without a single new chunk. The peers may have moved on to a newer state.
const STALLED: Duration = Duration::from_secs(5);

record!(
    /// Proves the state after a finalized block.
    Manifest {
        /// The block that commits to the state, and those after it up to the certified one.
        headers: Vec<Header> = (RangeCfg::from(1..=MAX_ITEMS), ()),
        /// Certificate for the last block, which finalizes all of them.
        finalization: Finalization<Scheme, Digest> = MAX_VALIDATORS,
        /// Digests of the state's chunks.
        chunks: Vec<Digest> = (RangeCfg::from(..=MAX_CHUNKS), ()),
    }
);

fn split(state: &Bytes) -> impl Iterator<Item = Bytes> {
    (0..state.len()).step_by(CHUNK).map(|i| state.slice(i..state.len().min(i + CHUNK)))
}

fn digests(state: &Bytes) -> Vec<Digest> {
    split(state).map(|chunk| Sha256::hash(&[&chunk])).collect()
}

fn root(chunks: &[Digest]) -> Digest {
    let chunks: Vec<&[u8]> = chunks.iter().map(|chunk| chunk.as_ref()).collect();
    Sha256::hash(&[b"chimera-merge-state", &chunks.concat()])
}

/// The digest with which a block commits to `state`.
pub(crate) fn commitment(state: &State) -> Digest {
    root(&digests(&state.encode()))
}

impl Manifest {
    /// The block whose state this is.
    pub fn block(&self) -> &Header {
        &self.headers[0]
    }

    /// Whether the certificate, if genuine, proves that this is the state of a block of `chain`.
    fn links(&self, chain: Asset) -> bool {
        let below = |header: &Header| header.digest();
        let linked = self.headers.windows(2).all(|pair| pair[1].parent == below(&pair[0]));
        linked
            && self.headers.iter().all(|header| header.chain == chain)
            && self.headers.last().map(below) == Some(self.finalization.proposal.payload)
            && self.block().state == Some(root(&self.chunks))
    }
}

/// A state with its proof, ready to be sent to others.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub(crate) manifest: Manifest,
    state: Bytes,
}

impl Write for Snapshot {
    fn write(&self, buf: &mut impl BufMut) {
        self.manifest.write(buf);
        self.state.write(buf);
    }
}

impl EncodeSize for Snapshot {
    fn encode_size(&self) -> usize {
        self.manifest.encode_size() + self.state.encode_size()
    }
}

impl Read for Snapshot {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let manifest = Manifest::read_cfg(buf, &())?;
        Ok(Self { manifest, state: Bytes::read_cfg(buf, &RangeCfg::from(..))? })
    }
}

impl Snapshot {
    /// Packs the state after the first of `headers`. Returns `None` if it is too large to send.
    pub fn new(
        state: &State,
        headers: Vec<Header>,
        finalization: Finalization<Scheme, Digest>,
    ) -> Option<Self> {
        let state = state.encode();
        let chunks = digests(&state);
        let fits = chunks.len() <= MAX_CHUNKS;
        fits.then_some(Self { manifest: Manifest { headers, finalization, chunks }, state })
    }

    /// The state, if it is the one after the manifest's block.
    pub fn state(&self) -> Option<State> {
        let state = State::decode(self.state.clone()).ok()?;
        let block = self.manifest.block();
        let matches = state.height == block.height && state.lane_height == block.lane_height;
        matches.then_some(state)
    }

    pub(crate) fn chunk(&self, index: u64) -> Option<Bytes> {
        split(&self.state).nth(usize::try_from(index).ok()?)
    }
}

/// What to send to get a state.
#[allow(clippy::large_enum_variant)] // Short-lived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Ask {
    /// Ask everyone for the newest state after this height.
    Offers(u64),
    /// Ask one peer for a chunk of the state with this commitment.
    Chunk(Name, Digest, u64),
}

struct Download {
    manifest: Manifest,
    /// Who has it.
    peers: Vec<Name>,
    turn: usize,
    chunks: Vec<Option<Bytes>>,
    missing: usize,
    /// When each chunk was last asked for, unless it is here.
    asked: BTreeMap<usize, SystemTime>,
    /// When the last chunk arrived.
    progress: SystemTime,
}

/// Downloads a state. It has no input or output of its own.
pub(crate) struct Sync {
    chain: Asset,
    /// Whether a state is needed.
    active: bool,
    offers: Vec<(Manifest, Vec<Name>)>,
    /// When to look at the offers, or to ask for some.
    choose: SystemTime,
    download: Option<Download>,
}

impl Sync {
    pub fn new(chain: Asset) -> Self {
        let choose = SystemTime::UNIX_EPOCH;
        Self { chain, active: false, offers: Vec::new(), choose, download: None }
    }

    /// Stops, because no state is needed.
    pub fn stop(&mut self) {
        *self = Self::new(self.chain);
    }

    /// What to send now to get a state after `height`. Call it often while one is needed.
    pub fn step(&mut self, height: u64, now: SystemTime) -> Vec<Ask> {
        self.active = true;
        self.download
            .take_if(|d| d.manifest.block().height <= height || d.progress + STALLED <= now);
        let mut asks = Vec::new();
        if self.download.is_none() && self.choose <= now {
            // A faulty peer can only offer states that were real once. Most peers have the newest.
            self.offers.retain(|(manifest, _)| manifest.block().height > height);
            let offers = std::mem::take(&mut self.offers).into_iter();
            let best = offers.max_by_key(|(m, peers)| (peers.len(), m.block().height));
            self.choose = now + COLLECT;
            match best {
                Some((manifest, peers)) => {
                    let missing = manifest.chunks.len();
                    let chunks = vec![None; missing];
                    let (turn, asked, progress) = (0, BTreeMap::new(), now);
                    let download =
                        Download { manifest, peers, turn, chunks, missing, asked, progress };
                    self.download = Some(download);
                }
                None => asks.push(Ask::Offers(height)),
            }
        }
        if let Some(download) = &mut self.download {
            download.ask(now, &mut asks);
        }
        asks
    }

    /// Notes that a peer has a state. `genuine` checks a certificate, which takes a while.
    pub fn offer(
        &mut self,
        from: &Name,
        manifest: Manifest,
        genuine: impl FnOnce(&Finalization<Scheme, Digest>) -> bool,
    ) {
        let same = |other: &Manifest| other.block().state == manifest.block().state;
        if let Some(download) = &mut self.download {
            if same(&download.manifest) && !download.peers.contains(from) {
                download.peers.push(*from);
            }
            return;
        }
        if !self.active || self.offers.iter().any(|(_, peers)| peers.contains(from)) {
            return; // One each.
        }
        if let Some((_, peers)) = self.offers.iter_mut().find(|(m, _)| same(m)) {
            peers.push(*from);
        } else if manifest.links(self.chain) && genuine(&manifest.finalization) {
            self.offers.push((manifest, vec![*from]));
        }
    }

    /// Takes in a chunk. Returns the state once it is complete.
    pub fn chunk(
        &mut self,
        state: Digest,
        index: u64,
        chunk: Bytes,
        now: SystemTime,
    ) -> Option<Snapshot> {
        let download = self.download.as_mut()?;
        let index = usize::try_from(index).ok()?;
        let expected = download.manifest.chunks.get(index)?;
        if download.manifest.block().state != Some(state)
            || download.chunks[index].is_some()
            || Sha256::hash(&[&chunk]) != *expected
        {
            return None;
        }
        download.chunks[index] = Some(chunk);
        download.missing -= 1;
        download.asked.remove(&index);
        download.progress = now;
        if download.missing > 0 {
            return None;
        }
        let Download { manifest, chunks, .. } = self.download.take()?;
        let mut state = BytesMut::new();
        chunks.into_iter().flatten().for_each(|chunk| state.extend_from_slice(chunk.chunk()));
        Some(Snapshot { manifest, state: state.freeze() })
    }
}

impl Download {
    /// Keeps a few requests going, spread over the peers.
    fn ask(&mut self, now: SystemTime, asks: &mut Vec<Ask>) {
        let late: Vec<usize> =
            self.asked.iter().filter(|(_, at)| **at + PATIENCE <= now).map(|(i, _)| *i).collect();
        let free = WINDOW - self.asked.len();
        let new = (0..self.chunks.len())
            .filter(|i| self.chunks[*i].is_none() && !self.asked.contains_key(i))
            .take(free);
        let state = self.manifest.block().state.expect("checked");
        for index in late.into_iter().chain(new.collect::<Vec<_>>()) {
            self.turn = (self.turn + 1) % self.peers.len();
            self.asked.insert(index, now);
            asks.push(Ask::Chunk(self.peers[self.turn], state, index as u64));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tx::User as _;
    use crate::{
        merger::tests::{certify, schemes},
        tx::Block,
    };
    use chimera_lane::keys::PrivateKey;
    use chimera_lane::keys::name;
    use commonware_cryptography::Signer as _;

    const START: SystemTime = SystemTime::UNIX_EPOCH;

    fn peer(i: u64) -> Name {
        name(&PrivateKey::from_seed(i).public_key())
    }

    /// The state after the block at `height`, with `accounts` accounts.
    fn snapshot(height: u64, accounts: u64) -> (State, Snapshot) {
        let mut state =
            State::new((0..accounts).map(|i| (PrivateKey::from_seed(i).id(), i)).collect());
        state.height = height;
        let parent = Sha256::hash(&[b"parent"]);
        let block = Block {
            chain: Asset::A,
            parent,
            height,
            time: 0,
            lane_height: 0,
            lane_tip: Digest::from([0; 32]),
            yielded: false,
            from_l1: false,
            transfers: vec![],
            calls: vec![],
            ethereum: vec![],
            join: None,
            exit: None,
            state: Some(commitment(&state)),
        };
        let next =
            Block { parent: block.digest(), height: height + 1, state: None, ..block.clone() };
        let certificate = certify(&next, &schemes(Asset::A)[..3]);
        let headers = vec![block.header(), next.header()];
        let snapshot = Snapshot::new(&state, headers, certificate).unwrap();
        (state, snapshot)
    }

    fn genuine(f: &Finalization<Scheme, Digest>) -> bool {
        f.verify(&mut rand::rng(), &schemes(Asset::A)[0], &commonware_parallel::Sequential)
    }

    fn sync(offers: &[(u64, &Manifest)]) -> Sync {
        let mut sync = Sync::new(Asset::A);
        assert_eq!(sync.step(5, START), [Ask::Offers(5)]);
        for (from, manifest) in offers {
            sync.offer(&peer(*from), (*manifest).clone(), genuine);
        }
        sync
    }

    #[test]
    fn a_state_arrives_despite_faulty_peers() {
        let (state, good) = snapshot(20, 9000);
        assert_eq!(good.state().as_ref(), Some(&state));
        let chunks = good.manifest.chunks.len();
        assert!(chunks > 2, "{chunks}");
        let (_, old) = snapshot(10, 1);
        let mut sync = sync(&[(1, &old.manifest), (2, &good.manifest), (3, &good.manifest)]);
        assert_eq!(sync.step(5, START), [], "waits for more offers");
        // Peer 2 only sends garbage. Peer 3 answers.
        let (mut now, mut result) = (START + COLLECT, None);
        while result.is_none() {
            assert!(now < START + 20 * PATIENCE, "stalled");
            for ask in sync.step(5, now) {
                let Ask::Chunk(from, id, index) = ask else { panic!("has an offer") };
                assert_eq!(Some(id), good.manifest.block().state, "most peers have this one");
                let chunk = if from == peer(3) { good.chunk(index).unwrap() } else { "bad".into() };
                result = result.or(sync.chunk(id, index, chunk, now));
            }
            now += PATIENCE;
        }
        assert_eq!(result, Some(good));
    }

    #[test]
    fn only_proven_states_are_accepted() {
        let (_, good) = snapshot(20, 10);
        let (_, other) = snapshot(20, 11);
        let try_offer = |change: &dyn Fn(&mut Manifest)| {
            let mut manifest = good.manifest.clone();
            change(&mut manifest);
            let mut sync = sync(&[(1, &manifest)]);
            matches!(sync.step(5, START + COLLECT)[..], [Ask::Chunk(..), ..])
        };
        assert!(try_offer(&|_| {}));
        assert!(!try_offer(&|m| m.chunks = other.manifest.chunks.clone()), "another state");
        assert!(
            !try_offer(&|m| {
                m.chunks = other.manifest.chunks.clone();
                m.headers[0] = other.manifest.headers[0].clone();
            }),
            "a block that the certified one does not build on"
        );
        assert!(!try_offer(&|m| m.headers = other.manifest.headers.clone()), "not certified");
        assert!(
            !try_offer(&|m| {
                m.headers.pop();
            }),
            "certificate for a block that is not shown"
        );
        assert!(
            !try_offer(&|m| {
                m.headers.remove(0);
            }),
            "a block without a commitment"
        );
        // Certified by another chain's validators.
        let tip = Block {
            join: None,
            exit: None,
            transfers: vec![],
            calls: vec![],
            ethereum: vec![],
            chain: Asset::A,
            parent: good.manifest.headers[0].digest(),
            height: 21,
            time: 0,
            lane_height: 0,
            lane_tip: Digest::from([0; 32]),
            yielded: false,
            from_l1: false,
            state: None,
        };
        assert_eq!(tip.header(), good.manifest.headers[1]);
        let forged = certify(&tip, &schemes(Asset::B)[..3]);
        assert!(!try_offer(&|m| m.finalization = forged.clone()), "wrong quorum");
    }

    #[test]
    fn a_download_that_stalls_starts_over() {
        let (_, first) = snapshot(20, 10);
        let (_, second) = snapshot(36, 10);
        let mut sync = sync(&[(1, &first.manifest)]);
        let mut now = START + COLLECT;
        assert!(matches!(sync.step(5, now)[..], [Ask::Chunk(..)]));
        // Nobody has it any more.
        now += STALLED;
        assert_eq!(sync.step(5, now), [Ask::Offers(5)]);
        sync.offer(&peer(2), second.manifest.clone(), genuine);
        now += COLLECT;
        let Ask::Chunk(_, id, index) = sync.step(5, now).remove(0) else { panic!() };
        assert_eq!(sync.chunk(id, index, second.chunk(index).unwrap(), now), Some(second));
    }
}
