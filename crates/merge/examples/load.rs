//! Measures the lane's per-peer limits: what honest validators use, what a flood costs.
//!
//! `cargo run --release -p chimera-merge --example load -- costs` times single packets.
//! `... -- run <merges at once> <seconds> <mode> <directory>` runs
//! eight validators in real time, with real signatures and disks and a simulated network. Modes:
//! `none`, `restart` (validator 5 is away for the second quarter of the time), `return` (the same
//! while validator 1 is silent), `bids` (chains charge for programs, whose owners pay up to different
//! limits), or a flood by
//! validator 1, which then does nothing else: `silent`, `submissions`,
//! `resubmissions` (of a real claim), `summaries`, `requests`.
use bytes::Bytes;
use chimera_lane::keys::{Name, PrivateKey, name};
use chimera_lane::{Application, Chain, Content, Graph, Have, Key, Node, Packet, Signed};
use chimera_merge::{
    market::Contracts,
    merger::{Host, MAX_PAYLOAD, Merger},
    state::State,
    tx::{Asset, Block, Claim, Fee, Merge, Op, Request, Scheme, User as _, UserId},
    validator::{CHANNELS, MAX_MESSAGE_SIZE, Setup, Validator},
};
use commonware_codec::{Decode as _, DecodeExt as _, Encode as _, EncodeSize as _};
use commonware_consensus::{
    simplex::types::{Finalization, Finalize, Proposal},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, sha256::Digest};
use commonware_p2p::{
    Message, Receiver, Recipients, Sender as _,
    simulated::{self, Link, Network},
};
use commonware_parallel::Sequential;
use commonware_runtime::{
    Clock as _, Quota, Runner as _, Spawner as _, Supervisor as _, buffer::paged::CacheRef, tokio,
};
use commonware_utils::{
    NZU16, NZU32, NZUsize, TryCollect as _, non_empty, ordered::BiMap, probability,
};
use std::{
    collections::{BTreeMap, HashMap},
    num::NonZeroUsize,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, Instant, SystemTime},
};

/// Least bid in mode `bids`.
const MIN_BID: u64 = 100;
const VALIDATORS: usize = 8;
const FLOODER: usize = 1;
/// Is away for a while in mode `restart`.
const TRAVELER: usize = 5;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        ["costs"] => costs(),
        ["run", merges, seconds, attack, dir] => {
            run(merges.parse().unwrap(), seconds.parse().unwrap(), attack, dir)
        }
        _ => eprintln!("usage: load costs | load run <merges> <seconds> <attack> <directory>"),
    }
}

fn user(asset: Asset, i: u64) -> PrivateKey {
    PrivateKey::from_seed(1000 + 2 * i + asset as u64)
}

/// `pairs` pairs of users swap one unit of each asset.
fn swap(first: u64, pairs: u64, nonce: u64) -> Request {
    swap_known(first, pairs, nonce, None, |_| false)
}

/// The same without the public keys that are `known`.
fn swap_known(
    first: u64,
    pairs: u64,
    nonce: u64,
    fee: Option<Fee>,
    known: impl Fn(&UserId) -> bool,
) -> Request {
    let users: Vec<[PrivateKey; 2]> =
        (first..first + pairs).map(|i| [Asset::A, Asset::B].map(|c| user(c, i))).collect();
    let ops = users.iter().flat_map(|[a, b]| {
        let step = |asset, from: &PrivateKey, to: &PrivateKey| Op::Move {
            chain: asset,
            asset,
            from: from.id(),
            to: to.id(),
            amount: 1,
        };
        [step(Asset::A, a, b), step(Asset::B, b, a)]
    });
    let keys: Vec<_> = users.iter().flatten().collect();
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap();
    let expires = now.as_millis() as u64 + 3_600_000;
    Request::sign_known(ops.collect(), nonce, fee, expires, &keys, known)
}

fn balances(users: u64) -> BTreeMap<UserId, u64> {
    let all = (0..users).flat_map(|i| [Asset::A, Asset::B].map(|c| user(c, i).id()));
    all.map(|key| (key, 1_000_000)).collect()
}

fn schemes(namespace: &[u8], n: u64) -> Vec<Scheme> {
    let keys: Vec<_> = (0..n).map(PrivateKey::from_seed).collect();
    let set: BiMap<_, _> =
        keys.iter().map(|k| k.public_key()).map(|k| (name(&k), k)).try_collect().unwrap();
    let signer = |k| Scheme::signer(namespace, set.clone(), k).unwrap();
    keys.into_iter().map(signer).collect()
}

/// A claim for a join of all these requests. The certificate is only valid for `namespace`.
fn claim(namespace: &[u8], seq: u64, requests: &[Request], users: u64) -> Claim {
    let mut state = State::new(balances(users));
    let mut requests = requests.to_vec();
    requests.sort_by_cached_key(Request::rank);
    let mut join = state.join(Asset::A, requests).unwrap();
    join.seq = seq;
    let block = Block {
        chain: Asset::A,
        parent: Sha256::hash(&[b"parent"]),
        height: 1,
        time: 0,
        lane_height: 0,
        lane_tip: Digest::from([0; 32]),
        yielded: false,
        from_l1: false,
        transfers: vec![],
        calls: vec![],
        ethereum: vec![],
        join: Some(join),
        exit: None,
        state: None,
    };
    let signers = schemes(namespace, 7);
    let round = Round::new(Epoch::zero(), View::new(5));
    let proposal = Proposal::new(round, View::new(4), block.digest());
    let votes: Vec<_> =
        signers[..5].iter().map(|s| Finalize::sign(s, proposal.clone()).unwrap()).collect();
    let finalization =
        Finalization::from_finalizes(&signers[0], non_empty![@votes.iter()], &Sequential).unwrap();
    Claim { seq, block, headers: vec![], finalization }
}

fn costs() {
    let start = SystemTime::UNIX_EPOCH;
    let namespace = b"load";
    let validators: Vec<_> =
        (0..VALIDATORS as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
    let genesis = Sha256::hash(&[b"genesis"]);
    let host = || Host {
        skips: false,
        l1: None,
        now: Box::new(move || start),
        connect: Box::new(|_| {}),
        patience: Duration::from_secs(10),
    };
    let node = || {
        let verifiers = [0, 1].map(|_| schemes(namespace, 7).swap_remove(0));
        let config = chimera_lane::Config {
            namespace: namespace.to_vec(),
            signer: PrivateKey::from_seed(0),
            validators: validators.clone(),
            graph: Graph::new(0..7, 1..8).unwrap(),
            genesis,
            timeout: Duration::from_millis(500),
            max_timeout: Duration::from_secs(5),
            retention: 100,
        };
        Node::new(config, Merger::new(host(), verifiers, genesis), 0, vec![], start)
    };
    // Every packet comes at a later time, so that no limit applies.
    let time = |label: &str, node: &mut Node<Merger>, packets: Vec<Bytes>| {
        let _ = node.take_output();
        let (count, mut sent) = (packets.len(), 0);
        let begin = Instant::now();
        for (i, bytes) in packets.into_iter().enumerate() {
            let packet = Packet::decode_cfg(bytes, &MAX_PAYLOAD).unwrap();
            node.receive(&name(&validators[3]), packet, start + Duration::from_secs(i as u64 / 50));
            for (_, packet) in node.take_output().packets {
                sent += packet.encode().len();
            }
        }
        let each = begin.elapsed().as_secs_f64() * 1e6 / count as f64;
        println!("{label:46} {each:9.1} us each, {:9} bytes sent back", sent / count);
    };
    let submit = |c: &Claim| Packet::Submit(c.encode()).encode();

    let small: Vec<Request> = (0..130).map(|i| swap(i, 1, 0)).collect();
    let one = claim(namespace, 1, &small[..1], 1);
    time("submission: known", &mut node(), vec![submit(&one); 500]);
    let new =
        (0..100).map(|i| submit(&claim(namespace, i as u64 + 1, &small[i..=i], 130))).collect();
    time("submission: new, alone in its block", &mut node(), new);
    let batches: Vec<_> = (1..=20).map(|seq| claim(namespace, seq, &small, 130)).collect();
    let block = batches[0].clone();
    println!("a join of {} programs makes a claim of {} bytes", small.len(), block.encode_size());
    let mut full = node();
    time("submission: new, 130 programs", &mut full, batches.iter().map(submit).collect());
    time(
        "submission: forged, one swap",
        &mut node(),
        vec![submit(&claim(b"x", 1, &small[..1], 1)); 500],
    );
    let large = submit(&claim(b"x", 1, &[swap(0, 32, 0)], 32));
    time("submission: forged, 64 signatures", &mut node(), vec![large; 200]);

    // The same claims, taken apart.
    let part = |name: &str, f: &dyn Fn()| {
        let begin = Instant::now();
        (0..100).for_each(|_| f());
        println!("  {name:44} {:9.1} us each", begin.elapsed().as_secs_f64() * 1e4);
    };
    let bytes = block.encode();
    part("decode a claim of 130 programs", &|| {
        Claim::decode(bytes.clone()).unwrap();
    });
    part("digest of its block", &|| {
        std::hint::black_box(block.block.digest());
    });
    let verifier = schemes(namespace, 7).swap_remove(0);
    part("verify its certificate", &|| {
        assert!(block.finalization.verify(&mut rand::rng(), &verifier, &Sequential));
    });
    part("verify a request with 2 signatures", &|| assert!(small[0].verify()));
    let wide = swap(0, 32, 0);
    part("verify a request with 64 signatures", &|| assert!(wide.verify()));
    time("submission: known, 130 programs", &mut full, batches.iter().map(submit).collect());

    // What every validator does with the state at a checkpoint, and after a restart or a sync.
    for users in [20_000, 200_000, 1_000_000] {
        let accounts = (0..users).map(|i| (PrivateKey::from_seed(i).id(), i));
        let state = State::new(accounts.collect());
        let begin = Instant::now();
        let bytes = state.encode();
        for chunk in bytes.chunks(1 << 17) {
            std::hint::black_box(Sha256::hash(&[chunk]));
        }
        let (time, size) = (begin.elapsed().as_secs_f64() * 1e3, bytes.len() as f64 / 1e6);
        let begin = Instant::now();
        assert!(State::decode(bytes).is_ok_and(|other| other == state));
        let load = begin.elapsed().as_secs_f64() * 1e3;
        println!("{users} accounts: commit {time:.1} ms, load {load:.1} ms, {size:.1} MB");
    }

    let key = Key { height: 1, parent: genesis };
    let have = |tips: usize| {
        let tips = (0..tips).map(|i| Sha256::hash(&[&i.to_be_bytes()])).collect();
        Packet::Have(Have { key, round: 0, tips, heights: [0; 2], reply: false }).encode()
    };
    time("summary: empty", &mut node(), vec![have(0); 2000]);
    time("summary: 4096 unknown tips", &mut node(), vec![have(4096); 200]);
    time("summary: empty, 20 claims waiting", &mut full, vec![have(0); 200]);

    let request = |id: Digest| Packet::Request(key, vec![id]).encode();
    time("request: unknown message", &mut node(), vec![request(genesis); 2000]);
    let merge = Merge::Abort(block.clone());
    let leader = PrivateKey::from_seed(1);
    let content = Content::Proposal { round: 0, payload: merge.encode() };
    let proposal = Signed::sign(namespace, &leader, 1, key, content, vec![]);
    let mut holder = node();
    holder.receive(&name(&validators[1]), Packet::Message(proposal.clone()), start);
    assert_eq!(holder.take_output().records.len(), 2);
    time("request: a proposal", &mut holder, vec![request(proposal.id()); 500]);
    assert!(holder.app().verify(&key, &merge.encode()));
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    Submission,
    Summary,
    Requested,
    ReplyBytes,
}

/// Arrivals by kind, sender and receiver: when, and how many units.
type Traffic = Arc<Mutex<HashMap<(Kind, usize, usize), Vec<(f64, u64)>>>>;

/// Counts what a validator receives on the lane's channel.
#[derive(Debug)]
struct Tap<R> {
    inner: R,
    me: usize,
    peers: Vec<Name>,
    traffic: TrafficLog,
}

#[derive(Clone)]
struct TrafficLog(Traffic, Instant);

impl Default for TrafficLog {
    fn default() -> Self {
        Self(Traffic::default(), Instant::now())
    }
}

impl std::fmt::Debug for TrafficLog {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("TrafficLog")
    }
}

impl<R: Receiver<Name = Name>> Receiver for Tap<R> {
    type Error = R::Error;
    type Name = Name;

    async fn recv(&mut self) -> Result<Message<Name>, R::Error> {
        let (peer, bytes) = self.inner.recv().await?;
        let from = self.peers.iter().position(|p| *p == peer).unwrap();
        let size = bytes.len() as u64;
        // The first byte is the kind of packet. See `Packet` in the lane.
        let found = match bytes.as_ref().first() {
            Some(0) => Some((Kind::ReplyBytes, size)),
            Some(1) => Some((Kind::Summary, 1)),
            Some(2) => match Packet::decode_cfg(bytes.clone(), &MAX_PAYLOAD) {
                Ok(Packet::Request(_, ids)) => Some((Kind::Requested, ids.len() as u64)),
                _ => None,
            },
            Some(3) => Some((Kind::Submission, 1)),
            _ => None,
        };
        if let Some((kind, units)) = found {
            let now = self.traffic.1.elapsed().as_secs_f64();
            let mut traffic = self.traffic.0.lock().unwrap();
            traffic.entry((kind, from, self.me)).or_default().push((now, units));
        }
        Ok((peer, bytes))
    }

    fn capacity(&self) -> NonZeroUsize {
        self.inner.capacity()
    }
}

/// Units that an allowance of `rate` per second, and as much at once, would refuse.
fn refused(events: &[(f64, u64)], rate: f64) -> u64 {
    let (mut left, mut last, mut refused) = (rate, 0.0, 0);
    for (now, units) in events {
        left = f64::min(rate, left + (now - last) * rate);
        last = *now;
        let granted = u64::min(left as u64, *units);
        left -= granted as f64;
        refused += units - granted;
    }
    refused
}

fn cpu_seconds() -> f64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let fields: Vec<&str> = stat.rsplit(')').next().unwrap().split_whitespace().collect();
    (fields[11].parse::<f64>().unwrap() + fields[12].parse::<f64>().unwrap()) / 100.0
}

fn run(merges: u64, seconds: u64, attack: &str, dir: &str) {
    let config = tokio::Config::new()
        .with_worker_threads(NZUsize!(12))
        .with_storage_directory(std::path::Path::new(dir));
    let attack = attack.to_string();
    tokio::Runner::new(config).start(|context| async move {
        let keys: Vec<_> = (0..VALIDATORS as u64).map(PrivateKey::from_seed).collect();
        let peers: Vec<_> = keys.iter().map(|k| name(&k.public_key())).collect();
        let config = simulated::Config {
            max_size: MAX_MESSAGE_SIZE,
            max_peers_per_set: NZUsize!(VALIDATORS),
            disconnect_on_block: false,
            tracked_peer_sets: NZUsize!(1),
        };
        let (network, oracle) =
            Network::new_with_peers(context.child("network"), config, peers.clone()).await;
        network.start();
        for a in &peers {
            for b in peers.iter().filter(|b| *b != a) {
                let link = Link {
                    latency: Duration::from_millis(20),
                    jitter: Duration::from_millis(5),
                    success_rate: probability!(1.0),
                };
                oracle.add_link(*a, *b, link).await.unwrap();
            }
        }
        let setup = Setup {
            validators: keys.iter().map(|k| k.public_key()).collect(),
            graph: Graph::new(0..7, 1..8).unwrap(),
            accounts: [0, 1].map(|_| balances(merges)),
            contracts: [0, 1].map(|_| Contracts {
                min_bid: if attack == "bids" { MIN_BID } else { 0 },
                ..Contracts::default()
            }),
            block_time: Duration::from_millis(200),
            merge_timeout: Duration::from_millis(500),
            patience: Duration::from_secs(5),
            give_up: Duration::from_secs(60),
            l1: None,
            checkpoint: 256,
            max_open: u64::MAX,
        };
        let traffic = TrafficLog::default();
        let quota = Quota::per_second(NZU32!(10_000));
        let flooding = !["none", "restart", "bids"].contains(&attack.as_str());
        let restart = attack == "restart" || attack == "return";
        let received = Arc::new(AtomicU64::new(0));
        let start = async |i: usize| {
            let control = oracle.control(peers[i]);
            let mut network = Vec::new();
            for channel in 0..CHANNELS {
                let (sender, inner) = control.register(channel, quota).await.unwrap();
                let traffic = if channel == 0 { traffic.clone() } else { TrafficLog::default() };
                network.push((sender, Tap { inner, me: i, peers: peers.clone(), traffic }));
            }
            Validator::start(
                context.child("validator").with_attribute("index", i),
                &setup,
                keys[i].clone(),
                &format!("validator-{i}"),
                network,
                control,
                Box::new(|_| {}),
                CacheRef::new(NZU16!(4096), NZUsize!(1024)),
            )
        };
        let mut validators = Vec::new();
        for i in (0..VALIDATORS).filter(|i| *i != TRAVELER) {
            if i == FLOODER && flooding {
                let channel = oracle.control(peers[i]).register(0, quota).await.unwrap();
                let (kind, received) = (attack.clone(), received.clone());
                context.child("flood").spawn(|context| flood(context, channel, kind, received));
            } else {
                validators.push(start(i).await);
            }
        }
        let mut traveler = Some(start(TRAVELER).await);
        let (mut left, mut back, mut caught_up) = (false, None, None);
        let mut gaps = Vec::new(); // Merged blocks behind, every second.

        // Each group of accounts asks for its next merge as soon as the last one is settled.
        context.sleep(Duration::from_secs(1)).await;
        let watcher = validators.iter().find(|v| v.bases.iter().all(Option::is_some)).unwrap();
        let (begin, cpu) = (Instant::now(), cpu_seconds());
        let mut open: HashMap<Digest, (u64, u64, Instant)> = HashMap::new();
        let ask = |i, nonce| {
            let states = watcher.bases.each_ref().map(|base| base.as_ref().unwrap().finalized());
            // Bids a quarter more than the minimum now, up to 1 to 8 times the lowest one.
            let bid = |chain: usize| {
                let now = states[chain].current_bid();
                (now + now.div_ceil(4)).min(MIN_BID * (1 + i % 8))
            };
            let payer = user(Asset::A, i).id();
            let fee = (attack == "bids").then(|| Fee { payer, bid_a: bid(0), bid_b: bid(1) });
            let request = swap_known(i, 1, nonce, fee, |user| {
                states.iter().all(|state| state.keys().contains(user))
            });
            watcher.request(&request);
            (request.id(), (i, nonce, Instant::now()))
        };
        open.extend((0..merges).map(|i| ask(i, 0)));
        let (mut waits, mut failed, mut seen) = (Vec::new(), 0, 0);
        let mut bids = Vec::new(); // The minimum on both chains, whenever it changes.
        while begin.elapsed() < Duration::from_secs(seconds) {
            context.sleep(Duration::from_millis(25)).await;
            let history = watcher.merger.history(Chain::A);
            for (_, resolution) in history.resolutions.range(seen + 1..) {
                for (request, outcome) in &resolution.outcomes {
                    if let Some((i, nonce, since)) = open.remove(request) {
                        waits.push(since.elapsed().as_secs_f64());
                        failed += u64::from(!outcome.ran);
                        open.extend([ask(i, nonce + 1)]);
                    }
                }
            }
            seen = history.height;
            let now = watcher.bases.each_ref().map(|b| b.as_ref().unwrap().finalized().current_bid());
            if attack == "bids" && bids.last().is_none_or(|(_, last)| *last != now) {
                bids.push((begin.elapsed().as_secs(), now));
            }
            let quarter = Duration::from_secs(seconds) / 4;
            if restart && !left && begin.elapsed() > quarter {
                left = true;
                for handle in traveler.take().unwrap().handles {
                    handle.abort();
                    let _ = handle.await;
                }
            } else if restart && traveler.is_none() && begin.elapsed() > quarter * 2 {
                back = Some((Instant::now(), seen));
                traveler = Some(start(TRAVELER).await);
            }
            if let (Some((since, _)), Some(v)) = (back, &traveler)
                && since.elapsed().as_secs() >= gaps.len() as u64
            {
                gaps.push(seen.saturating_sub(v.merger.history(Chain::A).height));
            }
            if let (Some((since, _)), None, Some(v)) = (back, caught_up, &traveler)
                && v.merger.history(Chain::A).height >= seen
            {
                caught_up = Some(since.elapsed());
            }
        }
        let elapsed = begin.elapsed().as_secs_f64();
        let cpu = (cpu_seconds() - cpu) / elapsed;
        waits.sort_by(f64::total_cmp);
        let at = |q: f64| waits.get((waits.len() as f64 * q) as usize).copied().unwrap_or(f64::NAN);
        let mut text = format!(
            "{merges} at once, attack {attack}: {:.1} programs/s ({failed} failed) in {:.1} merged blocks/s, wait {:.2} s median, {:.2} s p95, {cpu:.1} cores for {} validators, {:.1} MB/s to the flooder\n",
            waits.len() as f64 / elapsed, seen as f64 / elapsed, at(0.5), at(0.95), validators.len() + 1,
            received.load(Ordering::Relaxed) as f64 / elapsed / 1e6,
        );
        if let Some((_, height)) = back {
            text += &format!("  back at height {height}, caught up after {caught_up:?}, behind by {gaps:?}\n");
        }
        if attack == "bids" {
            text += &format!("  minimum bids after seconds: {bids:?}\n");
        }
        let traffic = std::mem::take(&mut *traffic.0.lock().unwrap());
        for (kind, name, limit) in [
            (Kind::Submission, "submissions", 1000.0),
            (Kind::Summary, "summaries", 1000.0),
            (Kind::Requested, "requested messages", 0.0),
            (Kind::ReplyBytes, "message bytes", f64::from(4 << 20)),
        ] {
            let streams: Vec<_> = traffic
                .iter()
                .filter(|((k, from, _), _)| *k == kind && (!flooding || *from != FLOODER))
                .map(|(_, events)| events)
                .collect();
            let peak = |events: &Vec<(f64, u64)>| {
                let mut seconds: BTreeMap<u64, u64> = BTreeMap::new();
                events.iter().for_each(|(t, n)| *seconds.entry(*t as u64).or_default() += n);
                seconds.into_values().max().unwrap_or(0)
            };
            let peak = streams.iter().map(|s| peak(s)).max().unwrap_or(0);
            let average = streams.iter().flat_map(|s| s.iter()).map(|(_, n)| n).sum::<u64>() as f64
                / elapsed / streams.len().max(1) as f64;
            let total: u64 = streams.iter().flat_map(|s| s.iter()).map(|(_, n)| n).sum();
            let dropped: u64 = streams.iter().map(|s| refused(s, limit)).sum();
            let mut needed = 1;
            while streams.iter().any(|s| refused(s, needed as f64) > 0) {
                needed += 1 + needed / 20;
            }
            text += &format!("  {name:19} per peer: {average:9.1}/s average, {peak:9} peak second, needs {needed:9}");
            if limit > 0.0 {
                text += &format!(", limit {limit} refuses {dropped} of {total}");
            }
            text += "\n";
        }
        print!("{text}");
    });
}

/// Sends as much of one kind of packet as the network lets through.
async fn flood(
    context: tokio::Context,
    (mut sender, mut receiver): (
        simulated::Sender<Name, tokio::Context>,
        simulated::Receiver<Name>,
    ),
    kind: String,
    received: Arc<AtomicU64>,
) {
    let largest: Arc<Mutex<Option<Signed>>> = Arc::default();
    let newest = largest.clone();
    context.child("listen").spawn(|_| async move {
        while let Ok((_, bytes)) = receiver.recv().await {
            received.fetch_add(bytes.len() as u64, Ordering::Relaxed);
            if let Ok(Packet::Message(signed)) = Packet::decode_cfg(bytes, &MAX_PAYLOAD)
                && let Content::Proposal { .. } = signed.content
            {
                *newest.lock().unwrap() = Some(signed);
            }
        }
    });
    let forged = Packet::Submit(claim(b"x", 1, &[swap(0, 32, 0)], 32).encode()).encode();
    let tips: Vec<Digest> = (0..4096u32).map(|i| Sha256::hash(&[&i.to_be_bytes()])).collect();
    loop {
        context.sleep(Duration::from_millis(5)).await;
        let known = largest.lock().unwrap().clone();
        let packet = match (kind.as_str(), known) {
            ("submissions", _) => forged.clone(),
            ("noise", _) => Bytes::from(vec![255; forged.len()]),
            ("once", _) => {
                sender.send(Recipients::All, forged.clone(), false);
                context.sleep(Duration::from_secs(1000)).await;
                continue;
            }
            ("resubmissions", Some(m)) => {
                let Content::Proposal { payload, .. } = m.content else { continue };
                let Ok(Merge::Execute { a, .. }) = Merge::decode(payload) else { continue };
                Packet::Submit(a.encode()).encode()
            }
            ("summaries", Some(m)) => Packet::Have(Have {
                key: m.key,
                round: 0,
                tips: tips.clone(),
                heights: [0; 2],
                reply: false,
            })
            .encode(),
            ("requests", Some(m)) => Packet::Request(m.key, vec![m.id(); 4096]).encode(),
            _ => continue,
        };
        for _ in 0..50 {
            sender.send(Recipients::All, packet.clone(), false);
        }
    }
}
