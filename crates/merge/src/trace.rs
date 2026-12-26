//! Records random blocks and merges, including invalid ones. `proofs/check.sh` replays the record
//! through the Lean model, so that the model and this crate cannot drift apart.
use crate::{
    market::Slot,
    merger::{
        Host, Merger,
        tests::{certify, schemes},
        verify_join, verify_merge_with,
    },
    state::State,
    tx::{Asset, Block, Claim, Join, Merge, Op, Request, Scheme, Transfer},
};
use chimera_lane::{Application as _, Chain, Decided, Key, block_digest};
use commonware_codec::Encode as _;
use commonware_consensus::simplex::types::Finalization;
use commonware_cryptography::{
    Hasher as _, Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
    sha256::Digest,
};
use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    time::{Duration, SystemTime},
};

const ASSETS: [Asset; 2] = [Asset::A, Asset::B];

/// Certificates are not part of the model, so every claim carries the same one.
struct Certificate {
    verifiers: [Scheme; 2],
    finalization: Finalization<Scheme, Digest>,
}

impl Certificate {
    fn new() -> Self {
        let block = Block {
            chain: Asset::A,
            parent: Sha256::hash(&[b"any"]),
            height: 1,
            lane_height: 0,
            transfers: vec![],
            calls: vec![],
            joins: vec![],
            state: None,
        };
        let finalization = certify(&block, &schemes(Asset::A)[..3]);
        Self { verifiers: ASSETS.map(|c| schemes(c).swap_remove(0)), finalization }
    }

    fn claim(&self, chain: Asset, join: &Join) -> Claim {
        let (parent, finalization) = (Sha256::hash(&[b"any"]), self.finalization.clone());
        let joins = vec![join.clone()];
        let block = Block {
            chain,
            parent,
            height: 1,
            lane_height: 0,
            transfers: vec![],
            calls: vec![],
            joins,
            state: None,
        };
        Claim { request: join.request.id(), block, headers: vec![], finalization }
    }
}

struct World<'a> {
    r: StdRng,
    certificate: &'a Certificate,
    keys: Vec<PrivateKey>,
    requests: Vec<Request>,
    lane: Vec<Merge>,
    merger: Merger,
    states: [State; 2],
    /// Joins in finalized blocks.
    joined: [Vec<Join>; 2],
    text: String,
    coverage: BTreeMap<&'static str, usize>,
}

impl<'a> World<'a> {
    fn new(seed: u64, certificate: &'a Certificate) -> Self {
        let mut r = StdRng::seed_from_u64(seed);
        let n = r.random_range(2..=4);
        let mut keys: Vec<_> = (0..n).map(|_| PrivateKey::from_seed(r.random())).collect();
        keys.sort_by_key(|k| k.public_key()); // So that the numbers are in the same order.
        let host = Host {
            now: Box::new(|| SystemTime::UNIX_EPOCH),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let merger = Merger::new(host, certificate.verifiers.clone(), Sha256::hash(&[b"start"]));
        let mut text = format!("S {n}");
        let states = ASSETS.map(|_| {
            let mut balances = BTreeMap::new();
            for key in &keys {
                // Some accounts are nearly full, so that payments to them overflow.
                let large = r.random_ratio(1, 8);
                let amount = r.random_range(0..20) + if large { u64::MAX - 19 } else { 0 };
                write!(text, " {amount}").unwrap();
                balances.insert(key.public_key(), amount);
            }
            State::new(balances)
        });
        text.push_str(" =\n");
        let mut world = Self {
            r,
            certificate,
            keys,
            requests: vec![],
            lane: vec![],
            merger,
            states,
            joined: [vec![], vec![]],
            text,
            coverage: BTreeMap::new(),
        };
        world.requests = (0..6).map(|nonce| world.random_request(nonce)).collect();
        world
    }

    fn saw(&mut self, what: &'static str) {
        *self.coverage.entry(what).or_default() += 1;
    }

    fn index(&self, account: &PublicKey) -> u64 {
        self.keys.iter().position(|k| k.public_key() == *account).unwrap() as u64
    }

    fn slot(&self, slot: &Slot) -> u64 {
        self.index(slot.owner().expect("the model has no contracts"))
    }

    fn pick(&mut self) -> usize {
        self.r.random_range(0..self.keys.len())
    }

    fn random_request(&mut self, nonce: u64) -> Request {
        let mut ops = Vec::new();
        for i in 0..self.r.random_range(1..=4_usize) {
            // Usually both chains, because other requests are invalid.
            let swap = self.r.random_ratio(1, 10);
            let asset = ASSETS[(i + usize::from(swap)) % 2];
            let (x, y) = (self.pick(), self.pick());
            let (from, to) = (self.keys[x].public_key(), self.keys[y].public_key());
            ops.push(if self.r.random_ratio(3, 4) {
                Op::Move { chain: asset, asset, from, to, amount: self.r.random_range(0..9) }
            } else {
                Op::Require {
                    chain: asset,
                    asset,
                    account: from,
                    at_least: self.r.random_range(0..9),
                }
            });
        }
        let mut request = Request::sign(ops, nonce, &self.keys.iter().collect::<Vec<_>>());
        if self.r.random_ratio(1, 10) {
            let at = self.r.random_range(0..request.signatures.len());
            request.signatures[at] = self.keys[0].sign(b"other", b"message");
        }
        request
    }

    fn random_transfer(&mut self, chain: Asset, state: &State) -> Transfer {
        let (x, y) = (self.pick(), self.pick());
        let from = self.keys[x].public_key();
        let mut rare = || self.r.random_ratio(1, 25);
        let asset = if rare() { ASSETS[1 - chain as usize] } else { chain };
        let nonce = state.nonce(&from) + u64::from(rare());
        let forged = rare();
        let amount = self.r.random_range(0..8);
        let to = self.keys[y].public_key();
        let mut transfer = Transfer::sign(&self.keys[x], asset, &to, amount, nonce);
        if forged {
            transfer.signature = self.keys[x].sign(b"other", b"message");
        }
        transfer
    }

    // Encoding for the replay. See `proofs/Conform.lean`.

    fn show_request(&self, request: &Request) -> Vec<u64> {
        let mut out = vec![request.ops.len() as u64];
        for op in &request.ops {
            match op {
                Op::Move { asset, from, to, amount, .. } => {
                    out.extend([0, *asset as u64, self.index(from), self.index(to), *amount]);
                }
                Op::Require { asset, account, at_least, .. } => {
                    out.extend([1, *asset as u64, self.index(account), *at_least]);
                }
                _ => unreachable!("the model has no contracts"),
            }
        }
        out.push(request.nonce);
        // Whose signatures are valid. Signing again gives the same signature.
        let all: Vec<_> = self.keys.iter().collect();
        let honest = Request::sign(request.ops.clone(), request.nonce, &all);
        let owners = request.owners();
        assert_eq!(owners.len(), request.signatures.len());
        let signatures = honest.signatures.iter().zip(&request.signatures);
        let valid = owners.iter().zip(signatures).filter(|(_, (a, b))| a == b);
        let signers: Vec<u64> = valid.map(|(owner, _)| self.index(owner)).collect();
        out.push(signers.len() as u64);
        out.extend(signers);
        out
    }

    fn show_join(&self, join: &Join) -> Vec<u64> {
        let mut out = self.show_request(&join.request);
        out.push(join.locked.len() as u64);
        out.extend(join.locked.iter().flat_map(|(a, v)| [self.slot(a), *v]));
        out
    }

    fn show_merge(&self, merge: &Merge) -> Vec<u64> {
        match merge {
            Merge::Execute { a, b } => {
                let [a, b] = [a, b].map(|claim| self.show_join(claim.join().unwrap()));
                [vec![0], a, b].concat()
            }
            Merge::Abort(claim) => {
                [vec![1, claim.chain() as u64], self.show_join(claim.join().unwrap())].concat()
            }
        }
    }

    fn show_block(&self, block: &Block) -> Vec<u64> {
        let mut out = vec![block.chain as u64, block.lane_height, block.transfers.len() as u64];
        for t in &block.transfers {
            let (from, to) = (self.index(&t.from), self.index(&t.to));
            out.extend([t.asset as u64, from, to, t.amount, t.nonce, u64::from(t.verify())]);
        }
        out.push(block.joins.len() as u64);
        out.extend(block.joins.iter().flat_map(|j| self.show_join(j)));
        out
    }

    fn show_state(&self, state: &State) -> Vec<u64> {
        let accounts: Vec<_> = self.keys.iter().map(|k| k.public_key()).collect();
        let nonce = |id| self.requests.iter().find(|r| r.id() == id).unwrap().nonce;
        let mut out: Vec<u64> = accounts.iter().map(|a| state.balance(a)).collect();
        out.extend(
            accounts
                .iter()
                .map(|a| state.locks.get(&Slot::Native(a.clone())).map_or(0, |id| nonce(*id) + 1)),
        );
        out.extend([state.lane_height, state.height]);
        out.extend(accounts.iter().map(|a| state.nonce(a)));
        out
    }

    fn record(&mut self, tag: &str, input: &[Vec<u64>], output: &[u64]) {
        let text = |l: &[u64]| l.iter().map(|x| format!(" {x}")).collect::<String>();
        writeln!(self.text, "{tag}{} ={}", text(&input.concat()), text(output)).unwrap();
    }

    // Steps.

    fn try_join(&mut self, chain: Chain) {
        let at = self.r.random_range(0..self.requests.len());
        let request = self.requests[at].clone();
        let join = self.states[chain.index()].clone().join(chain.into(), &request);
        let output = join.map_or(vec![0], |join| {
            let locked = join.locked.iter().flat_map(|(a, v)| [self.slot(a), *v]);
            [vec![1, 2 * join.locked.len() as u64], locked.collect()].concat()
        });
        self.record("J", &[vec![chain.index() as u64], self.show_request(&request)], &output);
    }

    /// Offers a chain a block that is usually valid.
    fn offer_block(&mut self, chain: Chain) {
        let asset = Asset::from(chain);
        let history = self.merger.history(chain);
        let state = self.states[chain.index()].clone();
        let mut lane_height = history.height;
        if self.r.random_ratio(1, 5) {
            lane_height = (lane_height + 1).saturating_sub(self.r.random_range(0..4));
        }
        let mut next = state.clone();
        next.settle(asset, &history, lane_height);
        let mut transfers = Vec::new();
        for _ in 0..self.r.random_range(0..3) {
            let transfer = self.random_transfer(asset, &next);
            if next.transfer(asset, &transfer) || self.r.random_ratio(1, 10) {
                transfers.push(transfer);
            }
        }
        let mut joins = Vec::new();
        for _ in 0..self.r.random_range(0..3) {
            let at = self.r.random_range(0..self.requests.len());
            let request = &self.requests[at];
            let late = history.settled(&request.id(), lane_height);
            if let Some(mut join) = next.join(asset, request)
                && (!late || self.r.random_ratio(1, 4))
            {
                if self.r.random_ratio(1, 20) {
                    join.locked[0].1 ^= 1;
                }
                joins.push(join);
            }
        }
        let wrong = self.r.random_ratio(1, 40);
        let block = Block {
            chain: if wrong { ASSETS[1 - chain.index()] } else { asset },
            parent: Sha256::hash(&[b"any"]),
            height: state.height + 1,
            lane_height,
            transfers,
            calls: vec![],
            joins,
            state: None,
        };
        let result = state.execute(asset, &history, &block);
        let output = match &result {
            Some(state) => [vec![1], self.show_state(state)].concat(),
            None => vec![0],
        };
        self.record("B", &[vec![chain.index() as u64], self.show_block(&block)], &output);
        if let Some(state) = result {
            self.saw("block accepted");
            self.states[chain.index()] = state;
            self.joined[chain.index()].extend(block.joins);
        } else {
            self.saw("block rejected");
        }
    }

    /// Adds a merged block to the lane if it is well-formed. The partner's claim may be a lie.
    fn extend_lane(&mut self) {
        let from = self.r.random_range(0..2);
        let Some(at) = self.joined[from].len().checked_sub(1) else { return };
        let at = at - self.r.random_range(0..=at.min(2));
        let join = self.joined[from][at].clone();
        let claim = self.certificate.claim(ASSETS[from], &join);
        let mut other = self.joined[1 - from].iter().find(|j| j.request == join.request).cloned();
        if self.r.random_ratio(1, 8) {
            other = State::default().join(ASSETS[1 - from], &join.request);
        }
        if self.r.random_ratio(1, 12) {
            // Another request, or accounts missing.
            other = self.joined[1 - from].first().cloned().map(|mut j| {
                if self.r.random() {
                    j.locked.pop();
                }
                j
            });
        }
        let merge = match other {
            Some(other) if self.r.random_ratio(7, 8) => {
                let other = self.certificate.claim(ASSETS[1 - from], &other);
                let (a, b) = if from == 0 { (claim, other) } else { (other, claim) };
                Merge::Execute { a, b }
            }
            _ if self.r.random_ratio(1, 3) => Merge::Abort(claim),
            _ => return,
        };
        let valid = verify_merge_with(&merge, verify_join);
        self.record("V", &[self.show_merge(&merge)], &[u64::from(valid)]);
        if valid {
            self.lane.push(merge);
        } else {
            self.saw("merge refused");
        }
    }

    /// One chain learns the next merged block.
    fn decide(&mut self, chain: Chain) {
        let before = self.merger.history(chain);
        let height = before.height + 1;
        let Some(merge) = self.lane.get(before.height as usize).cloned() else { return };
        let (payload, parent) = (merge.encode(), Sha256::hash(&[b"any"]));
        let key = Key { height, parent };
        let digest = block_digest(&key, &payload);
        self.merger.decided(Decided { chain, key, digest, payload, partner_bound: true });
        let after = self.merger.history(chain);
        let id = match &merge {
            Merge::Execute { a, .. } => a.request,
            Merge::Abort(claim) => claim.request,
        };
        let settled = [height, height - 1].map(|h| u64::from(after.settled(&id, h)));
        let mut output = vec![after.height, settled[0], settled[1]];
        match after.resolutions.get(&height).map(|r| &r.writes) {
            None => {
                self.saw("merge repeated");
                output.push(0);
            }
            Some(None) => {
                let aborted = matches!(merge, Merge::Abort(_));
                self.saw(if aborted { "merge aborted" } else { "merge failed" });
                output.push(1);
            }
            Some(Some(view)) => {
                self.saw("merge executed");
                output.push(2);
                for asset in ASSETS {
                    for key in &self.keys {
                        match view.get(&(asset, Slot::Native(key.public_key()))) {
                            Some(balance) => output.extend([1, *balance]),
                            None => output.push(0),
                        }
                    }
                }
            }
        }
        self.record("D", &[vec![chain.index() as u64], self.show_merge(&merge)], &output);
    }

    fn step(&mut self) {
        let chain = Chain::ALL[self.r.random_range(0..2)];
        match self.r.random_range(0..10) {
            0 => self.try_join(chain),
            1..=4 => self.offer_block(chain),
            5..=6 => self.extend_lane(),
            _ => self.decide(chain),
        }
    }
}

#[test]
fn trace() {
    let certificate = Certificate::new();
    let (mut text, mut coverage) = (String::new(), BTreeMap::<_, usize>::new());
    for seed in 0..400 {
        let mut world = World::new(seed, &certificate);
        for _ in 0..50 {
            world.step();
        }
        text.push_str(&world.text);
        for (what, count) in world.coverage {
            *coverage.entry(what).or_default() += count;
        }
    }
    let cases = coverage.len() == 7 && coverage.values().all(|n| *n >= 50);
    assert!(cases, "the traces miss cases: {coverage:?}");
    if let Some(dir) = std::env::var_os("CHIMERA_TRACE_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("merges"), text).unwrap();
    }
}
