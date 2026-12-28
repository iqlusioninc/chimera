//! Records random blocks and merges, including invalid ones. `proofs/check.sh` replays the record
//! through the Lean model, so that the model and this crate cannot drift apart.
use crate::{
    demand::{BUSY, Demand, PERIOD},
    market::Slot,
    merger::{
        Host, Merger,
        tests::{certify, claim, request, schemes},
        verify_join, verify_merge_with,
    },
    state::State,
    tx::{
        Asset, Block, Claim, Exit, Fee, Join, MAX_EXPIRY, MAX_TRIES, Mark, Merge, Op, Request,
        Scheme, Transfer, User as _, UserId, lane_tip,
    },
};
use chimera_lane::keys::PrivateKey;
use chimera_lane::{Application as _, Chain, Decided, Key, block_digest};
use commonware_codec::Encode as _;
use commonware_consensus::simplex::types::Finalization;
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, sha256::Digest};
use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    time::{Duration, SystemTime},
};

const ASSETS: [Asset; 2] = [Asset::A, Asset::B];

/// Requests per world. `proofs/Conform.lean` has the same number.
const REQUESTS: u64 = 24;

/// Unit of times in milliseconds, so that worlds live long enough for bids to change and to forget
/// finished programs.
const TICK: u64 = PERIOD;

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
            state: None,
        };
        let finalization = certify(&block, &schemes(Asset::A)[..3]);
        Self { verifiers: ASSETS.map(|c| schemes(c).swap_remove(0)), finalization }
    }

    fn claim(&self, chain: Asset, join: &Join) -> Claim {
        let (parent, finalization) = (Sha256::hash(&[b"any"]), self.finalization.clone());
        let block = Block {
            chain,
            parent,
            height: 1,
            time: 0,
            lane_height: 0,
            lane_tip: Digest::from([0; 32]),
            yielded: false,
            from_l1: false,
            transfers: vec![],
            calls: vec![],
            ethereum: vec![],
            join: Some(join.clone()),
            exit: None,
            state: None,
        };
        Claim { seq: join.seq, block, headers: vec![], finalization }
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
        keys.sort_by_key(|k| k.id()); // So that the numbers are in the same order.
        let host = Host {
            skips: false,
            l1: None,
            now: Box::new(|| SystemTime::UNIX_EPOCH),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let merger = Merger::new(host, certificate.verifiers.clone(), Sha256::hash(&[b"start"]));
        let mut text = format!("S {n}");
        let states = ASSETS.map(|_| {
            let min_bid = r.random_range(0..=1);
            let min_fee = r.random_range(0..=1);
            let key_fee = r.random_range(0..=2);
            // Few programs fill no block, so the first period has had a join of any size.
            let demand = Demand {
                bid: r.random_range(0..=4),
                before: r.random_range(0..=4),
                joins: 1,
                bytes: r.random_range(0..=2 * BUSY),
                ..Demand::NONE
            };
            let Demand { bid, before, joins, bytes, .. } = demand;
            write!(text, " {min_bid} {min_fee} {key_fee} {bid} {before} {joins} {bytes}").unwrap();
            let mut balances = BTreeMap::new();
            for key in &keys {
                // Some accounts are nearly full, so that payments to them overflow.
                let large = r.random_ratio(1, 8);
                let amount = r.random_range(0..80) + if large { u64::MAX - 79 } else { 0 };
                write!(text, " {amount}").unwrap();
                balances.insert(key.id(), amount);
            }
            let mut state = State::new(balances);
            state.min_bid = min_bid;
            state.demand = demand;
            state.min_fee = min_fee;
            state.key_fee = key_fee;
            state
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
        world.requests = (0..REQUESTS).map(|nonce| world.random_request(nonce)).collect();
        world
    }

    fn saw(&mut self, what: &'static str) {
        *self.coverage.entry(what).or_default() += 1;
    }

    fn index(&self, account: &UserId) -> u64 {
        self.keys.iter().position(|k| k.id() == *account).unwrap() as u64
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
            let (from, to) = (self.keys[x].id(), self.keys[y].id());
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
        let payer = self.pick();
        let fee = self.r.random_ratio(7, 8).then(|| Fee {
            payer: self.keys[payer].id(),
            bid_a: self.r.random_range(0..=3),
            bid_b: self.r.random_range(0..=3),
        });
        let keys: Vec<_> = self.keys.iter().collect();
        let expires = match self.r.random_range(0..6) {
            0..=1 => TICK * self.r.random_range(0..40),
            2 => MAX_EXPIRY + TICK * self.r.random_range(0..40),
            _ => MAX_EXPIRY,
        };
        let mut request = Request::sign_known(ops, nonce, fee, expires, &keys, |_| false);
        if self.r.random_ratio(1, 10) {
            let at = self.r.random_range(0..request.signatures.len());
            request.signatures[at].signature = self.keys[0].sign(b"other", b"message");
        }
        request
    }

    fn random_transfer(&mut self, chain: Asset, state: &State) -> Transfer {
        let (x, y) = (self.pick(), self.pick());
        let from = self.keys[x].id();
        let mut rare = || self.r.random_ratio(1, 25);
        let asset = if rare() { ASSETS[1 - chain as usize] } else { chain };
        let nonce = state.nonce(&from) + u64::from(rare());
        let forged = rare();
        let amount = self.r.random_range(0..8);
        let fee = self.r.random_range(0..3);
        let to = self.keys[y].id();
        let mut transfer =
            Transfer::sign_known(&self.keys[x], asset, &to, amount, fee, nonce, false);
        if forged {
            transfer.witness.signature = self.keys[x].sign(b"other", b"message");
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
        match &request.fee {
            Some(fee) => out.extend([1, self.index(&fee.payer), fee.bid_a, fee.bid_b]),
            None => out.push(0),
        }
        out.extend([request.expires, request.room() as u64]);
        // Whose signatures are valid. Signing again gives the same signature.
        let all: Vec<_> = self.keys.iter().collect();
        let Request { ops, nonce, fee, expires, .. } = request.clone();
        let honest = Request::sign_known(ops, nonce, fee, expires, &all, |_| false);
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
        let mut out = vec![join.seq, join.programs.len() as u64];
        for program in &join.programs {
            out.extend(self.show_request(&program.request));
            out.push(u64::from(program.last));
        }
        out.push(join.locked.len() as u64);
        out.extend(join.locked.iter().flat_map(|(a, v)| [self.slot(a), *v]));
        out.extend([join.asks, join.period]);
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
            Merge::Skip => vec![2],
        }
    }

    fn show_block(&self, block: &Block) -> Vec<u64> {
        let mut out =
            vec![block.chain as u64, block.time, block.lane_height, block.transfers.len() as u64];
        for t in &block.transfers {
            let (from, to) = (self.index(&t.from), self.index(&t.to));
            let signed = u64::from(t.verify());
            out.extend([t.asset as u64, from, to, t.amount, t.fee, t.nonce, signed]);
        }
        out.push(u64::from(block.join.is_some()));
        out.extend(block.join.iter().flat_map(|j| self.show_join(j)));
        out
    }

    fn show_state(&self, state: &State) -> Vec<u64> {
        let accounts: Vec<_> = self.keys.iter().map(|k| k.id()).collect();
        let locked = |a: &UserId| state.locks.contains(&Slot::Native(*a));
        let mut out: Vec<u64> = accounts.iter().map(|a| state.balance(a)).collect();
        out.extend(accounts.iter().map(|a| u64::from(locked(a))));
        out.extend([state.lane_height, state.height, state.time]);
        out.extend(accounts.iter().map(|a| state.nonce(a)));
        out.extend(accounts.iter().map(|a| u64::from(state.keys().contains(a))));
        out.extend([state.joined, state.closed[0], state.closed[1], state.get(&Slot::Fees)]);
        let Demand { bid, before, period, joins, bytes } = state.demand;
        out.extend([bid, before, period, joins, bytes]);
        for id in self.requests.iter().map(Request::id) {
            let tries = state.tries.get(&id).map_or(0, |(tries, _)| *tries);
            out.extend([u64::from(tries), u64::from(state.done(&id))]);
        }
        out
    }

    fn record(&mut self, tag: &str, input: &[Vec<u64>], output: &[u64]) {
        let text = |l: &[u64]| l.iter().map(|x| format!(" {x}")).collect::<String>();
        writeln!(self.text, "{tag}{} ={}", text(&input.concat()), text(output)).unwrap();
    }

    // Steps.

    /// Programs that a chain might join, best bid first. Often those of the partner's last join.
    fn random_batch(&mut self, chain: Chain, time: u64) -> Vec<Request> {
        let partner = self.joined[1 - chain.index()].last().cloned();
        let mut batch: Vec<_> = match partner {
            Some(join) if self.r.random_ratio(2, 3) => {
                join.programs.into_iter().map(|p| p.request).collect()
            }
            _ => vec![],
        };
        for _ in 0..self.r.random_range(0..=2) {
            batch.push(self.requests[self.r.random_range(0..self.requests.len())].clone());
        }
        let state = self.states[chain.index()].clone();
        if self.r.random_ratio(9, 10) {
            let waiting = self.requests.iter().filter(|r| state.tries.contains_key(&r.id()));
            batch.extend(waiting.cloned());
        }
        // Chain A never learns of some requests, so that chain B gives up on them.
        batch.retain(|request| {
            let usable = !state.done(&request.id())
                && !request.expired(time)
                && !request.early(time)
                && request.verify();
            (chain == Chain::B || request.nonce % 3 != 0) && (usable || self.r.random_ratio(1, 10))
        });
        batch.sort_by_key(Request::rank);
        if self.r.random_ratio(9, 10) {
            batch.dedup();
        }
        batch
    }

    fn try_join(&mut self, chain: Chain) {
        let batch = self.random_batch(chain, self.states[chain.index()].time);
        let requests = batch.iter().flat_map(|r| self.show_request(r)).collect();
        let join = self.states[chain.index()].clone().join(chain.into(), batch.clone());
        let output = join.map_or(vec![0], |join| [vec![1], self.show_join(&join)].concat());
        let input = [vec![chain.index() as u64, batch.len() as u64], requests];
        self.record("J", &input, &output);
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
        let past = self.r.random_ratio(1, 30);
        let time = if past {
            state.time.saturating_sub(1)
        } else {
            state.time + TICK * self.r.random_range(0..=3)
        };
        next.begin(asset, time);
        let mut transfers = Vec::new();
        for _ in 0..self.r.random_range(0..3) {
            let transfer = self.random_transfer(asset, &next);
            let cheap = transfer.fee < next.min_fee;
            let made = next.transfer(asset, &transfer);
            if made || self.r.random_ratio(1, 10) {
                match (made, cheap) {
                    (true, _) if transfer.fee > 0 => self.saw("payment with a fee"),
                    (false, true) => self.saw("payment below the minimum"),
                    _ => {}
                }
                transfers.push(transfer);
            }
        }
        let batch = self.random_batch(chain, time);
        if batch.iter().any(|request| request.expired(time)) {
            self.saw("expired program offered");
        }
        if batch.iter().any(|request| request.early(time)) {
            self.saw("program offered too early");
        }
        let mut join = next.join(asset, batch);
        if let Some(join) = join.as_mut().filter(|_| self.r.random_ratio(1, 15)) {
            match self.r.random_range(0..3) {
                0 => join.locked[0].1 ^= 1,
                1 => join.programs[0].last ^= true,
                _ => join.seq += 1,
            }
        }
        let wrong = self.r.random_ratio(1, 40);
        let block = Block {
            chain: if wrong { ASSETS[1 - chain.index()] } else { asset },
            parent: Sha256::hash(&[b"any"]),
            height: state.height + 1,
            time,
            lane_height,
            lane_tip: history.tip(lane_height).unwrap_or(state.lane_tip),
            yielded: false,
            from_l1: false,
            transfers,
            calls: vec![],
            ethereum: vec![],
            join,
            exit: None,
            state: None,
        };
        let result = state.clone().execute(asset, &history, &block);
        let output = match &result {
            Some(state) => [vec![1], self.show_state(state)].concat(),
            None => vec![0],
        };
        self.record("B", &[vec![chain.index() as u64], self.show_block(&block)], &output);
        if time < state.time {
            self.saw("time went backwards");
        }
        if let Some(state) = result {
            self.saw("block accepted");
            let applied = self.states[chain.index()].lane_height + 1..state.lane_height + 1;
            for (_, resolution) in history.resolutions.range(applied) {
                if resolution.skips {
                    let tries = &self.states[chain.index()].tries;
                    let last = tries.iter().any(|(id, (tries, _))| {
                        *tries >= MAX_TRIES && !resolution.outcomes.contains_key(id)
                    });
                    let idle = self.states[chain.index()].idle(asset);
                    self.saw(match (idle, last) {
                        (true, _) => "skipped without a join",
                        (_, true) => "skip gave up programs",
                        _ => "skip left all in line",
                    });
                }
            }
            match state.demand.bid.cmp(&state.demand.before) {
                Ordering::Greater => self.saw("bid rose"),
                Ordering::Less => self.saw("bid fell"),
                Ordering::Equal => {}
            }
            let before = &self.states[chain.index()].tries;
            let gone = before.iter().filter(|(id, _)| !state.tries.contains_key(id));
            if gone.filter(|(id, _)| !state.done(id)).count() > 0 {
                self.saw("tries forgotten");
            }
            for (id, expires) in &self.states[chain.index()].spent.clone() {
                if *expires < time {
                    let kept = state.done(id);
                    self.saw(if kept { "expired id kept" } else { "expired id forgotten" });
                }
            }
            for program in block.join.iter().flat_map(|join| &join.programs) {
                let again = state.tries[&program.request.id()].0 > 1;
                self.saw(if again { "program joined again" } else { "program paid" });
            }
            self.states[chain.index()] = state;
            self.joined[chain.index()].extend(block.join);
        } else {
            self.saw("block rejected");
        }
    }

    /// Adds a merged block to the lane if it is well-formed. The partner's claim may be a lie.
    fn extend_lane(&mut self) {
        if self.r.random_ratio(1, 12) {
            self.record("V", &[self.show_merge(&Merge::Skip)], &[1]);
            self.lane.push(Merge::Skip);
            return;
        }
        let from = self.r.random_range(0..2);
        let pick = |r: &mut StdRng, joins: &[Join]| {
            let last = joins.len().checked_sub(1)?;
            let back = if r.random_ratio(1, 5) { r.random_range(0..=last.min(2)) } else { 0 };
            Some(joins[last - back].clone())
        };
        let Some(join) = pick(&mut self.r, &self.joined[from]) else { return };
        let closes = |merge: &Merge| match merge {
            Merge::Execute { a, b } => [a, b][from].join() == Some(&join),
            Merge::Abort(claim) => claim.chain() == ASSETS[from] && claim.join() == Some(&join),
            Merge::Skip => false,
        };
        if self.lane.iter().any(closes) && self.r.random_ratio(3, 4) {
            return; // Repeated merges have no effect.
        }
        let claim = self.certificate.claim(ASSETS[from], &join);
        let mut other = pick(&mut self.r, &self.joined[1 - from]);
        if self.r.random_ratio(1, 8) {
            // The partner made up its balances.
            let rich = self.keys.iter().map(|k| (k.id(), 1000)).collect();
            let batch = join.programs.iter().map(|p| p.request.clone()).collect();
            let seq = other.map_or(1, |j| j.seq);
            other = State::new(rich).join(ASSETS[1 - from], batch).map(|j| Join { seq, ..j });
        }
        if let Some(join) = other.as_mut().filter(|_| self.r.random_ratio(1, 12)) {
            match self.r.random_range(0..3) {
                0 => drop(join.locked.pop()),
                1 => join.programs.push(join.programs[0].clone()),
                _ => drop(join.programs.pop()),
            }
        }
        // Few programs get to their last try, so abort more of those.
        let last = join.programs.iter().any(|p| p.last) && self.r.random_ratio(1, 3);
        let merge = match other {
            _ if last => Merge::Abort(claim),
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
        let mut output = vec![after.height, after.closed[0], after.closed[1]];
        if let Some(resolution) = after.resolutions.get(&height) {
            output.extend([1, u64::from(resolution.closes[0]), u64::from(resolution.closes[1])]);
            let settled = self.requests.iter().filter_map(|request| {
                let ran = resolution.outcomes.get(&request.id())?.ran;
                Some(2 * request.nonce + u64::from(ran))
            });
            let settled: Vec<_> = settled.collect();
            assert_eq!(settled.len(), resolution.outcomes.len());
            output.push(settled.len() as u64);
            output.extend(settled);
            for (asset, key) in ASSETS.iter().flat_map(|a| self.keys.iter().map(move |k| (a, k))) {
                match resolution.writes.get(&(*asset, Slot::Native(key.id()))) {
                    Some(balance) => output.extend([1, *balance]),
                    None => output.push(0),
                }
            }
            if let Merge::Execute { a, b } = &merge {
                self.saw("merge executed");
                let ids = |claim: &Claim| -> BTreeSet<Digest> {
                    claim.join().unwrap().programs.iter().map(|p| p.request.id()).collect()
                };
                let (a, b) = (ids(a), ids(b));
                for id in a.union(&b) {
                    let both = a.contains(id) && b.contains(id);
                    self.saw(match resolution.outcomes.get(id).map(|o| o.ran) {
                        Some(true) => "program ran",
                        Some(false) if both => "program failed",
                        Some(false) => "program given up",
                        None => "program left over",
                    });
                }
            } else if resolution.skips {
                self.saw("merge skipped");
            } else {
                self.saw("merge aborted");
                self.saw(match resolution.outcomes.is_empty() {
                    true => "abort left all in line",
                    false => "abort gave up programs",
                });
            }
        } else {
            self.saw("merge without effect");
            output.push(0);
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
    for seed in 0..150 {
        let mut world = World::new(seed, &certificate);
        for _ in 0..200 {
            world.step();
        }
        text.push_str(&world.text);
        for (what, count) in world.coverage {
            *coverage.entry(what).or_default() += count;
        }
    }
    let cases = coverage.len() == 28 && coverage.values().all(|n| *n >= 50);
    assert!(cases, "the traces miss cases: {coverage:?}");
    if let Some(dir) = std::env::var_os("CHIMERA_TRACE_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("merges"), text).unwrap();
    }
}

/// Offers chains random exits, and other blocks that say what the chain has applied. Merged blocks are
/// numbers in the record, newest first.
#[test]
fn trace_exits() {
    let mut r = StdRng::seed_from_u64(0);
    let certificate = Certificate::new();
    // None of the others closes a join, which would change nothing here.
    let useless = |i| {
        let mut claim = Claim { seq: 100, ..claim(Asset::A, &request(i)) };
        claim.block.join.as_mut().unwrap().seq = 100;
        Merge::Abort(claim)
    };
    let merges: Vec<Merge> = std::iter::once(Merge::Skip).chain((1..4).map(useless)).collect();
    let origin = Sha256::hash(&[b"start"]);
    let pick = |list: &[usize]| list.iter().map(|i| merges[*i].clone()).collect::<Vec<_>>();
    let tip = |list: &[usize]| lane_tip(list.len() as u64, origin, &pick(list)).unwrap();
    let random = |r: &mut StdRng, most: usize| -> Vec<usize> {
        (0..r.random_range(0..=most)).map(|_| r.random_range(0..merges.len())).collect()
    };
    // Usually goes on where the other list ends.
    let extend = |r: &mut StdRng, list: &[usize], most: usize| {
        let mut list = list.to_vec();
        if r.random_ratio(1, 6) {
            list.pop();
        }
        list.extend(random(r, most));
        list
    };
    let show = |list: &[usize]| -> Vec<u64> {
        [list.len()].into_iter().chain(list.iter().rev().copied()).map(|x| x as u64).collect()
    };
    let (mut text, mut coverage) = (String::new(), BTreeMap::<_, usize>::new());
    for _ in 0..8000 {
        let asset = ASSETS[r.random_range(0..2)];
        let give_up = r.random_range(0..4_u64);
        let opened = r.random_ratio(3, 4).then(|| r.random_range(0..4_u64));
        let time = r.random_range(0..8);
        let own = random(&mut r, 3);
        let yielded = r.random_ratio(1, 3);
        let block = Block {
            chain: asset,
            time,
            lane_height: own.len() as u64,
            lane_tip: tip(&own),
            yielded,
            join: None,
            ..claim(asset, &request(0)).block
        };

        // What the lane told this validator.
        let host = Host {
            skips: true,
            l1: None,
            now: Box::new(|| SystemTime::UNIX_EPOCH),
            connect: Box::new(|_| {}),
            patience: Duration::ZERO,
        };
        let mut merger = Merger::new(host, certificate.verifiers.clone(), origin);
        let decided = extend(&mut r, &own, 2);
        let (chain, mut parent) = (Chain::ALL[asset as usize], origin);
        for (height, merge) in (1..).zip(pick(&decided)) {
            let (key, payload) = (Key { height, parent }, merge.encode());
            let digest = block_digest(&key, &payload);
            merger.decided(Decided { chain, key, digest, payload, partner_bound: true });
            parent = digest;
        }
        let history = merger.history(chain);
        assert_eq!(history.tip(history.height), Some(tip(&decided)));

        let theirs = extend(&mut r, &own, 2);
        let gave_up = r.random_ratio(2, 3);
        let mark = Mark {
            header: Block {
                lane_height: theirs.len() as u64,
                lane_tip: tip(&theirs),
                yielded: gave_up,
                ..block.clone()
            }
            .header(),
            finalization: certificate.finalization.clone(),
        };
        let shown = [show(&theirs), vec![u64::from(gave_up)]].concat();
        let (what, exit, input, mut claims) = match r.random_range(0..4) {
            0 => {
                let height = r.random_range(0..=decided.len());
                ("settled", None, vec![0], (decided[..height].to_vec(), yielded))
            }
            1 => ("yielded", Some(Exit::Yield), vec![1], (own.clone(), true)),
            2 => {
                let aborted = [&own[..], &[0]].concat();
                ("aborted", Some(Exit::Abort(mark)), [vec![2], shown].concat(), (aborted, false))
            }
            _ => {
                let mut more = theirs.get(own.len()..).unwrap_or_default().to_vec();
                if r.random_ratio(1, 6) {
                    more = random(&mut r, 2);
                }
                let input = [vec![3], shown, show(&more)].concat();
                let exit = Exit::Follow { mark, merges: pick(&more) };
                ("followed", Some(exit), input, (theirs, false))
            }
        };
        match r.random_range(0..30) {
            0 => claims.0.push(1),
            1 => claims.1 ^= true,
            _ => {}
        }

        let mut state = State::default();
        (state.lane_height, state.lane_tip) = (own.len() as u64, tip(&own));
        (state.yielded, state.give_up) = (yielded, give_up);
        if let Some(time) = opened {
            (state.joined, state.joined_at) = (1, time);
        }
        let block = Block {
            exit,
            lane_height: claims.0.len() as u64,
            lane_tip: tip(&claims.0),
            yielded: claims.1,
            from_l1: false,
            ..block
        };
        let output = match state.execute(asset, &history, &block) {
            Some(state) => {
                *coverage.entry(what).or_default() += 1;
                assert_eq!(state.lane_tip, tip(&claims.0));
                vec![1, state.lane_height, u64::from(state.yielded)]
            }
            None => {
                *coverage.entry("refused").or_default() += 1;
                vec![0]
            }
        };
        let input = [
            vec![give_up, asset as u64],
            opened.map_or(vec![0], |time| vec![1, time]),
            vec![time],
            show(&own),
            vec![u64::from(yielded)],
            show(&decided),
            input,
            show(&claims.0),
            vec![u64::from(claims.1)],
        ];
        let line = |l: &[u64]| l.iter().map(|x| format!(" {x}")).collect::<String>();
        writeln!(text, "E{} ={}", line(&input.concat()), line(&output)).unwrap();
    }
    let cases = coverage.len() == 5 && coverage.values().all(|n| *n >= 100);
    assert!(cases, "the traces miss cases: {coverage:?}");
    if let Some(dir) = std::env::var_os("CHIMERA_TRACE_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("exits"), text).unwrap();
    }
}
