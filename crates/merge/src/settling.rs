//! Random runs of two rollups and their [`Contract`], with real blocks and certificates. `proofs/compare.sh` replays
//! the record through the Lean model of the contract.
use crate::{
    merger::{
        History,
        tests::{certify_in, schemes},
    },
    rollup::{Certificate, Contract, Effect, Proof, Refusal},
    state::State,
    tx::{
        Asset, Block, Claim, Exit, Fee, Header, MAX_EXPIRY, Merge, Op, Request, Scheme, Transfer,
        User as _, WITHDRAWN,
    },
};
use chimera_lane::keys::PrivateKey;
use chimera_lane::{Chain, Key};
use commonware_codec::{DecodeExt as _, Encode as _};
use commonware_consensus::simplex::types::Finalization;
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, sha256::Digest};
use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};
use std::{collections::BTreeMap, fmt::Write as _, rc::Rc};

const ASSETS: [Asset; 2] = [Asset::A, Asset::B];
/// How long a rollup has to be silent until its users can leave.
const PATIENCE: u64 = 6;

/// A block of a rollup, or its start.
struct Local {
    digest: Digest,
    block: Option<(Block, Finalization<Scheme, Digest>)>,
    /// The merge that it has from the lane.
    lane: Option<Merge>,
    /// What it did with each asset, as numbers for the model.
    acts: [Vec<Vec<u64>>; 2],
    state: State,
}

/// What this test knows of the contract.
#[derive(Clone)]
struct Mirror {
    proven: [Rc<Local>; 2],
    posted: [Vec<Rc<Local>>; 2],
    /// By rollup and asset.
    paid: [[u64; 2]; 2],
    left: [bool; 2],
}

struct World {
    r: StdRng,
    committees: [Vec<Scheme>; 2],
    keys: Vec<PrivateKey>,
    origin: Digest,
    contract: Contract,
    mirror: Mirror,
    /// Both at the start of every L1 block, the newest last.
    past: Vec<(Contract, Mirror)>,
    /// The blocks of each rollup, as its committee sees them.
    paths: [Vec<Rc<Local>>; 2],
    /// What the committees agreed on. If they are faulty, that may be more than one merge in a place.
    confirmed: BTreeMap<Key, Vec<Merge>>,
    certificates: Vec<(Merge, Certificate)>,
    merges: BTreeMap<Digest, u64>,
    views: u64,
    nonce: u64,
    /// A record for each asset.
    texts: [String; 2],
    coverage: BTreeMap<&'static str, usize>,
}

fn total(state: &State, chain: Asset, asset: Asset) -> u64 {
    state.holdings(chain, asset).try_into().unwrap()
}

/// What the model has of a state: merges, tokens that the open join locked, others, and those withdrawn.
fn point(state: &State, chain: Asset, asset: Asset) -> Vec<u64> {
    let slot = crate::market::Slot::balance(chain, asset, &WITHDRAWN);
    let out = state.get(&slot);
    let locked = state.locks.iter().filter(|slot| slot.asset(chain) == Some(asset));
    let held: u64 = locked.map(|slot| state.get(slot)).sum();
    let free = total(state, chain, asset) - held - out;
    match state.open_join() {
        Some(_) => vec![state.lane_height, 1, held, free, out],
        None => {
            assert_eq!(held, 0);
            vec![state.lane_height, 0, free, out]
        }
    }
}

impl World {
    fn new(seed: u64, committees: &[Vec<Scheme>; 2]) -> Self {
        let mut r = StdRng::seed_from_u64(seed);
        let keys: Vec<_> = (0..3).map(|i| PrivateKey::from_seed(90 + i)).collect();
        let accounts = ASSETS.map(|_| {
            keys.iter().map(|key| (key.id(), r.random_range(0..60))).collect::<BTreeMap<_, _>>()
        });
        let mut states = crate::market::genesis(&accounts, &Default::default()).unwrap();
        for state in &mut states {
            state.rollup = true;
            state.min_bid = r.random_range(0..=1);
        }
        let origin = Sha256::hash(&[b"origin"]);
        let wait = r.random_range(3..=12);
        let checks = committees.each_ref().map(|c| c[3].clone());
        let contract = Contract::new(checks, origin, &states, wait, PATIENCE);
        let texts = ASSETS.map(|asset| {
            let [a, b] = [0, 1].map(|i| total(&states[i], ASSETS[i], asset));
            format!("S {wait} {a} {b} =\n")
        });
        let start = [0, 1].map(|i| {
            Rc::new(Local {
                digest: crate::base::genesis(Chain::ALL[i]),
                block: None,
                lane: None,
                acts: Default::default(),
                state: states[i].clone(),
            })
        });
        let paths = start.clone().map(|start| vec![start]);
        let mirror = Mirror {
            proven: start,
            posted: Default::default(),
            paid: Default::default(),
            left: [false; 2],
        };
        Self {
            r,
            committees: committees.clone(),
            keys,
            origin,
            past: vec![(contract.clone(), mirror.clone())],
            contract,
            mirror,
            paths,
            confirmed: BTreeMap::new(),
            certificates: vec![],
            merges: BTreeMap::new(),
            views: 0,
            nonce: 0,
            texts,
            coverage: BTreeMap::new(),
        }
    }

    fn saw(&mut self, what: &'static str) {
        *self.coverage.entry(what).or_default() += 1;
    }

    /// Where the lane goes on for a rollup in this state.
    fn next(&self, state: &State) -> Key {
        let parent = if state.lane_height == 0 { self.origin } else { state.lane_tip };
        Key { height: state.lane_height + 1, parent }
    }

    /// Numbers for a merge, going by what it does to one asset.
    fn moved(&mut self, merge: &Merge, effect: &Effect, asset: usize) -> Vec<u64> {
        let count = self.merges.len() as u64;
        let id = *self.merges.entry(Sha256::hash(&[merge.encode().as_ref()])).or_insert(count);
        let [a, b] = effect.moves.map(|moves| moves[asset]);
        vec![id, a.0, b.0, a.1, b.1]
    }

    fn certify(&mut self, chain: usize, tip: Digest) -> Finalization<Scheme, Digest> {
        self.views += 1;
        certify_in(self.views, tip, &self.committees[chain][..3])
    }

    fn request(&mut self) -> Request {
        let (from, to) = (self.r.random_range(0..3), self.r.random_range(0..3));
        let (from, to) = (self.keys[from].clone(), self.keys[to].clone());
        let asset = ASSETS[self.r.random_range(0..2)];
        let to_chain = ASSETS[self.r.random_range(0..2)];
        let amount = self.r.random_range(0..20);
        let mut ops =
            vec![Op::Cross { asset, to: to_chain, from: from.id(), payee: to.id(), amount }];
        if self.r.random_ratio(1, 2) {
            let (chain, amount) = (to_chain, self.r.random_range(0..10));
            let (from, to) = (to.id(), from.id());
            ops.push(Op::Move { chain, asset, from, to, amount });
        }
        self.nonce += 1;
        let fee = Fee { payer: from.id(), bid_a: 1, bid_b: 1 };
        Request::sign_paid(ops, self.nonce, Some(fee), MAX_EXPIRY, &[&from, &to])
    }

    /// Makes a block on top of another one. If users leave, it only settles a merge and withdraws.
    fn build(&mut self, chain: usize, below: &Local, leaving: bool) -> Local {
        let asset = ASSETS[chain];
        let mut state = below.state.clone();
        let time = self.r.random_range(state.time..=self.contract.time().max(state.time));
        let key = self.next(&state);
        let own = |merge: &Merge| match merge {
            Merge::Execute { a, b } => {
                let join = [a, b][chain].join().unwrap();
                state.open_join() == Some(Sha256::hash(&[join.encode().as_ref()]))
            }
            _ => true,
        };
        let confirmed: Vec<_> = self.confirmed.get(&key).into_iter().flatten().collect();
        let mut lane: Vec<Merge> = confirmed.into_iter().filter(|m| own(m)).cloned().collect();
        let mut exit = None;
        if let Some(merge) = self.contract.decision(&key).cloned() {
            let merge = Merge::decode(merge).unwrap();
            if leaving && self.r.random_ratio(1, 4) {
                // Maybe wrong.
                exit = Some(lane.pop().unwrap_or(Merge::Skip));
            } else if leaving || !lane.contains(&merge) && self.r.random_ratio(3, 4) {
                exit = Some(merge);
            }
        } else if leaving && self.r.random_ratio(1, 3) {
            exit = Some(Merge::Skip); // Too early.
        }
        let lane = match lane.len() {
            n if n > 0 && !leaving && exit.is_none() && self.r.random_ratio(4, 5) => {
                Some(lane.swap_remove(self.r.random_range(0..n)))
            }
            _ => None,
        };
        let history =
            History::replay(&state, self.origin, lane.as_slice()).expect("closes the next joins");
        assert!(state.settle(asset, &history, history.height));
        let exit = exit.map(|merge| Exit::Settled(Box::new(merge)));
        assert!(exit.as_ref().is_none_or(|exit| state.exit(asset, exit, time)));
        assert!(state.begin(asset, time));

        let (mut transfers, mut calls) = (vec![], vec![]);
        let mut out = [vec![], vec![]];
        let count = self.r.random_range(0..3);
        let payments = self.r.random_range(0..=count);
        for i in 0..count {
            let from = self.keys[self.r.random_range(0..3)].clone();
            let leaves = leaving || self.r.random_ratio(1, 3);
            let to = if leaves { WITHDRAWN } else { self.keys[self.r.random_range(0..3)].id() };
            let amount = self.r.random_range(0..12);
            if i < payments {
                let nonce = state.nonce(&from.id());
                let transfer = Transfer::sign(&from, asset, &to, amount, nonce);
                if state.transfer(asset, &transfer) {
                    transfers.push(transfer);
                    out[chain].extend(leaves.then_some(amount));
                }
            } else {
                self.nonce += 1;
                let what = ASSETS[self.r.random_range(0..2)];
                let op = Op::Move { chain: asset, asset: what, from: from.id(), to, amount };
                let bid = state.min_bid;
                let fee = Fee { payer: from.id(), bid_a: bid, bid_b: bid };
                let mut signers = vec![from.clone()];
                signers.extend(self.keys.iter().find(|k| k.id() == to && **k != from).cloned());
                let signers: Vec<_> = signers.iter().collect();
                let call =
                    Request::sign_paid(vec![op], self.nonce, Some(fee), MAX_EXPIRY, &signers);
                let mut after = state.clone();
                if after.call(asset, &call) {
                    state = after;
                    calls.push(call);
                    out[what as usize].extend(leaves.then_some(amount));
                }
            }
        }
        if out.iter().any(|out| !out.is_empty()) {
            self.saw("withdrawal");
        }
        let mut join = None;
        if exit.is_none() && !leaving && state.idle(asset) && self.r.random_ratio(2, 3) {
            // Usually answers the partner.
            let partner = &self.paths[1 - chain].last().unwrap().state;
            let same = self.next(partner) == self.next(&state);
            let theirs = self.paths[1 - chain].iter().rev().find_map(|local| {
                let (block, _) = local.block.as_ref()?;
                block.join.as_ref().filter(|join| same && join.seq == partner.joined)
            });
            let mut batch: Vec<_> = match theirs.filter(|_| self.r.random_ratio(9, 10)) {
                Some(join) => join.programs.iter().map(|p| p.request.clone()).collect(),
                None => (0..self.r.random_range(1..=2)).map(|_| self.request()).collect(),
            };
            batch.retain(|request| request.merges());
            batch.sort_by_key(Request::rank);
            let before = state.clone();
            join = state.join(asset, batch);
            if join.is_none() {
                state = before;
            }
        }

        let mut acts = [vec![], vec![]];
        let settled = match &exit {
            Some(Exit::Settled(merge)) => Some(&**merge),
            _ => lane.as_ref(),
        };
        for (i, acts) in acts.iter_mut().enumerate() {
            if let Some(merge) = settled {
                acts.push(match Proof::of_merge(merge) {
                    Some(effect) => [vec![1], self.moved(merge, &effect, i)].concat(),
                    None => vec![0],
                });
            }
            acts.extend(out[i].iter().map(|amount| vec![3, *amount]));
            if join.is_some() {
                acts.push(vec![2, point(&state, asset, ASSETS[i])[2]]);
            }
        }
        let block = Block {
            chain: asset,
            parent: below.digest,
            height: state.height,
            time,
            lane_height: state.lane_height,
            lane_tip: state.lane_tip,
            yielded: false,
            from_l1: state.from_l1,
            transfers,
            calls,
            ethereum: vec![],
            join,
            exit,
            state: None,
        };
        let (proof, after) = Proof::of_blocks(
            asset,
            self.origin,
            below.digest,
            &below.state,
            std::slice::from_ref(&block),
            lane.as_slice(),
        )
        .expect("the block is valid");
        assert_eq!(after, state);
        for (i, out) in out.iter().enumerate() {
            let said = proof.withdrawn.iter().filter(|((asset, _), _)| *asset as usize == i);
            assert_eq!(said.map(|(_, amount)| amount).sum::<u64>(), out.iter().sum::<u64>());
        }
        let digest = block.digest();
        let finalization = self.certify(chain, digest);
        if let Some(merge) = &lane {
            let (header, later) = (block.header(), vec![]);
            let certificate = Certificate { header, later, finalization: finalization.clone() };
            self.certificates.push((merge.clone(), certificate));
        }
        Local { digest, block: Some((block, finalization)), lane, acts, state }
    }

    fn extend(&mut self, chain: usize) {
        let below = self.paths[chain].last().unwrap().clone();
        let block = self.build(chain, &below, false);
        if block.state.lane_height > self.contract.decided() {
            self.saw("built on a confirmation");
        }
        // Someone may show the certificate of a later block.
        if let Some((_, certificate)) = self.certificates.last_mut()
            && certificate.later.is_empty()
            && certificate.header.digest() == below.digest
            && let Some((block, finalization)) = &block.block
        {
            certificate.later.push(block.header());
            certificate.finalization = finalization.clone();
        }
        self.paths[chain].push(Rc::new(block));
    }

    /// The committees agree on a merge, if both rollups are at the same place.
    fn confirm(&mut self) {
        let tips = self.paths.each_ref().map(|path| path.last().unwrap().clone());
        let key = self.next(&tips[0].state);
        if key != self.next(&tips[1].state) {
            return;
        }
        // Faulty ones agree on something else later.
        if self.confirmed.contains_key(&key) && self.r.random_ratio(9, 10) {
            return;
        }
        let claims = [0, 1].map(|chain| {
            let open = tips[chain].state.open_join()?;
            let mut blocks = self.paths[chain].iter().filter_map(|l| l.block.as_ref());
            let (block, finalization) = blocks.rfind(|(block, _)| block.join.is_some())?;
            let join = block.join.as_ref()?;
            assert_eq!(open, Sha256::hash(&[join.encode().as_ref()]));
            let (block, finalization) = (block.clone(), finalization.clone());
            Some(Claim { seq: join.seq, block, headers: vec![], finalization })
        });
        let merge = match claims {
            [Some(a), Some(b)] if self.r.random_ratio(9, 10) => Merge::Execute { a, b },
            [None, None] => return,
            _ if self.r.random_ratio(1, 3) => Merge::Skip,
            _ => return,
        };
        self.confirmed.entry(key).or_default().push(merge);
    }

    /// Writes down a call, and what the contract knows afterwards. `None` if it refused.
    fn record(&mut self, asset: usize, tag: &str, input: &[u64], accepted: Option<bool>) {
        let decided = self.contract.decided();
        let mut output = vec![];
        output.extend(accepted.map(u64::from));
        if accepted != Some(false) {
            let mut key = Key { height: 1, parent: self.origin };
            while let Some(payload) = self.contract.decision(&key) {
                let skipped = Merge::decode(payload.clone()).unwrap() == Merge::Skip;
                let id = || self.merges[&Sha256::hash(&[payload.as_ref()])] + 2;
                output.push(if skipped { 1 } else { id() });
                let tip = chimera_lane::block_digest(&key, payload);
                key = Key { height: key.height + 1, parent: tip };
            }
            output.push(0);
            let deadline = self.contract.deadline();
            output.extend(deadline.map_or(vec![0], |time| vec![1, time]));
            for (i, chain) in ASSETS.into_iter().enumerate() {
                let (mirror, what) = (&self.mirror, ASSETS[asset]);
                let paid = mirror.paid[i][asset];
                let proven = point(&mirror.proven[i].state, chain, what);
                let owed = proven.last().unwrap() - paid;
                assert_eq!(self.contract.owed(chain, what), u128::from(owed));
                let bridge = self.contract.bridge(chain, what);
                assert!(bridge >= owed, "the bridge cannot pay");
                output.extend([bridge, paid, u64::from(mirror.left[i])]);
                output.extend(proven);
                output.push(mirror.posted[i].len() as u64);
                let posted = mirror.posted[i].iter().rev();
                output.extend(posted.flat_map(|local| point(&local.state, chain, what)));
            }
        }
        let line = |l: &[u64]| l.iter().map(|x| format!(" {x}")).collect::<String>();
        let text = &mut self.texts[asset];
        writeln!(text, "{tag} {decided}{} ={}", line(input), line(&output)).unwrap();
    }

    fn record_both(&mut self, tag: &str, input: &[u64], accepted: Option<bool>) {
        for asset in 0..2 {
            self.record(asset, tag, input, accepted);
        }
    }

    fn post(&mut self, chain: usize) {
        let mirror = &self.mirror;
        let known = mirror.posted[chain].iter().chain([&mirror.proven[chain]]);
        let known: Vec<_> = known.map(|local| local.digest).collect();
        let path = &self.paths[chain];
        let Some(from) = path.iter().rposition(|local| known.contains(&local.digest)) else {
            return;
        };
        if from + 1 == path.len() {
            return;
        }
        let to = self.r.random_range(from + 1..path.len());
        let new = path[from + 1..=to].to_vec();
        let parent = path[from].digest;
        let kept =
            mirror.posted[chain].iter().position(|l| l.digest == parent).map_or(0, |i| i + 1);
        let blocks: Vec<_> = new.iter().map(|l| l.block.as_ref().unwrap().0.clone()).collect();
        let (_, finalization) = new.last().unwrap().block.as_ref().unwrap();
        let result = self.contract.post(ASSETS[chain], &blocks, finalization);
        if self.mirror.left[chain] {
            assert_eq!(result, Err(Refusal::Left));
            for asset in 0..2 {
                let input = [vec![chain as u64, 0]].concat();
                self.record(asset, "P", &input, Some(false));
            }
            return;
        }
        assert_eq!(result, Ok(()));
        let gone = self.mirror.posted[chain].len() - kept;
        // The model does this one block after another, so only compare after the last.
        let steps = |asset: usize| -> Vec<Vec<u64>> {
            let acts = |local: &Rc<Local>| {
                let acts = &local.acts[asset];
                [vec![chain as u64, acts.len() as u64], acts.concat()].concat()
            };
            new.iter().map(acts).collect()
        };
        let steps = [steps(0), steps(1)];
        if gone > 0 {
            self.saw("replaced posted blocks");
            self.mirror.posted[chain].truncate(kept);
            self.record_both("V", &[chain as u64, gone as u64], Some(true));
        }
        for (i, local) in new.into_iter().enumerate() {
            self.mirror.posted[chain].push(local);
            for (asset, steps) in steps.iter().enumerate() {
                self.record(asset, "P", &steps[i], Some(true));
            }
        }
    }

    fn prove(&mut self, chain: usize) {
        let posted = self.mirror.posted[chain].clone();
        if posted.is_empty() {
            return;
        }
        let to = self.r.random_range(0..posted.len());
        let blocks: Vec<_> =
            posted[..=to].iter().map(|l| l.block.as_ref().unwrap().0.clone()).collect();
        let merges: Vec<_> = posted[..=to].iter().filter_map(|l| l.lane.clone()).collect();
        let start = self.mirror.proven[chain].clone();
        let (proof, after) = Proof::of_blocks(
            ASSETS[chain],
            self.origin,
            start.digest,
            &start.state,
            &blocks,
            &merges,
        )
        .expect("valid blocks");
        assert_eq!(after, posted[to].state);
        let result = self.contract.prove(&proof);
        match result {
            Ok(()) => {
                self.saw("proof accepted");
                let path = &mut self.paths[chain];
                if !path.iter().any(|local| local.digest == posted[to].digest) {
                    // The committee wanted to replace it, but is too late.
                    let from = path.iter().position(|l| l.digest == start.digest).unwrap();
                    path.truncate(from + 1);
                    path.extend(posted[..=to].iter().cloned());
                }
                self.mirror.proven[chain] = posted[to].clone();
                self.mirror.posted[chain].drain(..=to);
            }
            Err(Refusal::Undecided) => self.saw("proof too early"),
            Err(Refusal::Contradicts) => self.saw("proof contradicts the L1"),
            other => panic!("{other:?}"),
        }
        let newer = (posted.len() - 1 - to) as u64;
        self.record_both("Q", &[chain as u64, newer], Some(result.is_ok()));
    }

    fn settle(&mut self) {
        let next = self.contract.decided() + 1;
        let fit: Vec<_> = self
            .certificates
            .iter()
            .filter(|(_, c)| c.header.lane_height == next || self.r.random_ratio(1, 20))
            .cloned()
            .collect();
        if fit.is_empty() {
            return;
        }
        let (merge, mut certificate) = fit[self.r.random_range(0..fit.len())].clone();
        let forged = self.r.random_ratio(1, 12);
        if forged {
            match self.r.random_range(0..3) {
                0 => certificate.header.from_l1 ^= true,
                1 => certificate.header.chain = certificate.header.chain.other(),
                _ => {
                    let tip = certificate.finalization.proposal.payload;
                    certificate.finalization = certify_in(1, tip, &self.committees[0][..3]);
                    if certificate.header.chain == Asset::A {
                        return;
                    }
                }
            }
        }
        let effect = Proof::of_merge(&merge);
        let missing = self.contract.settle(&merge, None, &certificate);
        if merge != Merge::Skip {
            assert!(missing.is_err(), "needs a proof");
            let effect = &**effect.as_ref().expect("runs");
            let other = self.next_wrong(effect);
            let refusal = self.contract.settle(&merge, Some(&Proof::of(other)), &certificate);
            let certified = missing != Err(Refusal::Uncertified);
            assert_eq!(refusal == Err(Refusal::Malformed), certified, "a proof of another merge");
        }
        let result = match missing {
            Ok(()) => Ok(()),
            Err(_) => self.contract.settle(&merge, effect.as_ref(), &certificate),
        };
        if forged {
            assert_eq!(result, Err(Refusal::Uncertified));
        }
        let k = next - 1;
        match result {
            Err(Refusal::Uncertified) => return self.saw("wrong certificate"),
            Err(Refusal::NotJoined) => self.saw("merge without proven joins"),
            Ok(()) => self.saw(if effect.is_some() { "merge ran" } else { "certified skip" }),
            other => panic!("{other:?}"),
        }
        let Some(effect) = effect else {
            // It was accepted, so what the contract knows changed, but not the bridges.
            return self.record_both("K", &[k], Some(true));
        };
        for asset in 0..2 {
            let input = [vec![k], self.moved(&merge, &effect, asset)].concat();
            // The model only sees amounts, and not that a join is another one.
            let visible = (0..2).any(|i| {
                let proven = point(&self.mirror.proven[i].state, ASSETS[i], ASSETS[asset]);
                proven[..3] != [k, 1, effect.moves[i][asset].0]
            });
            if result.is_ok() || visible {
                self.record(asset, "U", &input, Some(result.is_ok()));
            }
        }
    }

    /// What another merge does.
    fn next_wrong(&mut self, effect: &Effect) -> Effect {
        let mut other = effect.clone();
        let i = self.r.random_range(0..2);
        match self.r.random_range(0..3) {
            0 => other.joins[i] = Sha256::hash(&[b"another join"]),
            1 => other.blocks[i].0 += 1,
            _ => other.blocks[i].1 += 1,
        }
        other
    }

    fn tick(&mut self) {
        let decided = self.contract.decided();
        let time = self.contract.time() + self.r.random_range(1..=2);
        self.contract.block(time);
        if self.contract.decided() > decided {
            self.saw("deadline passed");
        }
        self.record_both("N", &[time], Some(true));
        self.past.push((self.contract.clone(), self.mirror.clone()));
    }

    fn reorg(&mut self) {
        let drop = self.r.random_range(1..=3);
        if self.past.len() <= drop {
            return;
        }
        self.saw("reorg");
        let decided = self.contract.decided();
        self.past.truncate(self.past.len() - drop);
        (self.contract, self.mirror) = self.past.last().unwrap().clone();
        if self.contract.decided() < decided {
            self.saw("reorg took back a merge");
        }
        self.record_both("R", &[drop as u64], None);
    }

    fn pay(&mut self) {
        let (chain, asset) = (self.r.random_range(0..2), self.r.random_range(0..2));
        let user = self.keys[self.r.random_range(0..3)].id();
        match self.contract.pay(ASSETS[chain], ASSETS[asset], user) {
            Ok(amount) => {
                self.saw("paid");
                self.mirror.paid[chain][asset] += amount;
                self.record(asset, "Y", &[chain as u64, amount], Some(true));
            }
            Err(refusal) => assert_eq!(refusal, Refusal::Nothing),
        }
    }

    /// The committee gives up blocks that are not proven.
    fn roll_back(&mut self, chain: usize) {
        let proven = self.mirror.proven[chain].digest;
        let path = &mut self.paths[chain];
        let from = path.iter().position(|local| local.digest == proven);
        let Some(from) = from.filter(|from| from + 1 < path.len()) else { return };
        path.truncate(self.r.random_range(from + 1..path.len()));
        self.saw("rolled back");
    }

    fn leave(&mut self, chain: usize) {
        let below = self.mirror.proven[chain].clone();
        let (certificates, was) = (self.certificates.len(), self.mirror.left[chain]);
        let block = self.build(chain, &below, true);
        self.certificates.truncate(certificates);
        let blocks = [block.block.as_ref().unwrap().0.clone()];
        let (asset, origin) = (ASSETS[chain], self.origin);
        let (proof, _) =
            Proof::of_blocks(asset, origin, below.digest, &below.state, &blocks, &[]).unwrap();
        let result = self.contract.leave(&proof);
        match result {
            Err(Refusal::Alive) => {
                assert!(!was || blocks[0].time > self.contract.time());
                return self.saw("not dead");
            }
            Err(Refusal::Undecided) => self.saw("left too early"),
            Err(Refusal::Contradicts) => self.saw("left with a wrong merge"),
            Ok(()) => self.saw("left"),
            other => panic!("{other:?}"),
        }
        let acts = block.acts.clone();
        if result.is_ok() {
            self.mirror.proven[chain] = Rc::new(block);
            self.mirror.posted[chain].clear();
            self.mirror.left[chain] = true;
        }
        for (asset, acts) in acts.iter().enumerate() {
            let input = [vec![chain as u64, acts.len() as u64], acts.concat()].concat();
            self.record(asset, "L", &input, Some(result.is_ok()));
        }
    }

    fn step(&mut self, silent: Option<usize>) {
        let chain = self.r.random_range(0..2);
        match self.r.random_range(0..100) {
            0..=27 => self.extend(chain),
            28..=39 => self.confirm(),
            40..=54 => self.post(chain),
            55..=71 if silent != Some(chain) => self.prove(chain),
            55..=71 => self.leave(chain),
            72..=83 => self.settle(),
            84..=89 => self.tick(),
            90..=93 => self.pay(),
            94..=96 => self.roll_back(chain),
            97 => self.reorg(),
            _ => {
                // Going on from something else than the L1 decided is useless.
                let state = &self.paths[chain].last().unwrap().state;
                let place = Key { height: state.lane_height, parent: state.lane_tip };
                if place.height <= self.contract.decided() && self.r.random_ratio(1, 2) {
                    self.roll_back(chain);
                }
            }
        }
    }
}

fn header_of(world: &World) -> Option<&Header> {
    world.certificates.first().map(|(_, certificate)| &certificate.header)
}

fn run(seeds: std::ops::Range<u64>) -> (String, BTreeMap<&'static str, usize>) {
    let committees = ASSETS.map(schemes);
    let (mut text, mut coverage) = (String::new(), BTreeMap::<_, usize>::new());
    for seed in seeds {
        let mut world = World::new(seed, &committees);
        for step in 0..260 {
            // In some runs, a rollup dies.
            let silent = (seed % 2 == 0 && step > 100 + seed).then_some((seed / 2 % 2) as usize);
            world.step(silent);
            for (posted, chain) in world.mirror.posted.iter().zip(ASSETS) {
                let contract = &world.contract;
                assert!(posted.iter().all(|local| contract.posted(chain, &local.digest)));
                assert_eq!(contract.count_posted(chain), posted.len());
            }
        }
        assert!(header_of(&world).is_none_or(|header| !header.from_l1));
        world.texts.iter().for_each(|t| text.push_str(t));
        for (what, count) in world.coverage {
            *coverage.entry(what).or_default() += count;
        }
    }
    (text, coverage)
}

#[test]
fn trace_rollups() {
    let threads: Vec<_> =
        (0..4).map(|i| std::thread::spawn(move || run(i * 40..(i + 1) * 40))).collect();
    let (mut text, mut coverage) = (String::new(), BTreeMap::<_, usize>::new());
    for thread in threads {
        let (part, seen) = thread.join().unwrap();
        text.push_str(&part);
        for (what, count) in seen {
            *coverage.entry(what).or_default() += count;
        }
    }
    if let Some(dir) = std::env::var_os("CHIMERA_TRACE_DIR") {
        std::fs::write(std::path::Path::new(&dir).join("rollups"), text).unwrap();
    }
    let cases = coverage.len() == 19 && coverage.values().all(|n| *n >= 5);
    assert!(cases, "the traces miss cases: {coverage:?}");
}
