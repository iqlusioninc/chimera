//! Runs the programs that two chains joined.
//!
//! This only needs the joins, and nothing from the node. So it also compiles for a zkVM, see
//! [`Effect`].
use crate::{
    calls::{Called, Calls, Failure, Site, Words, World},
    market,
    tx::{Asset, Join, Request, View},
};
use bytes::{BufMut, Bytes};
use commonware_codec::{DecodeExt as _, Encode as _, EncodeSize, Write};
use commonware_cryptography::sha256::Digest;
use std::collections::BTreeMap;

/// What a merged block did with a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome {
    /// Whether it took effect.
    pub ran: bool,
    /// Why it had no effect, if both chains joined it.
    pub failure: Option<Failure>,
    /// When it expires. A chain may not have joined it, but has to know how long to remember it.
    pub expires: u64,
}

/// The effect of a merged block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Resolution {
    /// Whether it closes the open join of chain A and of chain B.
    pub closes: [bool; 2],
    /// The requests it settles. Programs that only one chain joined
    /// are missing, also after an abort, unless that chain gives up on them. They can run later.
    pub outcomes: BTreeMap<Digest, Outcome>,
    /// New values of what the joins had locked. Empty after an abort.
    pub writes: View,
    /// The same for words of contracts.
    pub words: Words,
    /// Calls that took effect, in order.
    pub calls: Vec<Called>,
    /// Whether nobody knows from it what the chains had joined. Then each chain settles the programs
    /// of its own join, and does not use the number of a join that it did not make.
    pub skips: bool,
}

/// What happens to a program that a chain gives up on.
pub(crate) fn dropped(request: &Request) -> (Digest, Outcome) {
    (request.id(), Outcome { ran: false, failure: None, expires: request.expires })
}

/// Runs the programs that are in both joins. `blocks` has the height and time of the block with each join.
pub(crate) fn run(joins: [&Join; 2], blocks: [(u64, u64); 2]) -> Resolution {
    let site = |chain: Asset| {
        let (Join { version, chain_id, .. }, (height, time)) =
            (joins[chain as usize], blocks[chain as usize]);
        let (version, chain_id) = (*version, *chain_id);
        Site { version, chain_id, height, time }
    };
    let sites = [Asset::A, Asset::B].map(site);
    let (mut outcomes, mut words, mut calls) = (BTreeMap::new(), Words::new(), Vec::new());
    let mut codes = BTreeMap::new();
    let mut writes: View = View::new();
    for (chain, join) in [Asset::A, Asset::B].into_iter().zip(joins) {
        writes.extend(join.locked.iter().map(|(slot, value)| ((chain, slot.clone()), *value)));
        for contract in &join.contracts {
            codes.insert((chain, contract.address), contract.code.clone());
            let loaded = contract.words.iter();
            words.extend(loaded.map(|(place, word)| ((chain, contract.address, *place), *word)));
        }
    }
    let mut world = World { chains: sites, words, codes };
    let [ours, theirs] =
        joins.map(|j| j.programs.iter().map(|p| (p.request.id(), p)).collect::<BTreeMap<_, _>>());
    // Both joins have the same order, so it does not matter which one this follows.
    for program in &joins[0].programs {
        let id = program.request.id();
        if theirs.contains_key(&id) {
            // It only sees what it listed itself, whatever other programs there are.
            let request = &program.request;
            let own = request.footprint().into_iter();
            let own = own.map(|key| (key.clone(), writes[&key])).collect();
            let mut run = Calls::new(&world, request);
            let result = market::execute(&request.ops, &request.fills, own, Some(&mut run));
            let Calls { words, done, .. } = run;
            let failure = result.as_ref().err().copied();
            let ran = failure.is_none();
            outcomes.insert(id, Outcome { ran, failure, expires: request.expires });
            if let Ok((own, _)) = result {
                writes.extend(own);
                world.words.extend(words);
                calls.extend(done);
            }
        }
    }
    for (id, program) in ours.iter().chain(&theirs) {
        if program.last && !outcomes.contains_key(id) {
            outcomes.extend([dropped(&program.request)]);
        }
    }
    let words = world.words;
    Resolution { closes: [true; 2], outcomes, writes, words, calls, skips: false }
}

/// Says what a merge does. This is what a rollup's proof of a merge states, so that the L1 does not have to run it.
///
/// It does not say that the joins are any good. The contract on the L1 only accepts joins that the rollups
/// have proven, and those proofs check all signatures and values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Effect {
    /// Digests of the joins of both rollups.
    pub joins: [Digest; 2],
    /// Height and time of the blocks that contain them. Contracts can ask for these.
    pub blocks: [(u64, u64); 2],
    /// For each rollup, how much of each asset its join locked, and how much is there afterwards.
    pub moves: [[(u64, u64); 2]; 2],
}

impl Effect {
    /// Runs the merge. `None` if a join is malformed.
    pub fn new(joins: [&Join; 2], blocks: [(u64, u64); 2]) -> Option<Self> {
        let chains = [Asset::A, Asset::B];
        chains.iter().zip(joins).all(|(chain, join)| join.fits(*chain)).then_some(())?;
        let writes = run(joins, blocks).writes;
        let mut moves = [[(0u64, 0u64); 2]; 2];
        for (chain, join) in chains.into_iter().zip(joins) {
            for (slot, old) in &join.locked {
                let Some(asset) = slot.asset(chain) else { continue };
                let (before, after) = &mut moves[chain as usize][asset as usize];
                *before = before.checked_add(*old)?;
                *after = after.checked_add(*writes.get(&(chain, slot.clone()))?)?;
            }
        }
        Some(Self { joins: joins.map(Join::digest), blocks, moves })
    }

    /// What to give to the program in the zkVM, which calls [`Self::prove`].
    pub fn input(joins: [&Join; 2], blocks: [(u64, u64); 2]) -> Vec<u8> {
        (blocks[0], blocks[1], joins[0].clone(), joins[1].clone()).encode().to_vec()
    }

    /// The whole program that runs in the zkVM. The proof makes the encoded result public.
    pub fn prove(input: &[u8]) -> Option<Self> {
        let (a, b, on_a, on_b) =
            <((u64, u64), (u64, u64), Join, Join)>::decode(Bytes::copy_from_slice(input)).ok()?;
        Self::new([&on_a, &on_b], [a, b])
    }
}

impl Write for Effect {
    fn write(&self, buf: &mut impl BufMut) {
        self.joins.iter().for_each(|join| join.write(buf));
        for (one, other) in self.blocks.iter().chain(self.moves.iter().flatten()) {
            one.write(buf);
            other.write(buf);
        }
    }
}

impl EncodeSize for Effect {
    fn encode_size(&self) -> usize {
        2 * 32 + (2 + 4) * 2 * 8
    }
}
