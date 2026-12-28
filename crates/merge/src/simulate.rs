//! Finds out what the calls of a program use, by running it on the last state of both chains.
//!
//! This runs the same code as a merged block. Whenever something is missing on the program's [`List`], it adds
//! that and starts over. So a list that works here also works in a merge, unless something changes in between.
use crate::{
    calls::{Calls, Contract, Failure, JOIN_GAS, Loaded, MAX_CODE, Site, Why, World},
    evm::{Address, MARKET, address, allowance, stored},
    market::{self, Slot},
    tx::{Asset, MAX_SLOTS, Op, Request, TRANSIT, UserId, record},
};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, RangeCfg, Read, Write};
use revm::primitives::keccak256;
use std::collections::{BTreeMap, BTreeSet};

#[cfg(doc)]
use crate::calls::List;

/// How often to start over at most.
const MAX_ROUNDS: usize = 2000;

const CHAINS: [Asset; 2] = [Asset::A, Asset::B];

record!(
    /// Asks a chain for a part of its state.
    #[derive(Default)]
    Need {
        /// Numbers with names.
        slots: Vec<Slot> = (RangeCfg::from(..=MAX_SLOTS), ()),
        /// Accounts that may have code, in order, and words of their storage.
        contracts: Vec<(Address, Vec<[u8; 32]>)> =
            (RangeCfg::from(..=MAX_SLOTS), ((), (RangeCfg::from(..=MAX_SLOTS), ()))),
    }
);

record!(
    /// The answer, all from one block.
    Found {
        /// Which rules the chain has for calls.
        version: u8 = (),
        /// What contracts there see as the id of their chain.
        chain_id: u64 = (),
        /// The height of the block.
        height: u64 = (),
        /// Its time.
        time: u64 = (),
        /// The numbers.
        numbers: Vec<u64> = (RangeCfg::from(..=MAX_SLOTS), ()),
        /// Which of the contracts let merges lock their storage.
        open: Vec<bool> = (RangeCfg::from(..=MAX_SLOTS), ()),
        /// The contracts. Those without code are ordinary accounts. Empty if the chain has no EVM.
        contracts: Vec<Loaded> = (RangeCfg::from(..=MAX_SLOTS), ()),
    }
);

/// What a program would do now.
#[derive(Clone, Debug)]
pub struct Simulation {
    /// The program with everything that its calls use on its list, as far as we found out.
    pub request: Request,
    /// Why it would fail.
    pub failure: Option<Failure>,
    /// What each step returns, unless the program fails.
    pub results: Vec<Bytes>,
    /// The gas that each call uses, by step.
    pub gas: BTreeMap<usize, u64>,
    /// Contracts that calls change, but that did not opt in. Their chain refuses the program.
    pub closed: BTreeSet<(Asset, Address)>,
}

/// Runs the program without checking who agrees, and completes its list. Also sets the gas of the steps in `auto`
/// to what they need and some more. `users` are those whose addresses can turn up. `ask` gets a part of a
/// chain's state.
pub fn simulate<E>(
    request: Request,
    auto: &BTreeSet<usize>,
    users: &[UserId],
    ask: impl FnMut(Asset, &Need) -> Result<Found, E>,
) -> Result<Simulation, E> {
    let users = users.iter().map(|user| (address(user), *user)).collect();
    let mut run = Search { ask, users, seen: BTreeSet::new() };
    let fixed = request.calls().filter(|(step, _)| !auto.contains(step));
    let left =
        JOIN_GAS.saturating_sub(fixed.fold(0, |sum, (_, call)| sum.saturating_add(call.gas)));
    let most: BTreeMap<_, _> = auto.iter().map(|step| (*step, left / auto.len() as u64)).collect();
    let mut request = request;
    set_gas(&mut request, &most);
    let mut best = run.complete(request)?;
    if best.failure.is_some() || auto.is_empty() {
        return Ok(best);
    }
    // Some of it is only needed for a while, so what it used in the end may be too little.
    for quarters in [5, 6, 8, 12] {
        let enough = |(step, most): (&usize, &u64)| {
            (*step, (best.gas[step] * quarters / 4).saturating_add(5000).min(*most))
        };
        let gas = most.iter().map(enough).collect();
        let mut request = best.request.clone();
        set_gas(&mut request, &gas);
        let with_less = run.complete(request)?;
        if with_less.failure.is_none() {
            best = with_less;
            break;
        }
    }
    Ok(best)
}

fn set_gas(request: &mut Request, amounts: &BTreeMap<usize, u64>) {
    for (step, amount) in amounts {
        if let Some(Op::Call { gas, .. }) = request.ops.get_mut(*step) {
            *gas = *amount;
        }
    }
}

struct Search<F> {
    ask: F,
    users: BTreeMap<Address, UserId>,
    /// Addresses that turned up.
    seen: BTreeSet<Address>,
}

impl<E, F: FnMut(Asset, &Need) -> Result<Found, E>> Search<F> {
    fn user(&self, address: &Address) -> UserId {
        self.users.get(address).copied().unwrap_or(UserId::wallet(*address))
    }

    /// Runs the program again and again, until its list is complete or nothing helps.
    fn complete(&mut self, mut request: Request) -> Result<Simulation, E> {
        self.seen.extend(self.users.keys());
        for (_, call) in request.calls() {
            self.seen.extend([address(call.from), *call.to]);
            // Arguments that look like addresses.
            let words = call.data.get(4..).unwrap_or_default().as_chunks::<32>().0.iter();
            let words = words.filter(|word| word[..12] == [0; 12] && word[12..20] != [0; 8]);
            self.seen.extend(words.map(|word| Address::try_from(&word[12..]).expect("20 bytes")));
        }
        // A chain refuses programs with calls that use contracts as if they were users.
        for (chain, slot) in request.footprint() {
            if let Slot::Native(user) = &slot
                && request.calls().any(|(_, call)| call.chain == chain)
            {
                self.add_code(&mut request, chain, address(user))?;
            }
        }
        for round in 1.. {
            let (result, closed) = self.run(&request)?;
            let failure = result.as_ref().err().copied();
            let known = match failure {
                Some(Failure { step, why }) if round < MAX_ROUNDS => {
                    let chain = request.calls().find(|(i, _)| *i == step).map(|(_, c)| c.chain);
                    match (chain, why) {
                        (Some(chain), Why::Account(account)) => {
                            self.add_account(&mut request, chain, account)?
                        }
                        (Some(chain), Why::Word(contract, word)) => {
                            self.add_word(&mut request, chain, contract, word)?
                        }
                        _ => false,
                    }
                }
                _ => false,
            };
            if !known {
                let (results, gas) = result.unwrap_or_default();
                return Ok(Simulation { request, failure, results, gas, closed });
            }
        }
        unreachable!("ends after `MAX_ROUNDS`")
    }

    /// Runs it once with the list that it has.
    #[allow(clippy::type_complexity)] // Only used above.
    fn run(
        &mut self,
        request: &Request,
    ) -> Result<(Result<(Vec<Bytes>, BTreeMap<usize, u64>), Failure>, BTreeSet<(Asset, Address)>), E>
    {
        let (mut view, mut closed) = (BTreeMap::new(), BTreeSet::new());
        let (mut words, mut codes) = (BTreeMap::new(), BTreeMap::new());
        let mut sites = Vec::new();
        for chain in CHAINS {
            let slots: Vec<_> = request.slots(chain).collect();
            let listed: Vec<_> = request.list.on(chain).collect();
            let contracts = listed.iter().map(|c| (c.address, c.places().collect())).collect();
            let found = (self.ask)(chain, &Need { slots: slots.clone(), contracts })?;
            let Found { version, chain_id, height, time, .. } = found;
            let site = Site { version, chain_id, height, time };
            view.extend(slots.into_iter().map(|slot| (chain, slot)).zip(found.numbers));
            for contract in found.contracts {
                codes.insert((chain, contract.address), contract.code);
                let loaded = contract.words.into_iter();
                words.extend(loaded.map(|(p, word)| ((chain, contract.address, p), word)));
            }
            let refused = listed.iter().zip(found.open).filter(|(c, open)| c.locks() && !open);
            closed.extend(refused.map(|(contract, _)| (chain, contract.address)));
            sites.push(site);
        }
        let world = World { chains: [sites[0], sites[1]], words, codes };
        let mut calls = Calls::new(&world, request);
        let result = market::execute(&request.ops, &request.fills, view, Some(&mut calls));
        let steps = request.calls().map(|(step, _)| step);
        let gas = steps.zip(&calls.done).map(|(step, called)| (step, called.done.receipt.gas));
        let gas = gas.collect();
        Ok((result.map(|(_, results)| (results, gas)), closed))
    }

    /// Lists a contract if this account is one, and returns its place on the list.
    fn add_code(
        &mut self,
        request: &mut Request,
        chain: Asset,
        account: Address,
    ) -> Result<Option<usize>, E> {
        self.seen.insert(account);
        let list = &mut request.list.contracts;
        let place = list.binary_search_by_key(&(chain, account), |c| (c.chain, c.address));
        let Err(place) = place else { return Ok(place.ok()) };
        let need = Need { slots: vec![], contracts: vec![(account, vec![])] };
        let found = (self.ask)(chain, &need)?.contracts.pop();
        let code = found.map(|found| found.code).unwrap_or_default();
        if code.is_empty() || code.len() > MAX_CODE {
            return Ok(None);
        }
        let (hash, size) = (keccak256(&code).0, code.len() as u32);
        let (address, ether, words, allowances) = (account, false, vec![], vec![]);
        list.insert(place, Contract { chain, address, hash, size, ether, words, allowances });
        Ok(Some(place))
    }

    /// Lists an account, or its ether if it is there already. Returns whether that changed anything.
    fn add_account(
        &mut self,
        request: &mut Request,
        chain: Asset,
        account: Address,
    ) -> Result<bool, E> {
        let before = request.list.contracts.len();
        if let Some(place) = self.add_code(request, chain, account)? {
            let contract = &mut request.list.contracts[place];
            let more = !contract.ether && account != MARKET;
            if request.list.contracts.len() == before {
                request.list.contracts[place].ether |= more;
                return Ok(more);
            }
            return Ok(true);
        }
        Ok(add_slot(request, chain, Slot::Native(self.user(&account))))
    }

    /// Lists a word of storage. Returns whether that changed anything.
    fn add_word(
        &mut self,
        request: &mut Request,
        chain: Asset,
        contract: Address,
        word: [u8; 32],
    ) -> Result<bool, E> {
        let Some(place) = self.add_code(request, chain, contract)? else { return Ok(false) };
        if contract != MARKET {
            let words = &mut request.list.contracts[place].words;
            let Err(at) = words.binary_search(&word) else { return Ok(false) };
            words.insert(at, word);
            return Ok(true);
        }
        // Its numbers have names. The word is a hash of the name, so try those that make sense.
        let users = self.seen.iter().map(|address| self.user(address)).chain([TRANSIT]);
        let owned = users.flat_map(|u| [Slot::Bridged(u), Slot::Collateral(u), Slot::Debt(u)]);
        let slots = [Slot::Cash, Slot::Price, Slot::Abroad].into_iter();
        let slots = slots.chain(CHAINS.map(Slot::Reserve)).chain(owned);
        if let Some(slot) = slots.into_iter().find(|slot| stored(chain, slot) == Some(word)) {
            // Contracts agree to that if their ether is listed.
            if let Some(user) = slot.user().map(address)
                && let Some(place) = self.add_code(request, chain, user)?
            {
                request.list.contracts[place].ether = user != MARKET;
            }
            return Ok(add_slot(request, chain, slot));
        }
        let mut pairs = self.seen.iter().flat_map(|a| self.seen.iter().map(move |b| (*a, *b)));
        let Some(pair) = pairs.find(|(owner, spender)| allowance(*owner, *spender) == word) else {
            return Ok(false);
        };
        let allowances = &mut request.list.contracts[place].allowances;
        let Err(at) = allowances.binary_search(&pair) else { return Ok(false) };
        allowances.insert(at, pair);
        Ok(true)
    }
}

/// Returns whether it was missing.
fn add_slot(request: &mut Request, chain: Asset, slot: Slot) -> bool {
    let slots = &mut request.list.slots;
    let Err(at) = slots.binary_search(&(chain, slot.clone())) else { return false };
    slots.insert(at, (chain, slot));
    true
}
