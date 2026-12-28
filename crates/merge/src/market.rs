//! What each chain holds besides plain accounts: the partner's asset, a swap pool, and a lending
//! market. Their rules decide who may change them, so nobody has to sign for them.
//!
//! Everything is a [`Slot`] with one number in it. A merge locks slots, whatever they stand for.
use crate::{
    calls::{Calls, Failure, Why},
    evm::Rules,
    tx::{Asset, Fill, Op, TRANSIT, UserId, View, WITHDRAWN},
};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, Read, ReadExt as _, Write};
use std::{borrow::Cow, collections::BTreeMap};

/// The value of one unit of collateral is `price / PRICE_SCALE` units of the asset lent.
pub const PRICE_SCALE: u64 = 1_000_000;
/// Percent of the collateral's value that can be borrowed.
pub const BORROW_PERCENT: u64 = 75;
/// A debt above this percentage of the collateral's value can be liquidated.
pub const LIQUIDATION_PERCENT: u64 = 80;
/// Value of the collateral that a liquidator gets, in percent of the debt repaid.
pub const REWARD_PERCENT: u64 = 105;
/// As the amount of a step that pays, moves or swaps something of [`TRANSIT`]: all that the program put there
/// so far. What a swap pays only shows when it runs.
pub const ALL: u64 = u64::MAX;
/// What a swap pool keeps of each payment, in thousandths.
pub const SWAP_FEE: u64 = 3;

/// One number in a chain's state.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Slot {
    /// A user's balance of the chain's own asset.
    Native(UserId),
    /// A user's balance of the partner's asset.
    Bridged(UserId),
    /// What the swap pool has of an asset.
    Reserve(Asset),
    /// What the lending market can lend. It lends the partner's asset.
    Cash,
    /// What a user pledged to the lending market, in the chain's own asset.
    Collateral(UserId),
    /// What a user owes the lending market.
    Debt(UserId),
    /// Price of the collateral, set by the chain's oracle.
    Price,
    /// Units of the chain's own asset that are on the partner chain. The partner can never send
    /// back more, so if it is captured, it cannot create this asset.
    Abroad,
    /// What users paid for running programs. The chain's treasurer can withdraw it.
    Fees,
}

impl Slot {
    /// Where `chain` keeps a user's balance of `asset`.
    pub fn balance(chain: Asset, asset: Asset, user: &UserId) -> Self {
        if chain == asset { Self::Native(*user) } else { Self::Bridged(*user) }
    }

    /// Which asset the number is an amount of, if it is one that `chain` has.
    pub(crate) fn asset(&self, chain: Asset) -> Option<Asset> {
        match self {
            Self::Native(_) | Self::Collateral(_) | Self::Fees => Some(chain),
            Self::Bridged(_) | Self::Cash => Some(chain.other()),
            Self::Reserve(asset) => Some(*asset),
            Self::Debt(_) | Self::Price | Self::Abroad => None,
        }
    }

    /// The user who has to agree to any change.
    pub fn owner(&self) -> Option<&UserId> {
        match self {
            Self::Native(user) | Self::Bridged(user) => {
                Some(user).filter(|user| ![TRANSIT, WITHDRAWN].contains(user))
            }
            _ => None,
        }
    }

    /// The user it is about, if any.
    pub fn user(&self) -> Option<&UserId> {
        match self {
            Self::Native(user)
            | Self::Bridged(user)
            | Self::Collateral(user)
            | Self::Debt(user) => Some(user),
            _ => None,
        }
    }

    fn tag(&self) -> u8 {
        match self {
            Self::Native(_) => 0,
            Self::Bridged(_) => 1,
            Self::Reserve(_) => 2,
            Self::Cash => 3,
            Self::Collateral(_) => 4,
            Self::Debt(_) => 5,
            Self::Price => 6,
            Self::Abroad => 7,
            Self::Fees => 8,
        }
    }
}

impl Write for Slot {
    fn write(&self, buf: &mut impl BufMut) {
        self.tag().write(buf);
        match self {
            Self::Native(user)
            | Self::Bridged(user)
            | Self::Collateral(user)
            | Self::Debt(user) => user.write(buf),
            Self::Reserve(asset) => asset.write(buf),
            Self::Cash | Self::Price | Self::Abroad | Self::Fees => {}
        }
    }
}

impl EncodeSize for Slot {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Native(user)
            | Self::Bridged(user)
            | Self::Collateral(user)
            | Self::Debt(user) => user.encode_size(),
            Self::Reserve(asset) => asset.encode_size(),
            Self::Cash | Self::Price | Self::Abroad | Self::Fees => 0,
        }
    }
}

impl Read for Slot {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(match u8::read(buf)? {
            0 => Self::Native(UserId::read(buf)?),
            1 => Self::Bridged(UserId::read(buf)?),
            2 => Self::Reserve(Asset::read(buf)?),
            3 => Self::Cash,
            4 => Self::Collateral(UserId::read(buf)?),
            5 => Self::Debt(UserId::read(buf)?),
            6 => Self::Price,
            7 => Self::Abroad,
            8 => Self::Fees,
            tag => return Err(Error::InvalidEnum(tag)),
        })
    }
}

/// What a chain starts with besides its users' balances of its own asset.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Contracts {
    /// Balances of the partner's asset.
    pub bridged: BTreeMap<UserId, u64>,
    /// What the swap pool has of assets A and B. Without both there is no pool.
    pub reserves: [u64; 2],
    /// What the lending market can lend, in the partner's asset.
    pub cash: u64,
    /// Price of the collateral, see [`PRICE_SCALE`].
    pub price: u64,
    /// Who may change the price.
    pub oracle: Option<UserId>,
    /// Who may withdraw the fees. Without one, they stay where they are.
    pub treasurer: Option<UserId>,
    /// Least that a program has to bid for each slot it uses on this chain. A merge may have to bid more
    /// while many wait, see [`demand`](crate::demand).
    pub min_bid: u64,
    /// Least fee for a payment.
    pub min_fee: u64,
    /// What a payer owes on top for every user whose key the chain has not seen, because it keeps the
    /// key forever. That is the payer of a payment, or everyone who signs a program.
    pub key_fee: u64,
    /// What a merge pays for each unit of gas that its calls ask for, whichever chain they are on, because both
    /// chains run all of them.
    pub merge_gas_price: u64,
    /// Keeps everything in an EVM with these rules, see [`evm`](crate::evm).
    pub evm: Option<Rules>,
}

/// The state of both chains before their first block, or `None` if there is more than `u64::MAX`
/// of an asset, or if two users have the same address in an EVM.
#[cfg(feature = "node")]
pub fn genesis(
    accounts: &[BTreeMap<UserId, u64>; 2],
    contracts: &[Contracts; 2],
) -> Option<[crate::state::State; 2]> {
    fn sum(mut amounts: impl Iterator<Item = u64>) -> Option<u64> {
        amounts.try_fold(0u64, |total, amount| total.checked_add(amount))
    }
    let mut states = Vec::new();
    for chain in [Asset::A, Asset::B] {
        let (own, partner) = (&contracts[chain as usize], &contracts[chain.other() as usize]);
        let held = [partner.reserves[chain as usize], partner.cash];
        let abroad = sum(partner.bridged.values().copied().chain(held))?;
        let here = [abroad, own.reserves[chain as usize]];
        sum(accounts[chain as usize].values().copied().chain(here))?;
        let bridged = own.bridged.iter().map(|(user, x)| (Slot::Bridged(*user), *x));
        let mut state = crate::state::State::new(BTreeMap::new());
        state.evm = own.evm.map(|rules| crate::evm::Evm::new(chain, rules));
        let native = accounts[chain as usize].iter().map(|(user, x)| (Slot::Native(*user), *x));
        let users: Vec<_> = native.chain(bridged).collect();
        state.fits(users.iter().map(|(slot, _)| slot)).then_some(())?;
        state.claim(users.iter().filter_map(|(slot, _)| slot.user().copied()));
        state.set(users);
        state.set(
            [
                (Slot::Reserve(Asset::A), own.reserves[0]),
                (Slot::Reserve(Asset::B), own.reserves[1]),
                (Slot::Cash, own.cash),
                (Slot::Price, own.price),
                (Slot::Abroad, abroad),
            ]
            .into_iter()
            .filter(|(_, amount)| *amount > 0),
        );
        state.oracle = own.oracle;
        state.treasurer = own.treasurer;
        state.min_bid = own.min_bid;
        state.min_fee = own.min_fee;
        state.key_fee = own.key_fee;
        state.merge_gas_price = own.merge_gas_price;
        states.push(state);
    }
    states.try_into().ok()
}

/// What a swap pool pays for `amount`, keeping the product of its reserves from shrinking.
pub fn swap_output(pays: u64, gets: u64, amount: u64) -> Option<u64> {
    // An empty side would sell everything on the other side for any price.
    (pays > 0 && gets > 0).then_some(())?;
    let (pays, gets) = (u128::from(pays), u128::from(gets));
    let amount = u128::from(amount) * u128::from(1000 - SWAP_FEE);
    let output = gets.checked_mul(amount)?.checked_div(pays * 1000 + amount)?;
    u64::try_from(output).ok()
}

/// Whether `debt` is at most this percentage of what the collateral is worth.
fn covered(collateral: u64, price: u64, debt: u64, percent: u64) -> Option<bool> {
    let limit = (u128::from(collateral) * u128::from(price)).checked_mul(percent.into())?;
    Some(u128::from(debt) * u128::from(100 * PRICE_SCALE) <= limit)
}

/// Whether the collateral is worth no more than what repaying this much debt earns.
fn earned(collateral: u64, price: u64, repaid: u64) -> Option<bool> {
    let value = (u128::from(collateral) * u128::from(price)).checked_mul(100)?;
    Some(value <= u128::from(repaid) * u128::from(REWARD_PERCENT * PRICE_SCALE))
}

/// A program that is running. Every method returns `None` if the step fails.
struct Run {
    view: View,
    /// Flash loans: the chain, who got them, and how much.
    owed: Vec<(Asset, UserId, u64)>,
    /// What [`TRANSIT`] had before, and has to have at the end.
    passing: View,
}

impl Run {
    fn get(&self, chain: Asset, slot: Slot) -> Option<u64> {
        self.view.get(&(chain, slot)).copied()
    }

    fn take(&mut self, chain: Asset, slot: Slot, amount: u64) -> Option<()> {
        let value = self.view.get_mut(&(chain, slot))?;
        *value = value.checked_sub(amount)?;
        Some(())
    }

    /// How much to take from there, see [`ALL`].
    fn amount(&self, chain: Asset, slot: &Slot, amount: u64) -> Option<u64> {
        match self.passing.get(&(chain, slot.clone())) {
            Some(before) if amount == ALL => self.get(chain, slot.clone())?.checked_sub(*before),
            _ => Some(amount),
        }
    }

    fn put(&mut self, chain: Asset, slot: Slot, amount: u64) -> Option<()> {
        let value = self.view.get_mut(&(chain, slot))?;
        *value = value.checked_add(amount)?;
        Some(())
    }

    /// Runs a step, and returns its result, see [`Fill`].
    fn step(&mut self, op: &Op) -> Option<u64> {
        match op {
            Op::Move { chain, asset, from, to, amount } => {
                let from = Slot::balance(*chain, *asset, from);
                let amount = self.amount(*chain, &from, *amount)?;
                self.take(*chain, from, amount)?;
                self.put(*chain, Slot::balance(*chain, *asset, to), amount)?;
                Some(amount)
            }
            Op::Require { chain, asset, account, at_least } => {
                let balance = self.get(*chain, Slot::balance(*chain, *asset, account))?;
                (balance >= *at_least).then_some(balance)
            }
            Op::Cross { asset, to, from, payee, amount } => {
                let source = to.other();
                let from = Slot::balance(source, *asset, from);
                let amount = self.amount(source, &from, *amount)?;
                self.take(source, from, amount)?;
                if source == *asset {
                    self.put(source, Slot::Abroad, amount)?;
                } else {
                    self.take(*to, Slot::Abroad, amount)?;
                }
                self.put(*to, Slot::balance(*to, *asset, payee), amount)?;
                Some(amount)
            }
            Op::Swap { chain, account, pays, amount, at_least } => {
                let gets = pays.other();
                let reserves = [*pays, gets].map(|asset| self.get(*chain, Slot::Reserve(asset)));
                let from = Slot::balance(*chain, *pays, account);
                let amount = self.amount(*chain, &from, *amount)?;
                let output = swap_output(reserves[0]?, reserves[1]?, amount)?;
                (output >= *at_least).then_some(())?;
                self.take(*chain, from, amount)?;
                self.put(*chain, Slot::Reserve(*pays), amount)?;
                self.take(*chain, Slot::Reserve(gets), output)?;
                self.put(*chain, Slot::balance(*chain, gets, account), output)?;
                Some(output)
            }
            Op::Flash { chain, account, amount } => {
                self.take(*chain, Slot::Cash, *amount)?;
                self.put(*chain, Slot::Bridged(*account), *amount)?;
                self.owed.push((*chain, *account, *amount));
                Some(*amount)
            }
            Op::Borrow { chain, account, amount, collateral } => {
                self.take(*chain, Slot::Native(*account), *collateral)?;
                self.put(*chain, Slot::Collateral(*account), *collateral)?;
                self.take(*chain, Slot::Cash, *amount)?;
                self.put(*chain, Slot::Bridged(*account), *amount)?;
                self.put(*chain, Slot::Debt(*account), *amount)?;
                self.healthy(*chain, account, BORROW_PERCENT)?.then_some(*amount)
            }
            Op::Repay { chain, account, amount, collateral } => {
                self.take(*chain, Slot::Bridged(*account), *amount)?;
                self.put(*chain, Slot::Cash, *amount)?;
                self.take(*chain, Slot::Debt(*account), *amount)?;
                self.take(*chain, Slot::Collateral(*account), *collateral)?;
                self.put(*chain, Slot::Native(*account), *collateral)?;
                // Anyone may pay back at any time, but not take out what secures the rest.
                let safe = *collateral == 0 || self.healthy(*chain, account, BORROW_PERCENT)?;
                safe.then_some(*amount)
            }
            Op::Liquidate { chain, borrower, account, repay, seize } => {
                let price = self.get(*chain, Slot::Price)?;
                let healthy = self.healthy(*chain, borrower, LIQUIDATION_PERCENT)?;
                (price > 0 && !healthy && earned(*seize, price, *repay)?).then_some(())?;
                self.take(*chain, Slot::Bridged(*account), *repay)?;
                self.put(*chain, Slot::Cash, *repay)?;
                self.take(*chain, Slot::Debt(*borrower), *repay)?;
                self.take(*chain, Slot::Collateral(*borrower), *seize)?;
                self.put(*chain, Slot::Native(*account), *seize)?;
                Some(*seize)
            }
            Op::SetPrice { chain, price, .. } => {
                *self.view.get_mut(&(*chain, Slot::Price))? = *price;
                Some(*price)
            }
            Op::Withdraw { chain, treasurer, amount } => {
                self.take(*chain, Slot::Fees, *amount)?;
                self.put(*chain, Slot::Native(*treasurer), *amount)?;
                Some(*amount)
            }
            // The first only works by itself, see `State::call`. The other needs more than numbers.
            Op::Evm { .. } | Op::Call { .. } => None,
        }
    }

    /// Returns what was borrowed, and checks that nothing is left on its way.
    fn finish(mut self) -> Option<View> {
        for (chain, account, amount) in std::mem::take(&mut self.owed) {
            self.take(chain, Slot::Bridged(account), amount)?;
            self.put(chain, Slot::Cash, amount)?;
        }
        let same = self.passing.iter().all(|(key, number)| self.view.get(key) == Some(number));
        same.then_some(self.view)
    }

    fn healthy(&self, chain: Asset, user: &UserId, percent: u64) -> Option<bool> {
        let collateral = self.get(chain, Slot::Collateral(*user))?;
        let debt = self.get(chain, Slot::Debt(*user))?;
        covered(collateral, self.get(chain, Slot::Price)?, debt, percent)
    }
}

/// Runs a program over the slots it touches, and returns their new values. It fails if a step does, if a flash
/// loan cannot be returned at the end, or if something is left with [`TRANSIT`] or missing there. Without
/// `calls`, no step can call a contract. Also returns the results of all steps.
pub(crate) fn execute(
    ops: &[Op],
    fills: &[Fill],
    view: View,
    mut calls: Option<&mut Calls<'_>>,
) -> Result<(View, Vec<Bytes>), Failure> {
    let transit = view.iter().filter(|((_, slot), _)| slot.user() == Some(&TRANSIT));
    let passing = transit.map(|(key, number)| (key.clone(), *number)).collect();
    let mut run = Run { view, owed: Vec::new(), passing };
    let mut results: Vec<Bytes> = Vec::with_capacity(ops.len());
    for (step, op) in ops.iter().enumerate() {
        let mut op = Cow::Borrowed(op);
        let mut fills = fills.iter().filter(|fill| usize::from(fill.step) == step);
        let done = fills
            .try_for_each(|fill| {
                let start = usize::from(fill.word) * 32;
                let result = results.get(usize::from(fill.from));
                let word = result.and_then(|result| result.get(start..start + 32));
                let word = word.ok_or(Why::Result)?.try_into().expect("32 bytes");
                op.to_mut().fill(fill.part, word).ok_or(Why::Result)
            })
            .and_then(|()| match (&*op, &mut calls) {
                (Op::Call { .. }, Some(calls)) => calls.call(&op, step, &mut run.view),
                _ => {
                    let number = run.step(&op).ok_or(Why::Refused)?;
                    Ok([[0; 24].as_slice(), &number.to_be_bytes()].concat().into())
                }
            });
        results.push(done.map_err(|why| Failure { step, why })?);
    }
    let view = run.finish().ok_or(Failure { step: ops.len(), why: Why::Refused })?;
    Ok((view, results))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        state::{KEEP_SPENT, Refusal, State},
        tx::{Fee, Keys, MAX_EXPIRY, Request, Transfer, User as _},
    };
    use chimera_lane::keys::PrivateKey;
    use commonware_codec::{Decode as _, Encode as _};
    use commonware_cryptography::Signer as _;
    use rand::{RngExt as _, SeedableRng as _, rngs::StdRng};

    const CHAINS: [Asset; 2] = [Asset::A, Asset::B];
    const FREE: Rules = Rules { gas_price: 0, chain_id: 1, wallets: false };

    fn key(seed: u64) -> PrivateKey {
        PrivateKey::from_seed(seed)
    }

    fn user(seed: u64) -> UserId {
        key(seed).id()
    }

    /// User 1 has 100 A. Chain A lends B, and chain B has a swap pool. User 9 is the oracle.
    fn start() -> [State; 2] {
        let lending = Contracts {
            cash: 1000,
            price: 1_100_000,
            oracle: Some(user(9)),
            ..Contracts::default()
        };
        let pool = Contracts { reserves: [100_000, 84_400], ..Contracts::default() };
        genesis(&[[(user(1), 100)].into(), BTreeMap::new()], &[lending, pool]).unwrap()
    }

    /// Runs a program over both chains at once.
    fn run(states: &mut [State; 2], ops: &[Op]) -> bool {
        let request = Request {
            ops: ops.to_vec(),
            nonce: 0,
            fee: None,
            expires: MAX_EXPIRY,
            asked: Vec::new(),
            list: Default::default(),
            fills: Vec::new(),
            signatures: Vec::new(),
        };
        let view = request.footprint().into_iter().map(|key| {
            let value = states[key.0 as usize].get(&key.1);
            (key, value)
        });
        let Ok((view, _)) = execute(ops, &[], view.collect(), None) else { return false };
        for ((chain, slot), value) in view {
            states[chain as usize].set([(slot, value)]);
        }
        true
    }

    fn borrow(amount: u64, collateral: u64) -> Op {
        Op::Borrow { chain: Asset::A, account: user(1), amount, collateral }
    }

    fn repay(amount: u64, collateral: u64) -> Op {
        Op::Repay { chain: Asset::A, account: user(1), amount, collateral }
    }

    fn price(price: u64) -> Op {
        Op::SetPrice { chain: Asset::A, oracle: user(9), price }
    }

    /// User 2 has nothing, and signs alone.
    fn liquidation(repay: u64, seize: u64, output: u64) -> Vec<Op> {
        let (a, b, account) = (Asset::A, Asset::B, user(2));
        let cross = |asset, to: Asset, amount| {
            let (from, payee) = (user(2), user(2));
            Op::Cross { asset, to, from, payee, amount }
        };
        vec![
            Op::Flash { chain: a, account, amount: repay },
            Op::Liquidate { chain: a, borrower: user(1), account, repay, seize },
            cross(a, b, seize),
            Op::Swap { chain: b, account, pays: a, amount: seize, at_least: output },
            cross(b, a, output),
            Op::Require { chain: a, asset: b, account, at_least: repay + 3 },
        ]
    }

    /// Total supply of each asset, after checking that every unit abroad exists exactly once.
    fn supply(states: &[State; 2]) -> [u128; 2] {
        CHAINS.map(|asset| {
            let (home, other) = (&states[asset as usize], &states[asset.other() as usize]);
            let abroad = u128::from(home.get(&Slot::Abroad));
            assert_eq!(other.holdings(asset.other(), asset), abroad);
            home.holdings(asset, asset) + abroad
        })
    }

    #[test]
    fn a_liquidation_needs_no_capital_and_no_borrower() {
        let mut states = start();
        let before = supply(&states);
        assert!(run(&mut states, &[borrow(80, 100)]));
        let healthy = states.clone();
        assert!(!run(&mut states, &liquidation(80, 100, 84)), "the loan is healthy");
        assert!(run(&mut states, &[price(840_000)]));
        let unhealthy = states.clone();
        assert!(!run(&mut states, &liquidation(79, 100, 84)), "takes over 5% extra");
        assert!(!run(&mut states, &liquidation(80, 100, 85)), "the pool pays only 84");
        let too_much = liquidation(80, 100, 82);
        assert!(!run(&mut states, &too_much), "82 is not enough profit");
        assert_eq!(states, unhealthy, "a program that fails changes nothing");

        let ops = liquidation(80, 100, 84);
        let request = Request::sign(ops.clone(), 0, MAX_EXPIRY, &[&key(2)]);
        assert!(request.verify(), "only the liquidator signs");
        assert!(run(&mut states, &ops));
        let [a, b] = &states;
        assert_eq!(a.get(&Slot::Bridged(user(2))), 4, "the profit");
        assert_eq!(a.get(&Slot::Cash), 1000);
        assert_eq!(a.get(&Slot::Debt(user(1))) + a.get(&Slot::Collateral(user(1))), 0);
        assert_eq!(a.get(&Slot::Bridged(user(1))), 80, "the borrower keeps the loan");
        assert_eq!(b.get(&Slot::Reserve(Asset::A)), 100_100);
        assert_eq!(b.get(&Slot::Reserve(Asset::B)), 84_400 - 84);
        assert_eq!(supply(&states), before);
        assert_ne!(healthy, states);
    }

    #[test]
    fn only_unhealthy_loans_can_be_liquidated() {
        let mut states = start();
        states[0].balances.insert(Slot::Bridged(user(2)), 80);
        assert!(run(&mut states, &[borrow(80, 100)]));
        // Repays the whole loan and takes less than it is worth.
        let (chain, borrower, account) = (Asset::A, user(1), user(2));
        let ops = [Op::Liquidate { chain, borrower, account, repay: 80, seize: 1 }];
        assert!(run(&mut states, &[price(1_000_000)]));
        assert!(!run(&mut states, &ops), "the debt is exactly 80% of the value");
        assert!(run(&mut states, &[price(999_999)]));
        assert!(run(&mut states, &ops));
        assert_eq!(states[0].get(&Slot::Collateral(user(1))), 99, "the rest stays the borrower's");
    }

    #[test]
    fn loans_stay_covered() {
        let mut states = start();
        assert!(!run(&mut states, &[borrow(83, 100)]), "over 75% of 110");
        assert!(run(&mut states, &[borrow(82, 100)]));
        assert!(!run(&mut states, &[repay(1, 100)]), "takes out what secures the rest");
        assert!(!run(&mut states, &[repay(83, 0)]), "more than the debt");
        assert!(run(&mut states, &[price(500_000)]));
        assert!(run(&mut states, &[repay(40, 0)]), "paying back is always possible");
        assert!(!run(&mut states, &[repay(1, 1)]), "still not covered");
        assert!(run(&mut states, &[repay(42, 100)]));
        assert_eq!(states[0].balance(&user(1)), 100);
        assert_eq!(states[0].get(&Slot::Cash), 1000);
        // Without a price, nothing can be borrowed or seized.
        assert!(run(&mut states, &[price(0)]));
        assert!(!run(&mut states, &[borrow(1, 100)]));
    }

    #[test]
    fn flash_loans_are_returned_or_nothing_happens() {
        let mut states = start();
        let flash = |amount| Op::Flash { chain: Asset::A, account: user(2), amount };
        let pay =
            Op::Move { chain: Asset::A, asset: Asset::B, from: user(2), to: user(1), amount: 1 };
        let before = states.clone();
        assert!(!run(&mut states, &[flash(5), pay]));
        assert!(!run(&mut states, &[flash(1001)]));
        assert_eq!(states, before);
        assert!(run(&mut states, &[flash(600), flash(400)]));
        assert_eq!(supply(&states), supply(&before));
        assert_eq!(states[0].get(&Slot::Cash), 1000);
    }

    #[test]
    fn swaps_never_shrink_the_product() {
        assert_eq!(swap_output(100_000, 84_400, 100), Some(84));
        assert_eq!(swap_output(0, 100, 5), None, "no pool");
        assert_eq!(swap_output(100, 0, 5), None, "no pool");
        assert!(swap_output(u64::MAX, u64::MAX, u64::MAX).is_none_or(|x| x < u64::MAX));
        let mut r = StdRng::seed_from_u64(1);
        for _ in 0..10_000 {
            let [pays, gets, amount] =
                [0; 3].map(|_| r.random_range(1..u64::MAX) >> r.random_range(1..64));
            let (pays, gets) = (pays.max(1), gets.max(1));
            let Some(output) = swap_output(pays, gets, amount) else { continue };
            assert!(output < gets);
            let product = |x: u64, y: u64| u128::from(x) * u128::from(y);
            assert!(product(pays + amount, gets - output) >= product(pays, gets));
        }
    }

    /// Whatever users do, no unit of an asset appears or disappears.
    #[test]
    fn random_programs_conserve_assets() {
        let mut worked = [0; 10];
        for seed in 0..200 {
            let mut r = StdRng::seed_from_u64(seed);
            // With and without an EVM on each chain.
            let contracts = [seed & 1, seed & 2].map(|evm| Contracts {
                bridged: (1..4).map(|i| (user(i), r.random_range(0..200))).collect(),
                reserves: [r.random_range(0..500), r.random_range(0..500)],
                cash: r.random_range(0..500),
                price: r.random_range(0..3_000_000),
                oracle: Some(user(9)),
                treasurer: Some(user(8)),
                min_bid: 0,
                min_fee: 0,
                key_fee: 0,
                merge_gas_price: 0,
                evm: (evm > 0).then_some(FREE),
            });
            let accounts =
                [(); 2].map(|()| (1..4).map(|i| (user(i), r.random_range(0..200))).collect());
            let mut states = genesis(&accounts, &contracts).unwrap();
            for state in &mut states {
                state.set([(Slot::Fees, 500), (Slot::Native(user(8)), 0)]);
            }
            let before = supply(&states);
            for _ in 0..100 {
                let mut kinds = Vec::new();
                let ops: Vec<Op> = (0..r.random_range(1..4))
                    .map(|_| {
                        let mut pick = || user(r.random_range(1..4));
                        let (from, to) = (pick(), pick());
                        let mut asset = || CHAINS[r.random_range(0..2)];
                        let (chain, asset) = (asset(), asset());
                        let amount = r.random_range(0..60);
                        let other = r.random_range(0..60);
                        let account = from;
                        let kind = r.random_range(0..10);
                        kinds.push(kind);
                        match kind {
                            0 => Op::Move { chain, asset, from, to, amount },
                            1 => Op::Require { chain, asset, account, at_least: other },
                            2 => Op::Cross { asset, to: chain, from, payee: to, amount },
                            3 => Op::Swap { chain, account, pays: asset, amount, at_least: 0 },
                            4 => Op::Flash { chain, account, amount },
                            5 => Op::Borrow { chain, account, amount, collateral: other },
                            6 => Op::Repay { chain, account, amount, collateral: other / 4 },
                            7 => {
                                let (repay, seize) = (amount, other / 2);
                                Op::Liquidate { chain, borrower: to, account, repay, seize }
                            }
                            8 => Op::SetPrice { chain, oracle: user(9), price: amount * 50_000 },
                            _ => Op::Withdraw { chain, treasurer: user(8), amount },
                        }
                    })
                    .collect();
                if run(&mut states, &ops) {
                    kinds.into_iter().for_each(|kind| worked[kind] += 1);
                }
                assert_eq!(supply(&states), before, "seed {seed}: {ops:?}");
            }
        }
        assert!(worked.iter().all(|n| *n >= 30), "steps that worked: {worked:?}");
    }

    /// Chain B lies about what it holds, and claims to have more of asset A than ever went there.
    #[test]
    fn a_captured_partner_cannot_return_more_than_it_got() {
        let mut states = start();
        states[1].balances.insert(Slot::Native(user(2)), u64::MAX);
        states[1].balances.insert(Slot::Bridged(user(2)), u64::MAX);
        let back = |amount| Op::Cross {
            asset: Asset::A,
            to: Asset::A,
            from: user(2),
            payee: user(2),
            amount,
        };
        let abroad = states[0].get(&Slot::Abroad);
        assert_eq!(abroad, 100_000);
        assert!(!run(&mut states, &[back(abroad + 1)]));
        assert!(run(&mut states, &[back(abroad)]));
        assert!(!run(&mut states, &[back(1)]));
    }

    #[test]
    fn one_chain_runs_its_own_programs() {
        let [mut state, _] = start();
        let sign = |ops: Vec<Op>, nonce, seed| Request::sign(ops, nonce, MAX_EXPIRY, &[&key(seed)]);
        let loan = sign(vec![borrow(80, 100)], 0, 1);
        assert_eq!(loan.local(), Some(Asset::A));
        assert!(!loan.verify(), "nothing to merge");
        assert!(!state.call(Asset::B, &loan), "another chain's program");
        let mut forged = loan.clone();
        forged.signatures = sign(vec![borrow(1, 100)], 0, 1).signatures;
        assert!(!state.call(Asset::A, &forged));
        assert!(state.call(Asset::A, &loan));
        assert_eq!(state.preview(Asset::A, &loan), Err(Refusal::Repeated));
        assert!(!state.call(Asset::A, &loan));

        // Only the chain's own oracle sets prices, and never in a merged block.
        let imposter = Op::SetPrice { chain: Asset::A, oracle: user(1), price: 1 };
        assert!(!state.call(Asset::A, &sign(vec![imposter.clone()], 0, 1)));
        let both = Request::sign(vec![price(1), imposter], 0, MAX_EXPIRY, &[&key(1), &key(9)]);
        assert!(!state.call(Asset::A, &both));
        assert!(state.call(Asset::A, &sign(vec![price(840_000)], 0, 9)));
        assert_eq!(state.get(&Slot::Price), 840_000);
        // Naming the oracle is not enough, even if someone else signs and pays.
        let fee = Some(Fee { payer: user(1), bid_a: 0, bid_b: 0 });
        let mut forged =
            Request::sign_paid(vec![price(1)], 1, fee, MAX_EXPIRY, &[&key(1), &key(9)]);
        let oracle = forged.owners().iter().position(|owner| *owner == user(9)).unwrap();
        forged.signatures.remove(oracle);
        assert!(!state.call(Asset::A, &forged));
        let mut ops = liquidation(80, 100, 84);
        ops.insert(0, price(1));
        assert!(!Request::sign(ops, 0, MAX_EXPIRY, &[&key(2), &key(9)]).verify());

        // A merge holds the loan, the market and its price until it is settled.
        let merge = sign(liquidation(80, 100, 84), 0, 2);
        assert!(state.join(Asset::A, vec![merge]).is_some());
        assert_eq!(state.preview(Asset::A, &sign(vec![price(5)], 1, 9)), Err(Refusal::Locked),);
        let another = sign(liquidation(80, 100, 84), 1, 2);
        assert!(state.join(Asset::A, vec![another]).is_none(), "one join at a time");

        let copy = State::decode_cfg(state.encode(), &()).unwrap();
        assert_eq!(copy, state);
    }

    #[test]
    fn only_the_treasurer_withdraws_fees() {
        let accounts = [[(user(1), 100), (user(8), 5)].into(), [(user(8), 5)].into()];
        let paid = Contracts { min_bid: 1, ..Contracts::default() };
        let held = Contracts { treasurer: Some(user(8)), ..paid.clone() };
        let [mut state, mut other] = genesis(&accounts, &[held, paid]).unwrap();
        state.balances.insert(Slot::Fees, 30);
        other.balances.insert(Slot::Fees, 30);
        let mut nonce = 0;
        let mut withdraw = |chain, seed, amount, bid| {
            nonce += 1;
            let ops = vec![Op::Withdraw { chain, treasurer: user(seed), amount }];
            let fee = Some(Fee { payer: user(seed), bid_a: bid, bid_b: bid });
            Request::sign_paid(ops, nonce, fee, MAX_EXPIRY, &[&key(seed)])
        };
        let before = state.clone();
        assert!(!state.call(Asset::A, &withdraw(Asset::A, 1, 1, 1)), "someone else");
        assert!(!state.call(Asset::A, &withdraw(Asset::A, 8, 33, 1)), "more than there is");
        assert!(!state.call(Asset::A, &withdraw(Asset::A, 8, 1, 0)), "does not pay");
        assert!(!other.call(Asset::B, &withdraw(Asset::B, 8, 1, 1)), "chain B has no treasurer");
        let mut forged = withdraw(Asset::A, 8, 1, 1);
        forged.signatures[0].signature = key(1).sign(b"other", b"message");
        assert!(!state.call(Asset::A, &forged));
        assert_eq!(state, before);

        // The program pays 2 itself, which it can take out again at once.
        let all = withdraw(Asset::A, 8, 32, 1);
        assert!(state.call(Asset::A, &all));
        assert_eq!((state.get(&Slot::Fees), state.balance(&user(8))), (0, 5 - 2 + 32));
        assert_eq!(state.holdings(Asset::A, Asset::A), before.holdings(Asset::A, Asset::A));
        assert!(!state.call(Asset::A, &all), "only once");

        // Never in a merged block, where it would lock the fees.
        let step = |chain| Op::Withdraw { chain, treasurer: user(8), amount: 0 };
        let balance = |chain| Op::Require { chain, asset: chain, account: user(8), at_least: 0 };
        let both = vec![step(Asset::A), balance(Asset::B)];
        assert!(!Request::sign(both, 0, MAX_EXPIRY, &[&key(8)]).verify());
        let both = vec![balance(Asset::A), balance(Asset::B)];
        assert!(Request::sign(both, 0, MAX_EXPIRY, &[&key(8)]).verify());

        let copy = State::decode_cfg(state.encode(), &()).unwrap();
        assert_eq!(copy, state);
    }

    #[test]
    fn payments_cost_a_fee() {
        let accounts = [[(user(1), 100), (user(2), u64::MAX - 100)].into(), BTreeMap::new()];
        let charges = Contracts { min_fee: 2, ..Contracts::default() };
        let [start, _] = genesis(&accounts, &[charges, Contracts::default()]).unwrap();
        let mut state = start.clone();
        let mut pay = |to, amount, fee, nonce| {
            let t = Transfer::sign_known(&key(1), Asset::A, &user(to), amount, fee, nonce, false);
            state.transfer(Asset::A, &t).then(|| {
                let supply = state.holdings(Asset::A, Asset::A);
                assert_eq!(supply, start.holdings(Asset::A, Asset::A));
                (state.balance(&user(1)), state.balance(&user(to)), state.get(&Slot::Fees))
            })
        };
        assert_eq!(pay(3, 10, 1, 0), None, "too little");
        assert_eq!(pay(3, 99, 2, 0), None, "more than there is");
        assert_eq!(pay(3, u64::MAX, 2, 0), None);
        assert_eq!(pay(3, 10, 2, 0), Some((88, 10, 2)));
        assert_eq!(pay(3, 0, 5, 1), Some((83, 10, 7)), "pays all that was offered");
        assert_eq!(pay(1, 81, 2, 2), Some((81, 81, 9)), "to oneself");
        assert_eq!(pay(1, 80, 2, 3), None, "needs the amount and the fee");
        assert_eq!(pay(3, 79, 2, 3), Some((0, 89, 11)));
        // Nobody else can change the fee.
        let mut raised = Transfer::sign_known(&key(1), Asset::A, &user(3), 1, 2, 0, false);
        raised.fee = 50;
        assert!(!start.clone().transfer(Asset::A, &raised));
    }

    #[test]
    fn new_keys_cost_extra() {
        let accounts = [[(user(1), 100), (user(2), 100)].into(), BTreeMap::new()];
        let charges = Contracts { min_bid: 1, min_fee: 1, key_fee: 20, ..Contracts::default() };
        let [start, _] = genesis(&accounts, &[charges, Contracts::default()]).unwrap();
        let numbers = |s: &State| (s.balance(&user(1)), s.balance(&user(2)), s.get(&Slot::Fees));
        let pay = |state: &mut State, amount, nonce, known| {
            let t = Transfer::sign_known(&key(1), Asset::A, &user(2), amount, 1, nonce, known);
            state.transfer(Asset::A, &t)
        };
        let mut state = start.clone();
        assert!(!pay(&mut state, 80, 0, false), "not enough for the key");
        assert!(pay(&mut state, 10, 0, false));
        assert_eq!(numbers(&state), (69, 110, 21), "getting money needs no key");
        assert!(pay(&mut state, 10, 1, false), "sends the key again");
        assert!(pay(&mut state, 10, 2, true));
        assert_eq!(numbers(&state), (47, 130, 23), "only once");

        // The payer of a program pays for all who sign it, here user 2 and user 4 with one slot each.
        let step = |seed| Op::Require {
            chain: Asset::A,
            asset: Asset::A,
            account: user(seed),
            at_least: 0,
        };
        let program = |payer: u64, nonce| {
            let fee = Some(Fee { payer: user(payer), bid_a: 1, bid_b: 0 });
            let keys = [&key(1), &key(2), &key(4)];
            Request::sign_paid(vec![step(2), step(4)], nonce, fee, MAX_EXPIRY, &keys)
        };
        assert_eq!(state.price(Asset::A, &program(1, 0)), Some(2 + 40));
        assert_eq!(start.price(Asset::A, &program(1, 0)), Some(2 + 60));
        let mut called = state.clone();
        assert!(called.call(Asset::A, &program(1, 0)));
        assert_eq!(numbers(&called), (47 - 42, 130, 23 + 42));
        assert!(called.keys().contains(&user(4)));
        assert!(called.call(Asset::A, &program(1, 1)));
        assert_eq!(numbers(&called), (47 - 44, 130, 23 + 44));

        // The same when a chain joins. The second program of the batch needs no new keys.
        let both = |nonce| {
            let there =
                Op::Require { chain: Asset::B, asset: Asset::B, account: user(4), at_least: 0 };
            let fee = Some(Fee { payer: user(1), bid_a: 1, bid_b: 0 });
            Request::sign_paid(
                vec![step(2), there],
                nonce,
                fee,
                MAX_EXPIRY,
                &[&key(1), &key(2), &key(4)],
            )
        };
        let mut batch = vec![both(0), both(1)];
        batch.sort_by_key(Request::rank);
        assert!(state.join(Asset::A, batch).is_some());
        assert_eq!(numbers(&state), (47 - 40 - 2, 130, 23 + 42));

        // Without a fee nobody pays, so there can be no new keys.
        let mut free = start.clone();
        free.min_bid = 0;
        let unpaid = Request::sign(vec![step(2)], 0, MAX_EXPIRY, &[&key(2)]);
        assert!(!free.call(Asset::A, &unpaid));
        free.key_fee = 0;
        assert!(free.call(Asset::A, &unpaid));
        // For two new keys, this would wrap around to nothing.
        free.key_fee = 1 << 63;
        assert_eq!(free.price(Asset::A, &program(1, 0)), None);
    }

    #[test]
    fn expired_programs_do_not_run() {
        let accounts = [[(user(1), 100), (user(2), 100)].into(), BTreeMap::new()];
        let charges = Contracts { min_bid: 1, ..Contracts::default() };
        let [mut start, _] = genesis(&accounts, &[charges, Contracts::default()]).unwrap();
        let sign = |chain, expires| {
            let step = |chain, account| Op::Require { chain, asset: chain, account, at_least: 0 };
            let ops = vec![step(Asset::A, user(2)), step(chain, user(2))];
            let fee = Some(Fee { payer: user(1), bid_a: 1, bid_b: 0 });
            Request::sign_known(ops, 0, fee, expires, &[&key(1), &key(2)], |_| false)
        };
        assert!(start.begin(Asset::A, 1000));
        assert!(!start.clone().begin(Asset::A, 999), "time does not go back");
        let latest = 1000 + MAX_EXPIRY;
        let times = [
            (1000, None),
            (999, Some(Refusal::Expired)),
            (latest, None),
            (latest + 1, Some(Refusal::Early)),
            (u64::MAX, Some(Refusal::Early)),
        ];
        for (expires, refusal) in times {
            let (call, merge) = (sign(Asset::A, expires), sign(Asset::B, expires));
            assert_eq!(start.preview(Asset::A, &call).err(), refusal);
            let runs = refusal.is_none();
            assert_eq!(start.clone().call(Asset::A, &call), runs);
            assert_eq!(start.ready(Asset::A, &merge), runs);
            assert_eq!(start.clone().join(Asset::A, vec![merge]).is_some(), runs);
        }

        // Nobody can change when it expires.
        let mut later = sign(Asset::B, 999);
        later.expires = 2000;
        assert!(start.clone().join(Asset::A, vec![later]).is_none());

        // A chain keeps the tries of an open join, and then forgets those that are over.
        let merge = sign(Asset::B, 1500);
        assert!(start.join(Asset::A, vec![merge.clone()]).is_some());
        assert!(start.begin(Asset::A, 1501));
        assert!(start.tries.contains_key(&merge.id()));
        start.closed[0] = 1;
        assert!(start.begin(Asset::A, 1501));
        assert!(start.tries.is_empty() && !start.ready(Asset::A, &merge));
    }

    #[test]
    fn finished_programs_are_forgotten_after_they_expire() {
        let accounts = [[(user(1), 100), (user(2), 100)].into(), BTreeMap::new()];
        let [mut state, _] = genesis(&accounts, &Default::default()).unwrap();
        let sign = |expires| {
            let ops = vec![Op::Require {
                chain: Asset::A,
                asset: Asset::A,
                account: user(2),
                at_least: 0,
            }];
            Request::sign_known(ops, 0, None, expires, &[&key(2)], |_| false)
        };
        let [later, brief] = [1001, 1000].map(sign);
        assert!(state.begin(Asset::A, 1000));
        assert!(state.call(Asset::A, &later) && state.call(Asset::A, &brief));

        // Its owner can still ask for a while.
        assert!(state.begin(Asset::A, 1000 + KEEP_SPENT));
        assert_eq!(state.preview(Asset::A, &brief), Err(Refusal::Repeated));
        assert!(state.begin(Asset::A, 1001 + KEEP_SPENT));
        assert!(!state.done(&brief.id()) && state.done(&later.id()));
        assert_eq!(state.preview(Asset::A, &brief), Err(Refusal::Expired));
        assert!(!state.call(Asset::A, &brief) && !state.call(Asset::A, &later));
    }

    #[test]
    fn known_keys_can_be_left_out() {
        let accounts = [[(user(1), 100), (user(2), 100)].into(), [(user(1), 100)].into()];
        let contracts = [Contracts::default(), Contracts::default()];
        let [mut a, mut b] = genesis(&accounts, &contracts).unwrap();
        let pay = |seed, nonce, known| {
            Transfer::sign_known(&key(seed), Asset::A, &user(3), 1, 0, nonce, known)
        };
        let before = a.clone();
        assert!(!a.transfer(Asset::A, &pay(1, 0, true)), "never seen");
        let mut forged = pay(1, 0, false);
        forged.witness.key = Some(key(2).public_key());
        assert!(!a.transfer(Asset::A, &forged), "someone else's key");
        let mut forged = pay(2, 0, false);
        forged.from = user(1);
        assert!(!a.transfer(Asset::A, &forged), "someone else's key and signature");
        assert_eq!(a, before, "rejected transactions teach nothing");

        assert!(a.transfer(Asset::A, &pay(1, 0, false)));
        assert_eq!(a.keys().get(&user(1)), Some(&key(1).public_key()));
        assert!(!a.keys().contains(&user(3)), "only got money");
        let (short, full) = (pay(1, 1, true), pay(1, 1, false));
        assert_eq!(full.encode_size() - short.encode_size(), 1952);
        // Nobody else can remove or add the key.
        for (mut changed, key) in [(full, None), (short.clone(), Some(key(1).public_key()))] {
            changed.witness.key = key;
            assert!(!a.transfer(Asset::A, &changed));
        }
        let mut forged = short.clone();
        forged.witness.signature = pay(2, 1, true).witness.signature;
        assert!(!a.transfer(Asset::A, &forged));
        assert!(a.transfer(Asset::A, &short));

        // Chain A knows user 1, and chain B nobody.
        let step =
            |chain, seed| Op::Require { chain, asset: chain, account: user(seed), at_least: 0 };
        let sign = |ops: &[Op], nonce, known: &[u64]| {
            let known: Vec<_> = known.iter().map(|seed| user(*seed)).collect();
            let keys = [&key(1), &key(2)];
            Request::sign_known(ops.to_vec(), nonce, None, MAX_EXPIRY, &keys, |user| {
                known.contains(user)
            })
        };
        let both = [step(Asset::A, 1), step(Asset::A, 2), step(Asset::B, 1)];
        assert!(a.clone().join(Asset::A, vec![sign(&both, 0, &[1, 2])]).is_none());
        let partly = sign(&both, 0, &[1]);
        assert!(!partly.verify());
        assert!(b.clone().join(Asset::B, vec![partly.clone()]).is_none());
        // The other chain cannot check user 1, but still checks user 2.
        let join = a.clone().join(Asset::A, vec![partly.clone()]).unwrap();
        assert!(join.verify(Asset::A));
        let mut bad = join.clone();
        let last = bad.programs[0].request.owners().iter().position(|u| *u == user(2)).unwrap();
        let other = sign(&both, 1, &[1]).signatures[last].clone();
        bad.programs[0].request.signatures[last] = other;
        assert!(!bad.verify(Asset::A));
        bad.programs[0].request.signatures.remove(last);
        assert!(!bad.verify(Asset::A));

        // Joins and programs of a single chain teach keys, too.
        assert!(a.join(Asset::A, vec![partly]).is_some());
        assert!(a.keys().contains(&user(2)));
        let alone = [step(Asset::B, 1)];
        assert!(!b.call(Asset::B, &sign(&alone, 0, &[1])));
        assert!(b.call(Asset::B, &sign(&alone, 0, &[])));
        assert!(b.call(Asset::B, &sign(&alone, 1, &[1])));

        assert_eq!(State::decode_cfg(a.encode(), &()).unwrap(), a);
        let keys = a.keys().encode();
        let (count, keys) = keys.split_at(keys.len() - 2 * 1952);
        let swapped = [count, &keys[1952..], &keys[..1952]].concat();
        assert!(
            Keys::decode_cfg(bytes::Bytes::from(swapped), &()).is_err(),
            "one encoding per state"
        );
    }

    #[test]
    fn a_chain_cannot_start_with_too_much() {
        let accounts = [[(user(1), u64::MAX)].into(), BTreeMap::new()];
        let mut contracts = [Contracts::default(), Contracts::default()];
        assert!(genesis(&accounts, &contracts).is_some());
        contracts[1].reserves[0] = 1;
        assert!(genesis(&accounts, &contracts).is_none());
    }
}
