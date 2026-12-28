//! Merge requests, base chain blocks, and what goes into a merged block.
use crate::{
    calls::{self, Budget, Failure, List, Loaded},
    eth::Transaction,
    evm::{Address, Call, Data},
    market::{self, Slot},
};
use bytes::{BufMut, Bytes};
use chimera_lane::keys::{Name, PrivateKey, PublicKey, Signature, Variant};
use chimera_lane::{Chain, Key, block_digest};
use commonware_codec::{
    Buf, DecodeExt as _, Encode, EncodeSize, Error, FixedSize as _, RangeCfg, Read, ReadExt, Write,
};
use commonware_consensus::simplex::{scheme::ml_dsa, types::Finalization};
use commonware_cryptography::{Hasher as _, Sha256, Signer as _, Verifier as _, sha256::Digest};
use std::{
    cell::Cell,
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

/// Certificate scheme of the base chains.
pub type Scheme = ml_dsa::Scheme<Name, Variant>;

/// Most validators in one base chain.
pub const MAX_VALIDATORS: usize = 128;
/// Most entries of each kind in a block, and most blocks in a claim.
pub const MAX_ITEMS: usize = 256;
const MAX_OPS: usize = 64;
/// Most slots and words of storage that one join can lock.
pub(crate) const MAX_SLOTS: usize = 4096;
/// How often a chain joins a program that the other chain left out, before it gives up. The program
/// pays only once.
pub const MAX_TRIES: u8 = 3;

/// How far ahead of a block's time a program in it may expire at most, in milliseconds. A chain has to
/// remember finished programs until they expire.
pub const MAX_EXPIRY: u64 = 24 * 60 * 60 * 1000;

/// A chain's native asset, or the chain itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Asset {
    /// Native to chain A.
    A,
    /// Native to chain B.
    B,
}

impl Asset {
    /// The partner chain, or its asset.
    pub fn other(self) -> Self {
        match self {
            Self::A => Self::B,
            Self::B => Self::A,
        }
    }
}

impl From<Chain> for Asset {
    fn from(chain: Chain) -> Self {
        match chain {
            Chain::A => Self::A,
            Chain::B => Self::B,
        }
    }
}

impl Write for Asset {
    fn write(&self, buf: &mut impl BufMut) {
        (*self as u8).write(buf);
    }
}

impl EncodeSize for Asset {
    fn encode_size(&self) -> usize {
        1
    }
}

impl Read for Asset {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::A),
            1 => Ok(Self::B),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

/// Declares a struct encoded field by field.
macro_rules! record {
    ($(#[$meta:meta])* $name:ident { $($(#[$doc:meta])* $field:ident: $ty:ty = $cfg:expr,)* }) => {
        $(#[$meta])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name { $($(#[$doc])* pub $field: $ty,)* }
        impl Write for $name {
            fn write(&self, buf: &mut impl BufMut) { $(self.$field.write(buf);)* }
        }
        impl EncodeSize for $name {
            fn encode_size(&self) -> usize { 0 $(+ self.$field.encode_size())* }
        }
        impl Read for $name {
            type Cfg = ();
            fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
                Ok(Self { $($field: <$ty>::read_cfg(buf, &$cfg)?,)* })
            }
        }
    };
}

pub(crate) use record;

/// Names a user: the hash of their public key. Keys are 60 times as long, so state and programs only
/// have this.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UserId(Digest);

impl UserId {
    /// The user with this key.
    pub fn new(key: &PublicKey) -> Self {
        Self(Sha256::hash(&[b"chimera-user", key.as_ref()]))
    }

    /// The owner of an Ethereum wallet, who has no key of that kind and so cannot sign programs. An id
    /// that looks like this does not belong to any key that someone could find.
    pub fn wallet(address: Address) -> Self {
        let mut id = [0; 32];
        id[12..].copy_from_slice(&address);
        Self(Digest::from(id))
    }

    /// The account that this user of chain `home` has on the other chain, for those who agree on chain. There,
    /// the same address can belong to someone else. A program can use this account if they agreed at home.
    pub fn guest(&self, home: Asset) -> Self {
        let id = Sha256::hash(&[b"chimera-guest", &[home as u8], self.as_ref()]);
        Self::wallet(id.as_ref()[12..].try_into().expect("20 bytes"))
    }
}

impl AsRef<[u8]> for UserId {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl std::fmt::Debug for UserId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl Write for UserId {
    fn write(&self, buf: &mut impl BufMut) {
        self.0.write(buf);
    }
}

impl EncodeSize for UserId {
    fn encode_size(&self) -> usize {
        self.0.encode_size()
    }
}

impl Read for UserId {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Self(Digest::read(buf)?))
    }
}

const fn named(name: &[u8]) -> UserId {
    let mut id = [0; 32];
    let mut i = 0;
    while i < name.len() {
        id[12 + i] = name[i];
        i += 1;
    }
    UserId(Digest(id))
}

/// What a rollup's users withdraw goes to this account, and stays there. The [contract](crate::rollup) on the
/// L1 pays it out to whoever sent it. Only a payment, or a program that is nothing but one, can do that.
pub const WITHDRAWN: UserId = named(b"chimera-merge-leaves");

/// Belongs to nobody. A program can use its accounts without asking anyone, for what is on its way between
/// two steps, but fails unless it leaves them as they were. So someone who has nothing on the other chain
/// can still trade there.
pub const TRANSIT: UserId = named(b"chimera-merge-travel");

/// Someone who can act as a user.
pub trait User {
    /// Their name.
    fn id(&self) -> UserId;
}

impl User for PrivateKey {
    fn id(&self) -> UserId {
        UserId::new(&self.public_key())
    }
}

record!(
    /// A user's signature, with the key that their id stands for.
    Witness {
        /// The key. Can be left out where the chain has seen it, see [`Keys`].
        key: Option<PublicKey> = (),
        /// The signature.
        signature: Signature = (),
    }
);

impl Witness {
    /// Signs the terms, and whether the key is left out. Otherwise others could remove the key from a
    /// program on its way to a chain that has not seen it.
    fn sign(key: &PrivateKey, terms: &[u8], known: bool) -> Self {
        let public = (!known).then(|| key.public_key());
        Self { key: public, signature: key.sign(NAMESPACE, &Self::message(terms, known)) }
    }

    fn message(terms: &[u8], known: bool) -> Vec<u8> {
        [terms, &[u8::from(known)]].concat()
    }

    /// Whether this user signed the terms. `known` is their key, if it was seen before.
    fn verify(&self, user: &UserId, terms: &[u8], known: Option<&PublicKey>) -> bool {
        let key = match &self.key {
            Some(key) if UserId::new(key) == *user => key,
            Some(_) => return false,
            None => match known {
                Some(key) => key,
                None => return false,
            },
        };
        key.verify(NAMESPACE, &Self::message(terms, self.key.is_none()), &self.signature)
    }
}

/// The public keys of users that a chain has seen. A key is 1952 bytes long, so users only send it
/// with their first transaction on each chain.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Keys(BTreeMap<UserId, Arc<PublicKey>>);

impl Keys {
    /// The user's key.
    pub fn get(&self, user: &UserId) -> Option<&PublicKey> {
        self.0.get(user).map(Arc::as_ref)
    }

    /// Whether the user can leave out their key.
    pub fn contains(&self, user: &UserId) -> bool {
        self.0.contains_key(user)
    }

    /// Remembers the key in a valid witness.
    fn learn(&mut self, user: UserId, witness: &Witness) {
        if let Some(key) = &witness.key {
            self.0.entry(user).or_insert_with(|| Arc::new(key.clone()));
        }
    }

    /// Remembers the keys in a payment that this chain accepted.
    pub(crate) fn learn_payer(&mut self, transfer: &Transfer) {
        self.learn(transfer.from, &transfer.witness);
    }

    /// Remembers the keys in a program that this chain accepted.
    pub(crate) fn learn_owners(&mut self, request: &Request) {
        for (user, witness) in request.signers().into_iter().zip(&request.signatures) {
            self.learn(user, witness);
        }
    }
}

// The ids follow from the keys.
impl Write for Keys {
    fn write(&self, buf: &mut impl BufMut) {
        self.0.len().write(buf);
        self.0.values().for_each(|key| key.write(buf));
    }
}

impl EncodeSize for Keys {
    fn encode_size(&self) -> usize {
        self.0.len().encode_size() + self.0.len() * PublicKey::SIZE
    }
}

impl Read for Keys {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let keys = Vec::<PublicKey>::read_cfg(buf, &(RangeCfg::from(..), ()))?;
        let keys: Vec<_> = keys.into_iter().map(|key| (UserId::new(&key), Arc::new(key))).collect();
        if !keys.is_sorted_by(|(a, _), (b, _)| a < b) {
            return Err(Error::Invalid("Keys", "not in order"));
        }
        Ok(Self(keys.into_iter().collect()))
    }
}

record!(
    /// An ordinary payment within one base chain.
    Transfer {
        /// The chain and asset.
        asset: Asset = (),
        /// Payer.
        from: UserId = (),
        /// Payee.
        to: UserId = (),
        /// Amount.
        amount: u64 = (),
        /// What the payer pays the chain on top.
        fee: u64 = (),
        /// The payer's next nonce.
        nonce: u64 = (),
        /// The payer's key and signature.
        witness: Witness = (),
    }
);

macro_rules! ops {
    ($($(#[$meta:meta])* $name:ident = $tag:literal {
        $($(#[$doc:meta])* $field:ident: $ty:ty,)*
    })*) => {
        /// One step of a program. It sees the effects of the steps before it, on both chains.
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum Op { $($(#[$meta])* $name { $($(#[$doc])* $field: $ty,)* },)* }
        impl Write for Op {
            fn write(&self, buf: &mut impl BufMut) {
                match self {
                    $(Self::$name { $($field,)* } => { $tag.write(buf); $($field.write(buf);)* })*
                }
            }
        }
        impl EncodeSize for Op {
            fn encode_size(&self) -> usize {
                1 + match self {
                    $(Self::$name { $($field,)* } => 0 $(+ $field.encode_size())*,)*
                }
            }
        }
        impl Read for Op {
            type Cfg = ();
            fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
                match u8::read(buf)? {
                    $($tag => Ok(Self::$name { $($field: <$ty>::read(buf)?,)* }),)*
                    tag => Err(Error::InvalidEnum(tag)),
                }
            }
        }
    };
}

ops! {
    /// Pays from one user to another on the same chain.
    Move = 0u8 {
        /// The chain.
        chain: Asset,
        /// The asset, which may be the partner's.
        asset: Asset,
        /// Payer.
        from: UserId,
        /// Payee.
        to: UserId,
        /// Amount.
        amount: u64,
    }
    /// Fails the whole program unless the user has at least this much.
    Require = 1u8 {
        /// The chain.
        chain: Asset,
        /// The asset.
        asset: Asset,
        /// User to check.
        account: UserId,
        /// Smallest acceptable balance.
        at_least: u64,
    }
    /// Takes an asset to the other chain.
    Cross = 2u8 {
        /// The asset. If it leaves its own chain, that chain keeps track of how much is away.
        asset: Asset,
        /// The chain it goes to.
        to: Asset,
        /// Payer, on the chain it comes from.
        from: UserId,
        /// Payee, on the chain it goes to.
        payee: UserId,
        /// Amount.
        amount: u64,
    }
    /// Exchanges one asset for the other with a chain's swap pool.
    Swap = 3u8 {
        /// The chain.
        chain: Asset,
        /// Who trades.
        account: UserId,
        /// The asset paid.
        pays: Asset,
        /// How much of it.
        amount: u64,
        /// Least amount of the other asset to accept.
        at_least: u64,
    }
    /// Borrows from a chain's lending market without collateral. The program returns it at the
    /// end by itself, or fails.
    Flash = 4u8 {
        /// The chain.
        chain: Asset,
        /// Who gets it and has to have it at the end.
        account: UserId,
        /// Amount of the partner chain's asset.
        amount: u64,
    }
    /// Pledges the chain's asset and borrows the partner's.
    Borrow = 5u8 {
        /// The chain.
        chain: Asset,
        /// Who borrows.
        account: UserId,
        /// Amount to borrow.
        amount: u64,
        /// Collateral to add.
        collateral: u64,
    }
    /// Pays back a loan and takes out collateral.
    Repay = 6u8 {
        /// The chain.
        chain: Asset,
        /// Who borrowed.
        account: UserId,
        /// Amount to pay back.
        amount: u64,
        /// Collateral to take out.
        collateral: u64,
    }
    /// Pays back someone's loan that has too little collateral, in exchange for some of it. The
    /// borrower does not have to agree.
    Liquidate = 7u8 {
        /// The chain.
        chain: Asset,
        /// Whose loan it is.
        borrower: UserId,
        /// Who pays, and gets the collateral.
        account: UserId,
        /// Amount to pay back.
        repay: u64,
        /// Collateral to get. Worth at most 5% more than what is paid back.
        seize: u64,
    }
    /// Sets the price of a chain's collateral. Not possible in a merged block, since the partner
    /// does not know who the oracle is.
    SetPrice = 8u8 {
        /// The chain.
        chain: Asset,
        /// The chain's oracle, who has to sign.
        oracle: UserId,
        /// See [`PRICE_SCALE`](crate::market::PRICE_SCALE).
        price: u64,
    }
    /// Pays out fees that a chain collected. Not possible in a merged block, since the partner does
    /// not know who the treasurer is.
    Withdraw = 9u8 {
        /// The chain.
        chain: Asset,
        /// The chain's treasurer, who gets the fees and has to sign.
        treasurer: UserId,
        /// Amount of the chain's own asset.
        amount: u64,
    }
    /// Sends a transaction to the EVM of a chain that has one. Has to be the only step of a program, and not
    /// possible in a merged block, since nobody knows beforehand what it touches.
    Evm = 10u8 {
        /// The chain.
        chain: Asset,
        /// Who sends it and pays for its gas.
        from: UserId,
        /// The account to call, or `None` to create a contract.
        to: Option<Address>,
        /// Amount of the chain's own asset to send along.
        value: u64,
        /// Most gas that it can use.
        gas: u64,
        /// Input, or the code that creates the contract.
        data: Data,
    }
    /// Calls a contract on a chain that has an EVM. Only possible in a merged block, for programs that list what
    /// their calls use, see [`crate::calls`].
    Call = 11u8 {
        /// The chain.
        chain: Asset,
        /// Who calls it, and has to agree.
        from: UserId,
        /// The contract.
        to: Address,
        /// Amount of the chain's own asset to send along.
        value: u64,
        /// Most gas that it can use.
        gas: u64,
        /// Input.
        data: Data,
    }
}

impl Op {
    /// The slots it reads or changes.
    fn touches(&self) -> Vec<(Asset, Slot)> {
        let of = |chain: &Asset, slots: Vec<Slot>| slots.into_iter().map(|s| (*chain, s)).collect();
        let loan = |chain: &Asset, borrower: &UserId, account: &UserId| {
            let (borrower, account) = (*borrower, *account);
            of(
                chain,
                vec![
                    Slot::Native(account),
                    Slot::Bridged(account),
                    Slot::Cash,
                    Slot::Collateral(borrower),
                    Slot::Debt(borrower),
                    Slot::Price,
                ],
            )
        };
        match self {
            Self::Move { chain, asset, from, to, .. } => {
                of(chain, [from, to].map(|user| Slot::balance(*chain, *asset, user)).into())
            }
            Self::Require { chain, asset, account, .. } => {
                of(chain, vec![Slot::balance(*chain, *asset, account)])
            }
            Self::Cross { asset, to, from, payee, .. } => {
                let source = to.other();
                vec![
                    (source, Slot::balance(source, *asset, from)),
                    (*to, Slot::balance(*to, *asset, payee)),
                    (*asset, Slot::Abroad),
                ]
            }
            Self::Swap { chain, account, .. } => of(
                chain,
                vec![
                    Slot::Native(*account),
                    Slot::Bridged(*account),
                    Slot::Reserve(Asset::A),
                    Slot::Reserve(Asset::B),
                ],
            ),
            Self::Flash { chain, account, .. } => {
                of(chain, vec![Slot::Bridged(*account), Slot::Cash])
            }
            Self::Borrow { chain, account, .. } | Self::Repay { chain, account, .. } => {
                loan(chain, account, account)
            }
            Self::Liquidate { chain, borrower, account, .. } => loan(chain, borrower, account),
            Self::SetPrice { chain, .. } => of(chain, vec![Slot::Price]),
            Self::Withdraw { chain, treasurer, .. } => {
                of(chain, vec![Slot::Native(*treasurer), Slot::Fees])
            }
            // And whatever it finds. That is checked after it ran.
            Self::Evm { chain, from, .. } | Self::Call { chain, from, .. } => {
                of(chain, vec![Slot::Native(*from)])
            }
        }
    }
}

impl Op {
    /// What an EVM runs for this step.
    pub(crate) fn transaction(&self) -> Option<Call> {
        let (from, to, value, gas, data) = match self {
            Self::Evm { from, to, value, gas, data, .. } => (from, *to, value, gas, data),
            Self::Call { from, to, value, gas, data, .. } => (from, Some(*to), value, gas, data),
            _ => return None,
        };
        let (data, access) = (data.0.clone(), Vec::new());
        Some(Call { from: *from, to, value: *value, gas: *gas, data, access })
    }
}

record!(
    /// Replaces a part of a step with the result of an earlier one, right before the step runs.
    ///
    /// The result of a payment, crossing, loan or repayment is its amount, that of a swap or liquidation is what it
    /// pays out, and that of [`Op::Require`] is the whole balance. Calls result in what they return.
    #[derive(Copy, PartialOrd, Ord)]
    Fill {
        /// The step, counted from 0.
        step: u8 = (),
        /// Which part of it.
        part: Part = (),
        /// The step with the result.
        from: u8 = (),
        /// Which word of 32 bytes of the result.
        word: u16 = (),
    }
);

/// A part of a step that a [`Fill`] can replace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// The first amount, such as what a payment pays, a swap sells, or a call sends along.
    Amount,
    /// The second one: the least that a swap accepts, or the collateral of a loan.
    Other,
    /// 32 bytes of the input of a call from here on.
    Input(u32),
}

impl Write for Part {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Amount => 0u8.write(buf),
            Self::Other => 1u8.write(buf),
            Self::Input(at) => {
                2u8.write(buf);
                at.write(buf);
            }
        }
    }
}

impl EncodeSize for Part {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Input(at) => at.encode_size(),
            _ => 0,
        }
    }
}

impl Read for Part {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Amount),
            1 => Ok(Self::Other),
            2 => Ok(Self::Input(u32::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

impl Op {
    /// The amounts that a [`Fill`] can replace.
    fn amounts(&mut self) -> [Option<&mut u64>; 2] {
        match self {
            Self::Move { amount, .. } | Self::Cross { amount, .. } | Self::Flash { amount, .. } => {
                [Some(amount), None]
            }
            Self::Require { at_least, .. } => [Some(at_least), None],
            Self::Swap { amount, at_least, .. } => [Some(amount), Some(at_least)],
            Self::Borrow { amount, collateral, .. } | Self::Repay { amount, collateral, .. } => {
                [Some(amount), Some(collateral)]
            }
            Self::Liquidate { repay, seize, .. } => [Some(repay), Some(seize)],
            Self::Call { value, .. } => [Some(value), None],
            Self::SetPrice { .. } | Self::Withdraw { .. } | Self::Evm { .. } => [None, None],
        }
    }

    /// Replaces this part, or returns `None` if there is none, or if an amount is too large. An amount cannot
    /// turn out to mean [`ALL`](market::ALL).
    pub(crate) fn fill(&mut self, part: Part, word: &[u8; 32]) -> Option<()> {
        let [amount, other] = match part {
            Part::Input(at) => {
                let Self::Call { data, .. } = self else { return None };
                let at = at as usize;
                let mut input = data.0.to_vec();
                input.get_mut(at..at.checked_add(32)?)?.copy_from_slice(word);
                data.0 = input.into();
                return Some(());
            }
            _ => self.amounts(),
        };
        let number = u64::from_be_bytes(word[24..].try_into().expect("8 bytes"));
        (word[..24] == [0; 24] && number != market::ALL).then_some(())?;
        *(if part == Part::Amount { amount } else { other })? = number;
        Some(())
    }
}

/// A user with a special right on one chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Role {
    /// May set the price.
    Oracle,
    /// May withdraw fees.
    Treasurer,
}

/// The slots that a program touches, on both chains.
pub type View = BTreeMap<(Asset, Slot), u64>;

record!(
    /// Pays for a program. Each chain charges for the slots that the program uses there, in its own
    /// asset, since it cannot check what the other one was paid.
    Fee {
        /// Who pays on both chains.
        payer: UserId = (),
        /// Amount of asset A for each slot on chain A.
        bid_a: u64 = (),
        /// Amount of asset B for each slot on chain B.
        bid_b: u64 = (),
    }
);

record!(
    /// Asks both chains for a merged block that runs one program over their combined state, or
    /// asks one chain to run a program that needs no other.
    Request {
        /// Steps, in order.
        ops: Vec<Op> = (RangeCfg::from(1..=MAX_OPS), ()),
        /// Makes otherwise equal requests distinct.
        nonce: u64 = (),
        /// Who pays for it, and how much. Higher bids go first.
        fee: Option<Fee> = (),
        /// No chain runs or joins the program in a block with a later time, in milliseconds since 1970,
        /// or with one that is more than [`MAX_EXPIRY`] earlier.
        expires: u64 = (),
        /// Those who agree on chain instead of signing, in the order of their ids. Only the chains where their
        /// accounts are know if they did, see [`State::accepts`](crate::state::State::accepts).
        asked: Vec<UserId> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// What its calls use.
        list: List = (),
        /// Parts of its steps that only show when it runs, in order.
        fills: Vec<Fill> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// Keys and signatures of the payer and every user whose balance the program touches, in the
        /// order of their ids, except for those who were `asked`.
        signatures: Vec<Witness> = (RangeCfg::from(..=MAX_ITEMS), ()),
    }
);

record!(
    /// A program in a [`Join`].
    Program {
        /// The program.
        request: Request = (),
        /// Whether the chain gives up on it if the other chain leaves it out again.
        last: bool = (),
    }
);

record!(
    /// A chain's commitment to run some programs in the next merged block. Everything they touch
    /// stays locked until that block is decided. A chain has at most one open join.
    Join {
        /// Number of joins of this chain up to this one.
        seq: u64 = (),
        /// The programs, best bid first. They have paid already.
        programs: Vec<Program> = (RangeCfg::from(1..=MAX_ITEMS), ()),
        /// What the programs touch on this chain and its values at the lock, in order.
        locked: Vec<(Slot, u64)> = (RangeCfg::from(1..=MAX_SLOTS), ((), ())),
        /// The contracts that the programs list on this chain, in order.
        contracts: Vec<Loaded> = (RangeCfg::from(..=MAX_SLOTS), ()),
        /// Which rules the chain has for calls. Changes when all its validators upgrade.
        version: u8 = (),
        /// What tells contracts here which chain they are on. 0 without an EVM.
        chain_id: u64 = (),
        /// The minimum bid of the chain then. It accepts this much until its next join.
        asks: u64 = (),
        /// The period of [`demand`](crate::demand) then.
        period: u64 = (),
    }
);

record!(
    /// A base chain block.
    Block {
        /// The chain.
        chain: Asset = (),
        /// Digest of the block below.
        parent: Digest = (),
        /// Number of blocks up to this one.
        height: u64 = (),
        /// When the leader proposed it, in milliseconds since 1970. Never less than below.
        time: u64 = (),
        /// Merged blocks up to this lane height have been applied.
        lane_height: u64 = (),
        /// The last of them.
        lane_tip: Digest = (),
        /// Whether the chain has given up its say on the next one, see [`Exit`].
        yielded: bool = (),
        /// Whether the last merged block came from the L1 and not from the lane, see [`Exit::Settled`].
        from_l1: bool = (),
        /// Payments.
        transfers: Vec<Transfer> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// Programs that only concern this chain. They run right away.
        calls: Vec<Request> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// Transactions that wallets signed. They run after the programs.
        ethereum: Vec<Transaction> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// A new commitment to a merge.
        join: Option<Join> = (),
        /// Settles a merge without the lane.
        exit: Option<Exit> = (),
        /// Commits to all accounts after this block, in every so many blocks.
        state: Option<Digest> = (),
    }
);

record!(
    /// A block without its transactions, enough to link it to its parent.
    Header {
        /// The chain.
        chain: Asset = (),
        /// Digest of the block below.
        parent: Digest = (),
        /// Number of blocks up to this one.
        height: u64 = (),
        /// When the leader proposed it, in milliseconds since 1970. Never less than below.
        time: u64 = (),
        /// Merged blocks up to this lane height have been applied.
        lane_height: u64 = (),
        /// The last of them.
        lane_tip: Digest = (),
        /// Whether the chain has given up its say on the next one.
        yielded: bool = (),
        /// Whether the last merged block came from the L1 and not from the lane, see [`Exit::Settled`].
        from_l1: bool = (),
        /// Digest of the transactions.
        body: Digest = (),
        /// Commits to all accounts after this block, in every so many blocks.
        state: Option<Digest> = (),
    }
);

record!(
    /// Proves that a base chain finalized a join.
    Claim {
        /// Which of the chain's joins it is.
        seq: u64 = (),
        /// The block that contains the join.
        block: Block = (),
        /// The blocks after it, oldest first, up to the certified one.
        headers: Vec<Header> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// Certificate for the last block, which finalizes all of them.
        finalization: Finalization<Scheme, Digest> = MAX_VALIDATORS,
    }
);

/// The contents of a merged block.
#[allow(clippy::large_enum_variant)] // Short-lived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Merge {
    /// Both chains joined, so run the programs that both joins contain.
    Execute {
        /// Chain A's join.
        a: Claim,
        /// Chain B's join.
        b: Claim,
    },
    /// The partner did not join in time, so release what the chain that did has locked.
    Abort(Claim),
    /// Closes the next join of both chains, whether they made it yet or not. Replaces [`Self::Abort`]
    /// where chains share few validators. There, all aborts have to be the same value, so it cannot
    /// say what it aborts.
    Skip,
}

impl Write for Merge {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Execute { a, b } => {
                0u8.write(buf);
                a.write(buf);
                b.write(buf);
            }
            Self::Abort(claim) => {
                1u8.write(buf);
                claim.write(buf);
            }
            Self::Skip => 2u8.write(buf),
        }
    }
}

impl EncodeSize for Merge {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Execute { a, b } => a.encode_size() + b.encode_size(),
            Self::Abort(claim) => claim.encode_size(),
            Self::Skip => 0,
        }
    }
}

impl Read for Merge {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Execute { a: Claim::read(buf)?, b: Claim::read(buf)? }),
            1 => Ok(Self::Abort(Claim::read(buf)?)),
            2 => Ok(Self::Skip),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

record!(
    /// Proves which merged blocks a chain has applied.
    Mark {
        /// A block of the chain.
        header: Header = (),
        /// Certificate for it.
        finalization: Finalization<Scheme, Digest> = MAX_VALIDATORS,
    }
);

impl Mark {
    /// The chain.
    pub fn chain(&self) -> Asset {
        self.header.chain
    }

    /// How far the chain has come. It never goes back.
    pub fn stage(&self) -> (u64, bool) {
        (self.header.lane_height, self.header.yielded)
    }
}

/// How a chain settles a merge in its own blocks, if the shared validators do not. Only exists where
/// chains share few validators. There, a chain cannot always abort by itself, because the partner may
/// have committed.
///
/// If neither chain has applied the merge, chain B first gives up its say, and chain A then decides.
/// It is always chain B, or else both could wait for each other.
#[allow(clippy::large_enum_variant)] // Few blocks have one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exit {
    /// Chain B ignores the lane until it has seen what chain A did with the next merged block.
    Yield,
    /// Chain A skips the next merged block, because chain B has given up its say on it.
    Abort(Mark),
    /// Applies the merged blocks that the partner has applied.
    Follow {
        /// Proves that the partner did.
        mark: Mark,
        /// All that this chain lacks, oldest first.
        merges: Vec<Merge>,
    },
    /// Applies what the contract on the L1 decided about the next merge, see [`crate::rollup`]. Only for
    /// rollups, and none of the others are.
    Settled(Box<Merge>),
}

impl Exit {
    /// The merged blocks that it applies.
    pub(crate) fn merges(&self) -> &[Merge] {
        match self {
            Self::Yield => &[],
            Self::Abort(_) => &[Merge::Skip],
            Self::Follow { merges, .. } => merges,
            Self::Settled(merge) => std::slice::from_ref(&**merge),
        }
    }
}

impl Write for Exit {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Yield => 0u8.write(buf),
            Self::Abort(mark) => {
                1u8.write(buf);
                mark.write(buf);
            }
            Self::Follow { mark, merges } => {
                2u8.write(buf);
                mark.write(buf);
                merges.write(buf);
            }
            Self::Settled(merge) => {
                3u8.write(buf);
                merge.write(buf);
            }
        }
    }
}

impl EncodeSize for Exit {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Yield => 0,
            Self::Abort(mark) => mark.encode_size(),
            Self::Follow { mark, merges } => mark.encode_size() + merges.encode_size(),
            Self::Settled(merge) => merge.encode_size(),
        }
    }
}

impl Read for Exit {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        thread_local!(static INSIDE: Cell<bool> = const { Cell::new(false) });
        // The blocks in its merges have joins, and no block has both. Without this, a peer could nest them until
        // the stack is full.
        if INSIDE.replace(true) {
            return Err(Error::Invalid("Exit", "inside another one"));
        }
        let exit = Self::read_one(buf);
        INSIDE.set(false);
        exit
    }
}

impl Exit {
    fn read_one(buf: &mut impl Buf) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Yield),
            1 => Ok(Self::Abort(Mark::read(buf)?)),
            2 => {
                let mark = Mark::read(buf)?;
                let merges = Vec::read_cfg(buf, &(RangeCfg::from(1..=MAX_ITEMS), ()))?;
                Ok(Self::Follow { mark, merges })
            }
            3 => Ok(Self::Settled(Box::new(Merge::read(buf)?))),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

record!(
    /// Tells the partner's validators what a chain has applied.
    Report {
        /// Whether the sender does not know yet that both chains have applied the same. Whoever knows
        /// more then answers.
        asks: bool = (),
        /// How far the chain has come.
        mark: Mark = (),
        /// What the first of `merges` builds on.
        below: Digest = (),
        /// The last merged blocks that it applied, if the partner needs them.
        merges: Vec<Merge> = (RangeCfg::from(..=MAX_ITEMS), ()),
    }
);

impl Report {
    /// Whether the merged blocks lead to where the chain is.
    pub(crate) fn links(&self) -> bool {
        self.merges.is_empty()
            || lane_tip(self.mark.header.lane_height, self.below, &self.merges)
                == Some(self.mark.header.lane_tip)
    }
}

/// The digest of the last of these merged blocks, which has this height and is the end of a chain that
/// starts on top of `below`.
pub(crate) fn lane_tip(height: u64, below: Digest, merges: &[Merge]) -> Option<Digest> {
    let first = height.checked_sub(merges.len() as u64)?;
    let numbered = (first + 1..).zip(merges);
    Some(numbered.fold(below, |parent, (height, merge)| {
        block_digest(&Key { height, parent }, &merge.encode())
    }))
}

/// What validators send each other on the lane for later blocks.
#[allow(clippy::large_enum_variant)] // Short-lived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// A chain joined a merge.
    Claim(Claim),
    /// A chain applied a merge, or gave up its say on one.
    Report(Report),
}

impl Write for Item {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Claim(claim) => {
                0u8.write(buf);
                claim.write(buf);
            }
            Self::Report(report) => {
                1u8.write(buf);
                report.write(buf);
            }
        }
    }
}

impl EncodeSize for Item {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Claim(claim) => claim.encode_size(),
            Self::Report(report) => report.encode_size(),
        }
    }
}

impl Read for Item {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Claim(Claim::read(buf)?)),
            1 => Ok(Self::Report(Report::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

impl Item {
    /// The encoded claim in an encoded item, if it has one.
    pub(crate) fn claim(encoded: &Bytes) -> Option<Bytes> {
        (encoded.first() == Some(&0)).then(|| encoded.slice(1..))
    }
}

/// A program's place among others: its bids on chain A and chain B, and its id.
pub type Rank = (Reverse<u64>, Reverse<u64>, Digest);

const NAMESPACE: &[u8] = b"chimera-merge-user";

fn terms(kind: &[u8], fields: &impl Encode) -> Vec<u8> {
    [kind, fields.encode().as_ref()].concat()
}

impl Transfer {
    /// Signs a payment on a chain that charges nothing for it.
    pub fn sign(key: &PrivateKey, asset: Asset, to: &UserId, amount: u64, nonce: u64) -> Self {
        Self::sign_known(key, asset, to, amount, 0, nonce, false)
    }

    /// Like [`Self::sign`] with a fee. Leaves out the key if the chain has seen it.
    pub fn sign_known(
        key: &PrivateKey,
        asset: Asset,
        to: &UserId,
        amount: u64,
        fee: u64,
        nonce: u64,
        known: bool,
    ) -> Self {
        let terms = terms(b"transfer", &(asset, *to, amount, fee, nonce));
        let witness = Witness::sign(key, &terms, known);
        Self { asset, from: key.id(), to: *to, amount, fee, nonce, witness }
    }

    /// Checks the signature of a payment that includes the key.
    pub fn verify(&self) -> bool {
        self.verify_with(&Keys::default())
    }

    /// Checks the signature on a chain that has seen these keys.
    pub fn verify_with(&self, keys: &Keys) -> bool {
        let terms = terms(b"transfer", &(self.asset, self.to, self.amount, self.fee, self.nonce));
        self.witness.verify(&self.from, &terms, keys.get(&self.from))
    }
}

impl Request {
    /// Signs a request with the keys of everyone who has to agree. It `expires` at this time, see
    /// [`Self::expires`].
    ///
    /// # Panics
    ///
    /// If a key is missing.
    pub fn sign(ops: Vec<Op>, nonce: u64, expires: u64, keys: &[&PrivateKey]) -> Self {
        Self::sign_paid(ops, nonce, None, expires, keys)
    }

    /// Like [`Self::sign`], with a fee. The payer has to agree, too.
    ///
    /// # Panics
    ///
    /// If a key is missing.
    pub fn sign_paid(
        ops: Vec<Op>,
        nonce: u64,
        fee: Option<Fee>,
        expires: u64,
        keys: &[&PrivateKey],
    ) -> Self {
        Self::sign_known(ops, nonce, fee, expires, keys, |_| false)
    }

    /// Like [`Self::sign_paid`], but leaves out the keys of those who are `known`. Every chain that
    /// the program touches has to have seen those keys. If only one has, it charges for the program,
    /// and the other one never joins.
    ///
    /// # Panics
    ///
    /// If a key is missing.
    pub fn sign_known(
        ops: Vec<Op>,
        nonce: u64,
        fee: Option<Fee>,
        expires: u64,
        keys: &[&PrivateKey],
        known: impl Fn(&UserId) -> bool,
    ) -> Self {
        let (asked, list, fills) = (Vec::new(), List::default(), Vec::new());
        let signatures = Vec::new();
        let request = Self { ops, nonce, fee, expires, asked, list, fills, signatures };
        request.sign_rest(keys, known).expect("a key per user")
    }

    /// Signs a program for everyone who does not agree on chain, or returns `None` if a key is missing.
    /// Leaves out the keys of those who are `known`.
    pub fn sign_rest(
        mut self,
        keys: &[&PrivateKey],
        known: impl Fn(&UserId) -> bool,
    ) -> Option<Self> {
        let terms = self.terms();
        let sign = |user: UserId| {
            let key = keys.iter().find(|key| key.id() == user)?;
            Some(Witness::sign(key, &terms, known(&user)))
        };
        self.signatures = self.signers().into_iter().map(sign).collect::<Option<_>>()?;
        Some(self)
    }

    /// The program without signatures, as contracts and wallets pass it to the system contract.
    pub fn program(&self) -> Vec<u8> {
        let fee = self.fee.clone();
        let rest = (self.asked.clone(), self.list.clone(), self.fills.clone());
        (self.ops.clone(), self.nonce, fee, self.expires, rest).encode().into()
    }

    /// Reads what [`Self::program`] wrote.
    pub fn parse_program(program: &[u8]) -> Option<Self> {
        let unsigned = [program, &[0]].concat();
        Self::decode(Bytes::from(unsigned)).ok()
    }

    // Also says who agrees on chain. Otherwise others could change that, and make the payer pay for a program
    // that one chain then refuses.
    fn terms(&self) -> Vec<u8> {
        [b"merge", self.program().as_slice()].concat()
    }

    /// Whether it is too late to run it in a block with this time.
    pub fn expired(&self, time: u64) -> bool {
        self.expires < time
    }

    /// Whether it is too early to run it in a block with this time, because it expires too long after.
    pub fn early(&self, time: u64) -> bool {
        self.expires > time.saturating_add(MAX_EXPIRY)
    }

    /// Digest that identifies the request, whatever its signatures.
    pub fn id(&self) -> Digest {
        Sha256::hash(&[&self.terms()])
    }

    /// The slots the program can touch, in order. Nothing else is locked.
    pub fn footprint(&self) -> Vec<(Asset, Slot)> {
        let mut slots: Vec<_> = self.ops.iter().flat_map(Op::touches).collect();
        slots.extend(self.list.slots());
        slots.sort();
        slots.dedup();
        slots
    }

    /// The slots the program can touch on one chain, in order.
    pub fn slots(&self, chain: Asset) -> impl Iterator<Item = Slot> {
        self.footprint().into_iter().filter(move |(c, _)| *c == chain).map(|(_, slot)| slot)
    }

    /// The steps that call contracts, and their places in the program.
    pub(crate) fn calls(&self) -> impl Iterator<Item = (usize, calls::Call<'_>)> {
        self.ops.iter().enumerate().filter_map(|(i, op)| Some((i, calls::Call::new(op)?)))
    }

    /// Most gas that its calls can use on both chains.
    pub fn gas(&self) -> u64 {
        self.calls().fold(0, |sum, (_, call)| sum.saturating_add(call.gas))
    }

    /// How many things it uses on a chain and has to pay for: slots, words of storage, and started KB of code.
    pub fn units(&self, chain: Asset) -> u64 {
        let list = self.list.on(chain);
        let listed = list.map(|c| c.places().count() as u64 + u64::from(c.size.div_ceil(1024)));
        self.slots(chain).count() as u64 + listed.sum::<u64>()
    }

    /// What it offers a chain for each slot, word, and KB of code.
    pub fn bid(&self, chain: Asset) -> u64 {
        self.fee.as_ref().map_or(0, |fee| [fee.bid_a, fee.bid_b][chain as usize])
    }

    /// What it pays a chain for that, whether it succeeds or not. `None` if that is more than any balance.
    pub fn cost(&self, chain: Asset) -> Option<u64> {
        self.bid(chain).checked_mul(self.units(chain))
    }

    /// Bytes that it takes up in a join, at most. Each slot adds its value there. The same on both chains,
    /// unlike the number of slots.
    pub fn room(&self) -> usize {
        let contracts = self.list.contracts.iter();
        let listed: usize = contracts.map(|c| 32 + c.size as usize + 64 * c.places().count()).sum();
        self.encode_size() + 48 * self.footprint().len() + listed
    }

    /// Its place among others, best first. Both chains use the same order: the bid on chain A, then
    /// the bid on chain B.
    pub fn rank(&self) -> Rank {
        (Reverse(self.bid(Asset::A)), Reverse(self.bid(Asset::B)), self.id())
    }

    /// Everyone who has to agree: those whose balances the program touches, the payer, and the
    /// oracle or treasurer if it acts as one. In the order of their ids.
    pub fn owners(&self) -> Vec<UserId> {
        let officials = self.officials().map(|(_, user)| *user);
        let payer = self.fee.iter().map(|fee| fee.payer);
        let mut owners: Vec<_> =
            self.owned().into_iter().map(|(_, user)| user).chain(officials).chain(payer).collect();
        owners.sort();
        owners.dedup();
        owners
    }

    /// Whose accounts the program uses, and on which chain they have to agree to that. For the account that someone
    /// has on the other chain, see [`UserId::guest`], that is their home chain.
    ///
    /// Contracts whose ether is on its list are not among them, unless a step uses their accounts directly: they
    /// agreed to calls once for all programs.
    pub(crate) fn owned(&self) -> BTreeSet<(Asset, UserId)> {
        let open = self.list.contracts.iter().filter(|contract| contract.ether);
        let open: BTreeSet<_> = open.map(|c| (c.chain, UserId::wallet(c.address))).collect();
        let owner = |(chain, slot): &(Asset, Slot)| Some((*chain, *slot.owner()?));
        let steps = self.ops.iter().flat_map(Op::touches);
        let steps = steps.filter_map(|key| owner(&key));
        let callers = self.ops.iter().filter_map(|op| match op {
            Op::Evm { chain, from, .. } | Op::Call { chain, from, .. } => Some((*chain, *from)),
            _ => None,
        });
        let listed = self.list.slots.iter().filter_map(owner).filter(|key| !open.contains(key));
        let guests: BTreeMap<_, _> = self
            .asked
            .iter()
            .flat_map(|user| {
                let homes = [Asset::A, Asset::B];
                homes.map(|home| ((home.other(), user.guest(home)), (home, *user)))
            })
            .collect();
        let users = steps.chain(callers).chain(listed);
        users.map(|key| guests.get(&key).copied().unwrap_or(key)).collect()
    }

    /// The owners who have to sign it, because they do not agree on chain.
    pub fn signers(&self) -> Vec<UserId> {
        let mut signers = self.owners();
        signers.retain(|user| !self.asked.contains(user));
        signers
    }

    /// Whether each fill replaces a different part that exists, with the result of an earlier step.
    fn fills_fit(&self) -> bool {
        let last = |fill: &Fill| match fill.part {
            Part::Input(at) => (fill.step, Part::Input(at.saturating_add(31))),
            part => (fill.step, part),
        };
        let fits = |fill: &Fill| {
            let op = self.ops.get(usize::from(fill.step)).cloned();
            fill.from < fill.step && op.is_some_and(|mut op| op.fill(fill.part, &[0; 32]).is_some())
        };
        self.fills.is_sorted_by(|a, b| last(a) < (b.step, b.part)) && self.fills.iter().all(fits)
    }

    /// Whether the witnesses are those of the owners, and `valid` accepts each of them. Does not say if those
    /// who were `asked` agree.
    fn signed(&self, valid: impl Fn(&Witness, &UserId, &[u8]) -> bool) -> bool {
        let (owners, signers, terms) = (self.owners(), self.signers(), self.terms());
        self.asked.is_sorted_by(|a, b| a < b)
            && self.asked.iter().all(|user| owners.contains(user))
            && signers.len() == self.signatures.len()
            && signers.iter().zip(&self.signatures).all(|(o, s)| valid(s, o, &terms))
    }

    fn signed_with(&self, keys: &Keys) -> bool {
        self.signed(|witness, user, terms| witness.verify(user, terms, keys.get(user)))
    }

    /// Whether the program is one for a merged block, whoever signed it.
    pub fn merges(&self) -> bool {
        self.local().is_none()
            && !self.withdraws()
            && self.officials().next().is_none()
            && !self.ops.iter().any(|op| matches!(op, Op::Evm { .. }))
            && self.fills_fit()
            && List::fits(self)
    }

    /// The transaction for an EVM, if that is all the program does.
    pub fn evm(&self) -> Option<Call> {
        match self.ops.as_slice() {
            [op @ Op::Evm { .. }] => op.transaction(),
            _ => None,
        }
    }

    /// Whether the program touches what users withdrew.
    fn withdraws(&self) -> bool {
        self.footprint().iter().any(|(_, slot)| slot.user() == Some(&WITHDRAWN))
    }

    /// Who withdraws how much of which asset, if that is all the program does.
    pub(crate) fn withdrawal(&self) -> Option<(Asset, UserId, u64)> {
        match self.ops.as_slice() {
            [Op::Move { asset, from, to, amount, .. }] if *to == WITHDRAWN && from != to => {
                Some((*asset, *from, *amount))
            }
            _ => None,
        }
    }

    /// The oracles and treasurers that the program names. Only their own chain knows if they are.
    pub(crate) fn officials(&self) -> impl Iterator<Item = (Role, &UserId)> {
        self.ops.iter().filter_map(|op| match op {
            Op::SetPrice { oracle, .. } => Some((Role::Oracle, oracle)),
            Op::Withdraw { treasurer, .. } => Some((Role::Treasurer, treasurer)),
            _ => None,
        })
    }

    /// The chain that can run the program by itself, if there is one.
    pub fn local(&self) -> Option<Asset> {
        let footprint = self.footprint();
        let (chain, _) = footprint.first()?;
        footprint.iter().all(|(other, _)| other == chain).then_some(*chain)
    }

    /// Whether the program touches both chains and everyone who has to sign it did, with all keys
    /// included.
    pub fn verify(&self) -> bool {
        self.verify_with(&Keys::default())
    }

    /// Like [`Self::verify`], on a chain that has seen these keys.
    pub fn verify_with(&self, keys: &Keys) -> bool {
        self.merges() && self.signed_with(keys)
    }

    /// Whether the program only touches this chain, which has seen these keys, and everyone who has
    /// to agree signed it.
    pub fn verify_local(&self, chain: Asset, keys: &Keys) -> bool {
        self.local() == Some(chain)
            && (!self.withdraws() || self.withdrawal().is_some())
            && self.asked.is_empty()
            && self.fills_fit()
            && self.signed_with(keys)
    }

    /// All that can be checked without knowing which keys a chain has seen: signatures that come
    /// without a key are accepted. A chain that joins the program checks them itself, and no program
    /// runs unless both chains joined it.
    fn verify_included(&self) -> bool {
        self.merges()
            && self.signed(|witness, user, terms| {
                witness.key.is_none() || witness.verify(user, terms, None)
            })
    }

    /// Runs the program without calls. Returns the new values, or why it fails.
    pub fn execute(&self, view: View) -> Result<View, Failure> {
        market::execute(&self.ops, &self.fills, view, None).map(|(view, _)| view)
    }
}

impl Join {
    /// Whether it is well-formed as a join of `chain`. Does not check values or payments, which only
    /// that chain's validators can.
    pub(crate) fn verify(&self, chain: Asset) -> bool {
        let slots: BTreeSet<Slot> =
            self.programs.iter().flat_map(|p| p.request.slots(chain)).collect();
        !self.programs.is_empty()
            && self.programs.is_sorted_by(|a, b| a.request.rank() < b.request.rank())
            && slots.iter().eq(self.locked.iter().map(|(slot, _)| slot))
            && Budget::all_fit(self.programs.iter().map(|p| &p.request))
            && calls::brings(&self.contracts, self.programs.iter().map(|p| &p.request), chain)
            && self.programs.iter().all(|p| p.request.verify_included())
    }
}

impl Header {
    /// Digest that identifies the block.
    pub fn digest(&self) -> Digest {
        Sha256::hash(&[b"chimera-merge-block", self.encode().as_ref()])
    }
}

impl Block {
    /// The block without its transactions.
    pub fn header(&self) -> Header {
        let ethereum = self.ethereum.clone();
        let body =
            (self.transfers.clone(), self.calls.clone(), ethereum, self.join.clone()).encode();
        let exit = self.exit.encode();
        Header {
            chain: self.chain,
            parent: self.parent,
            height: self.height,
            time: self.time,
            lane_height: self.lane_height,
            lane_tip: self.lane_tip,
            yielded: self.yielded,
            from_l1: self.from_l1,
            body: Sha256::hash(&[b"chimera-merge-body", body.as_ref(), exit.as_ref()]),
            state: self.state,
        }
    }

    /// Digest that identifies the block.
    pub fn digest(&self) -> Digest {
        self.header().digest()
    }
}

impl Claim {
    /// The claim as an [`Item`] for the lane.
    pub fn item(&self) -> Bytes {
        Item::Claim(self.clone()).encode()
    }

    /// Reads just the chain of an encoded claim, which of its joins it proves, and the last merged block before that.
    pub fn peek(encoded: &Bytes) -> Result<(Asset, u64, Digest), Error> {
        let mut encoded = encoded.clone();
        let seq = u64::read(&mut encoded)?;
        // The first fields of the block.
        let chain = Asset::read(&mut encoded)?;
        let (_parent, _height) = (Digest::read(&mut encoded)?, u64::read(&mut encoded)?);
        let (_time, _lane_height) = (u64::read(&mut encoded)?, u64::read(&mut encoded)?);
        Ok((chain, seq, Digest::read(&mut encoded)?))
    }

    /// The chain that joined.
    pub fn chain(&self) -> Asset {
        self.block.chain
    }

    /// The proven join.
    pub fn join(&self) -> Option<&Join> {
        self.block.join.as_ref().filter(|join| join.seq == self.seq)
    }

    /// Digest of the last block, if every block builds on the one before.
    pub fn tip(&self) -> Option<Digest> {
        self.headers.iter().try_fold(self.block.digest(), |below, header| {
            (header.chain == self.block.chain && header.parent == below).then(|| header.digest())
        })
    }
}
