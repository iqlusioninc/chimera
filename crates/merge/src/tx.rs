//! Merge requests, base chain blocks, and what goes into a merged block.
use bytes::{BufMut, Bytes};
use chimera_lane::Chain;
use commonware_codec::{Buf, Encode, EncodeSize, Error, RangeCfg, Read, ReadExt, Write};
use commonware_consensus::simplex::{scheme::ed25519, types::Finalization};
use commonware_cryptography::{
    Hasher as _, Sha256, Signer as _, Verifier as _,
    ed25519::{PrivateKey, PublicKey, Signature},
    sha256::Digest,
};
use std::collections::BTreeMap;

/// Certificate scheme of the base chains.
pub type Scheme = ed25519::Scheme<PublicKey>;

/// Most validators in one base chain.
pub const MAX_VALIDATORS: usize = 128;
/// Most entries of each kind in a block, and most blocks in a claim.
pub const MAX_ITEMS: usize = 256;
const MAX_OPS: usize = 64;

/// A chain's native asset, or the chain itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Asset {
    /// Native to chain A.
    A,
    /// Native to chain B.
    B,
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

record!(
    /// An ordinary payment within one base chain.
    Transfer {
        /// The chain and asset.
        asset: Asset = (),
        /// Payer.
        from: PublicKey = (),
        /// Payee.
        to: PublicKey = (),
        /// Amount.
        amount: u64 = (),
        /// The payer's next nonce.
        nonce: u64 = (),
        /// The payer's signature.
        signature: Signature = (),
    }
);

/// One step of a merged program. It sees the effects of the steps before it on both chains.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    /// Moves an asset between accounts on its own chain.
    Move {
        /// The asset.
        asset: Asset,
        /// Payer.
        from: PublicKey,
        /// Payee.
        to: PublicKey,
        /// Amount.
        amount: u64,
    },
    /// Fails the whole program unless the account holds at least this much.
    Require {
        /// The asset.
        asset: Asset,
        /// Account to check.
        account: PublicKey,
        /// Smallest acceptable balance.
        at_least: u64,
    },
}

impl Write for Op {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Move { asset, from, to, amount } => {
                0u8.write(buf);
                asset.write(buf);
                from.write(buf);
                to.write(buf);
                amount.write(buf);
            }
            Self::Require { asset, account, at_least } => {
                1u8.write(buf);
                asset.write(buf);
                account.write(buf);
                at_least.write(buf);
            }
        }
    }
}

impl EncodeSize for Op {
    fn encode_size(&self) -> usize {
        match self {
            Self::Move { from, to, amount, .. } => {
                2 + from.encode_size() + to.encode_size() + amount.encode_size()
            }
            Self::Require { account, at_least, .. } => {
                2 + account.encode_size() + at_least.encode_size()
            }
        }
    }
}

impl Read for Op {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Move {
                asset: Asset::read(buf)?,
                from: PublicKey::read(buf)?,
                to: PublicKey::read(buf)?,
                amount: u64::read(buf)?,
            }),
            1 => Ok(Self::Require {
                asset: Asset::read(buf)?,
                account: PublicKey::read(buf)?,
                at_least: u64::read(buf)?,
            }),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

/// Balances of the accounts a program touches, on both chains.
pub type View = BTreeMap<(Asset, PublicKey), u64>;

record!(
    /// Asks both chains for a merged block that runs one program over their combined state.
    Request {
        /// Steps, in order.
        ops: Vec<Op> = (RangeCfg::from(1..=MAX_OPS), ()),
        /// Makes otherwise equal requests distinct.
        nonce: u64 = (),
        /// Signatures of every account the program touches, in account order.
        signatures: Vec<Signature> = (RangeCfg::from(..=2 * MAX_OPS), ()),
    }
);

record!(
    /// A chain's commitment to a merge. Its accounts stay locked until the merge is decided.
    Join {
        /// The request.
        request: Request = (),
        /// This chain's accounts and their balances at the lock, in account order.
        locked: Vec<(PublicKey, u64)> = (RangeCfg::from(1..=2 * MAX_OPS), ((), ())),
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
        /// Merged blocks up to this lane height have been applied.
        lane_height: u64 = (),
        /// Payments.
        transfers: Vec<Transfer> = (RangeCfg::from(..=MAX_ITEMS), ()),
        /// New commitments to merges.
        joins: Vec<Join> = (RangeCfg::from(..=MAX_ITEMS), ()),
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
        /// Merged blocks up to this lane height have been applied.
        lane_height: u64 = (),
        /// Digest of the transactions.
        body: Digest = (),
        /// Commits to all accounts after this block, in every so many blocks.
        state: Option<Digest> = (),
    }
);

record!(
    /// Proves that a base chain finalized a join.
    Claim {
        /// The request.
        request: Digest = (),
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
    /// Both chains joined, so run the program.
    Execute {
        /// Chain A's join.
        a: Claim,
        /// Chain B's join.
        b: Claim,
    },
    /// The partner did not join in time, so release the accounts of the chain that did.
    Abort(Claim),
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
        }
    }
}

impl EncodeSize for Merge {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Execute { a, b } => a.encode_size() + b.encode_size(),
            Self::Abort(claim) => claim.encode_size(),
        }
    }
}

impl Read for Merge {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Execute { a: Claim::read(buf)?, b: Claim::read(buf)? }),
            1 => Ok(Self::Abort(Claim::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

const NAMESPACE: &[u8] = b"chimera-merge-user";

fn terms(kind: &[u8], fields: &impl Encode) -> Vec<u8> {
    [kind, fields.encode().as_ref()].concat()
}

impl Transfer {
    /// Signs a payment.
    pub fn sign(key: &PrivateKey, asset: Asset, to: &PublicKey, amount: u64, nonce: u64) -> Self {
        let signature =
            key.sign(NAMESPACE, &terms(b"transfer", &(asset, to.clone(), amount, nonce)));
        Self { asset, from: key.public_key(), to: to.clone(), amount, nonce, signature }
    }

    /// Checks the signature.
    pub fn verify(&self) -> bool {
        let terms = terms(b"transfer", &(self.asset, self.to.clone(), self.amount, self.nonce));
        self.from.verify(NAMESPACE, &terms, &self.signature)
    }
}

impl Request {
    /// Signs a request with the key of every account it touches.
    ///
    /// # Panics
    ///
    /// If a key is missing.
    pub fn sign(ops: Vec<Op>, nonce: u64, keys: &[&PrivateKey]) -> Self {
        let mut request = Self { ops, nonce, signatures: Vec::new() };
        let terms = request.terms();
        for owner in request.owners() {
            let key = keys.iter().find(|k| k.public_key() == owner).expect("a key per account");
            request.signatures.push(key.sign(NAMESPACE, &terms));
        }
        request
    }

    fn terms(&self) -> Vec<u8> {
        terms(b"merge", &(self.ops.clone(), self.nonce))
    }

    /// Digest that identifies the request, whatever its signatures.
    pub fn id(&self) -> Digest {
        Sha256::hash(&[&self.terms()])
    }

    /// Accounts the program can touch, in order. Nothing else is locked.
    pub fn footprint(&self) -> Vec<(Asset, PublicKey)> {
        let mut accounts = Vec::new();
        for op in &self.ops {
            match op {
                Op::Move { asset, from, to, .. } => {
                    accounts.push((*asset, from.clone()));
                    accounts.push((*asset, to.clone()));
                }
                Op::Require { asset, account, .. } => accounts.push((*asset, account.clone())),
            }
        }
        accounts.sort();
        accounts.dedup();
        accounts
    }

    fn owners(&self) -> Vec<PublicKey> {
        let mut owners: Vec<_> = self.footprint().into_iter().map(|(_, owner)| owner).collect();
        owners.sort();
        owners.dedup();
        owners
    }

    /// Whether the program touches both chains and every owner agreed to have their accounts
    /// locked and changed.
    pub fn verify(&self) -> bool {
        let footprint = self.footprint();
        let (owners, terms) = (self.owners(), self.terms());
        [Asset::A, Asset::B].iter().all(|x| footprint.iter().any(|(asset, _)| asset == x))
            && owners.len() == self.signatures.len()
            && owners.iter().zip(&self.signatures).all(|(o, s)| o.verify(NAMESPACE, &terms, s))
    }

    /// Runs the program. Returns the new balances, or `None` if any step fails.
    pub fn execute(&self, mut view: View) -> Option<View> {
        for op in &self.ops {
            match op {
                Op::Move { asset, from, to, amount } => {
                    let payer = view.get_mut(&(*asset, from.clone()))?;
                    *payer = payer.checked_sub(*amount)?;
                    let payee = view.get_mut(&(*asset, to.clone()))?;
                    *payee = payee.checked_add(*amount)?;
                }
                Op::Require { asset, account, at_least } => {
                    if view.get(&(*asset, account.clone()))? < at_least {
                        return None;
                    }
                }
            }
        }
        Some(view)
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
        let body = (self.transfers.clone(), self.joins.clone()).encode();
        Header {
            chain: self.chain,
            parent: self.parent,
            height: self.height,
            lane_height: self.lane_height,
            body: Sha256::hash(&[b"chimera-merge-body", body.as_ref()]),
            state: self.state,
        }
    }

    /// Digest that identifies the block.
    pub fn digest(&self) -> Digest {
        self.header().digest()
    }
}

impl Claim {
    /// Reads just the request and the chain of an encoded claim, which come first.
    pub fn peek(encoded: &Bytes) -> Result<(Digest, Asset), Error> {
        let mut encoded = encoded.clone();
        Ok((Digest::read(&mut encoded)?, Asset::read(&mut encoded)?))
    }

    /// The chain that joined.
    pub fn chain(&self) -> Asset {
        self.block.chain
    }

    /// The proven join.
    pub fn join(&self) -> Option<&Join> {
        self.block.joins.iter().find(|j| j.request.id() == self.request)
    }

    /// Digest of the last block, if every block builds on the one before.
    pub fn tip(&self) -> Option<Digest> {
        self.headers.iter().try_fold(self.block.digest(), |below, header| {
            (header.chain == self.block.chain && header.parent == below).then(|| header.digest())
        })
    }
}
