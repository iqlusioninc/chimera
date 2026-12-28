//! Base chain blocks, and what goes into a merged block.
use crate::{
    eth::Transaction,
    tx::{Asset, Join, MAX_ITEMS, Request, Transfer, record},
};
use bytes::{BufMut, Bytes};
use chimera_lane::keys::{Name, Variant};
use chimera_lane::{Key, block_digest};
use commonware_codec::{Buf, Encode, EncodeSize, Error, RangeCfg, Read, ReadExt, Write};
use commonware_consensus::simplex::{scheme::ml_dsa, types::Finalization};
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
use std::cell::Cell;

/// Certificate scheme of the base chains.
pub type Scheme = ml_dsa::Scheme<Name, Variant>;

/// Most validators in one base chain.
pub const MAX_VALIDATORS: usize = 128;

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
