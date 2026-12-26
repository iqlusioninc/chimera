use bytes::{BufMut, Bytes};
use chimera_hpaxos::Chain;
use commonware_codec::{Buf, Encode, EncodeSize, Error, RangeCfg, Read, ReadExt, Write};
use commonware_cryptography::{
    Hasher, Sha256, Signer as _, Verifier as _,
    ed25519::{PrivateKey, PublicKey, Signature},
    sha256::Digest,
};

/// Most references accepted in one message.
pub const MAX_REFS: usize = 4096;

/// Identifies one consensus instance: a height and the block it extends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Key {
    /// Lane height, starting at 1.
    pub height: u64,
    /// Digest of the block below.
    pub parent: Digest,
}

/// Digest that identifies a block and commits to all its ancestors.
pub fn block_digest(key: &Key, payload: &[u8]) -> Digest {
    let encoded = key.encode();
    Sha256::hash(&[b"chimera-block", encoded.as_ref(), payload])
}

/// What a signed message says beyond its references.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Content {
    /// A leader proposes a block.
    Proposal {
        /// Leader round.
        round: u64,
        /// Block contents.
        payload: Bytes,
    },
    /// A validator acknowledges everything it references.
    Vote,
}

/// A signed consensus message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signed {
    /// The instance it belongs to.
    pub key: Key,
    /// Index of the validator that signed it.
    pub signer: u32,
    /// Proposal or vote.
    pub content: Content,
    /// Ids of earlier messages, strictly increasing.
    pub refs: Vec<Digest>,
    /// Signature over all of the above.
    pub signature: Signature,
}

impl Signed {
    /// Signs a message.
    pub fn sign(
        namespace: &[u8],
        signer: &PrivateKey,
        index: u32,
        key: Key,
        content: Content,
        refs: Vec<Digest>,
    ) -> Self {
        let signature = signer.sign(namespace, &unsigned(&key, index, &content, &refs));
        Self { key, signer: index, content, refs, signature }
    }

    /// Checks the signature.
    pub fn verify(&self, namespace: &[u8], key: &PublicKey) -> bool {
        let bytes = unsigned(&self.key, self.signer, &self.content, &self.refs);
        key.verify(namespace, &bytes, &self.signature)
    }

    /// Digest of everything but the signature.
    pub fn id(&self) -> Digest {
        Sha256::hash(&[&unsigned(&self.key, self.signer, &self.content, &self.refs)])
    }
}

fn unsigned(key: &Key, signer: u32, content: &Content, refs: &Vec<Digest>) -> Vec<u8> {
    let mut buf = Vec::new();
    key.write(&mut buf);
    signer.write(&mut buf);
    content.write(&mut buf);
    refs.write(&mut buf);
    buf
}

/// An entry of a node's log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Record {
    /// A message that the node took in or signed.
    Message(Signed),
    /// The node continued a chain from proven application state, without the blocks below.
    Skip {
        /// The chain.
        chain: Chain,
        /// The next instance it has to decide.
        next: Key,
        /// What the application restored.
        state: Bytes,
    },
}

impl From<Signed> for Record {
    fn from(signed: Signed) -> Self {
        Self::Message(signed)
    }
}

/// A summary of what a node knows about an instance, so that peers can fill gaps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Have {
    /// The instance.
    pub key: Key,
    /// The sender's current leader round.
    pub round: u64,
    /// Messages the sender knows that nothing else it knows references.
    pub tips: Vec<Digest>,
    /// The next height each chain has to decide, as far as the sender knows. Zero for a chain
    /// that the sender does not belong to.
    pub heights: [u64; 2],
    /// Whether this answers another summary, and so needs no answer itself.
    pub reply: bool,
}

/// Everything lane nodes send each other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Packet {
    /// A consensus message.
    Message(Signed),
    /// What the sender knows.
    Have(Have),
    /// Asks for messages by id.
    Request(Key, Vec<Digest>),
    /// An item for a future block.
    Submit(Bytes),
    /// Asks for all messages from this height on, as many as the peer sends at once.
    Fetch(u64),
}

impl Write for Key {
    fn write(&self, buf: &mut impl BufMut) {
        self.height.write(buf);
        self.parent.write(buf);
    }
}

impl EncodeSize for Key {
    fn encode_size(&self) -> usize {
        self.height.encode_size() + self.parent.encode_size()
    }
}

impl Read for Key {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Self { height: u64::read(buf)?, parent: Digest::read(buf)? })
    }
}

impl Write for Content {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Proposal { round, payload } => {
                0u8.write(buf);
                round.write(buf);
                payload.write(buf);
            }
            Self::Vote => 1u8.write(buf),
        }
    }
}

impl EncodeSize for Content {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Proposal { round, payload } => round.encode_size() + payload.encode_size(),
            Self::Vote => 0,
        }
    }
}

impl Read for Content {
    /// Largest payload in bytes.
    type Cfg = usize;
    fn read_cfg(buf: &mut impl Buf, max: &usize) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Proposal {
                round: u64::read(buf)?,
                payload: Bytes::read_cfg(buf, &RangeCfg::from(..=*max))?,
            }),
            1 => Ok(Self::Vote),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

fn read_ids(buf: &mut impl Buf) -> Result<Vec<Digest>, Error> {
    Vec::read_cfg(buf, &(RangeCfg::from(..=MAX_REFS), ()))
}

impl Write for Signed {
    fn write(&self, buf: &mut impl BufMut) {
        self.key.write(buf);
        self.signer.write(buf);
        self.content.write(buf);
        self.refs.write(buf);
        self.signature.write(buf);
    }
}

impl EncodeSize for Signed {
    fn encode_size(&self) -> usize {
        self.key.encode_size()
            + self.signer.encode_size()
            + self.content.encode_size()
            + self.refs.encode_size()
            + self.signature.encode_size()
    }
}

impl Read for Signed {
    /// Largest payload in bytes.
    type Cfg = usize;
    fn read_cfg(buf: &mut impl Buf, max: &usize) -> Result<Self, Error> {
        Ok(Self {
            key: Key::read(buf)?,
            signer: u32::read(buf)?,
            content: Content::read_cfg(buf, max)?,
            refs: read_ids(buf)?,
            signature: Signature::read(buf)?,
        })
    }
}

impl Write for Record {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Message(signed) => {
                0u8.write(buf);
                signed.write(buf);
            }
            Self::Skip { chain, next, state } => {
                1u8.write(buf);
                (*chain == Chain::B).write(buf);
                next.write(buf);
                state.write(buf);
            }
        }
    }
}

impl EncodeSize for Record {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Message(signed) => signed.encode_size(),
            Self::Skip { next, state, .. } => 1 + next.encode_size() + state.encode_size(),
        }
    }
}

impl Read for Record {
    /// Largest payload in bytes.
    type Cfg = usize;
    fn read_cfg(buf: &mut impl Buf, max: &usize) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Message(Signed::read_cfg(buf, max)?)),
            1 => Ok(Self::Skip {
                chain: if bool::read(buf)? { Chain::B } else { Chain::A },
                next: Key::read(buf)?,
                state: Bytes::read_cfg(buf, &RangeCfg::from(..))?,
            }),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}

impl Write for Packet {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            Self::Message(m) => {
                0u8.write(buf);
                m.write(buf);
            }
            Self::Have(h) => {
                1u8.write(buf);
                h.key.write(buf);
                h.round.write(buf);
                h.tips.write(buf);
                h.heights.write(buf);
                h.reply.write(buf);
            }
            Self::Request(key, ids) => {
                2u8.write(buf);
                key.write(buf);
                ids.write(buf);
            }
            Self::Submit(item) => {
                3u8.write(buf);
                item.write(buf);
            }
            Self::Fetch(height) => {
                4u8.write(buf);
                height.write(buf);
            }
        }
    }
}

impl EncodeSize for Packet {
    fn encode_size(&self) -> usize {
        1 + match self {
            Self::Message(m) => m.encode_size(),
            Self::Have(h) => {
                h.key.encode_size()
                    + h.round.encode_size()
                    + h.tips.encode_size()
                    + h.heights.encode_size()
                    + h.reply.encode_size()
            }
            Self::Request(key, ids) => key.encode_size() + ids.encode_size(),
            Self::Submit(item) => item.encode_size(),
            Self::Fetch(height) => height.encode_size(),
        }
    }
}

impl Read for Packet {
    /// Largest payload in bytes.
    type Cfg = usize;
    fn read_cfg(buf: &mut impl Buf, max: &usize) -> Result<Self, Error> {
        match u8::read(buf)? {
            0 => Ok(Self::Message(Signed::read_cfg(buf, max)?)),
            1 => Ok(Self::Have(Have {
                key: Key::read(buf)?,
                round: u64::read(buf)?,
                tips: read_ids(buf)?,
                heights: <[u64; 2]>::read(buf)?,
                reply: bool::read(buf)?,
            })),
            2 => Ok(Self::Request(Key::read(buf)?, read_ids(buf)?)),
            3 => Ok(Self::Submit(Bytes::read_cfg(buf, &RangeCfg::from(..=*max))?)),
            4 => Ok(Self::Fetch(u64::read(buf)?)),
            tag => Err(Error::InvalidEnum(tag)),
        }
    }
}
