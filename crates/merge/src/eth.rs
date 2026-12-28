//! Transactions that ordinary Ethereum wallets sign, and what wallets ask about later.
//!
//! A wallet signs with ECDSA, which a quantum computer could forge, unlike everything else here. So only
//! chains whose [`Rules`](crate::evm::Rules) say so accept such transactions, and they can only spend what
//! belongs to the wallet's own address. Wallets take no part in merged programs, since those need the
//! signature of a [`User`](crate::tx::User), but anyone can pay them.
use crate::{
    evm::{Address, BLOCK_GAS, Call, Done, MAX_DATA, told},
    state::State,
    tx::{Block, UserId},
};
use alloy_rlp::{Encodable as _, Header};
use bytes::{Buf as _, BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, RangeCfg, Read, Write};
use commonware_cryptography::sha256::Digest;
use revm::{
    precompile::secp256k1::ecrecover,
    primitives::{B256, FixedBytes, keccak256},
};
use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

/// Most bytes of a signed transaction.
const MAX_RAW: usize = MAX_DATA + 32 * 1024;
/// Transactions that can wait for a block.
const MAX_POOL: usize = 4096;
/// Most waiting transactions of one wallet.
const MAX_QUEUE: u64 = 64;
/// Blocks that a validator remembers for wallets, and most bytes of them.
const MAX_PAST: (usize, usize) = (50_000, 64 << 20);
/// Half the order of the curve. Larger values of `s` would allow a second signature for each one.
const HALF_ORDER: [u8; 32] = [
    0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0x5d, 0x57, 0x6e, 0x73, 0x57, 0xa4, 0x50, 0x1d, 0xdf, 0xe9, 0x2f, 0x46, 0x68, 0x1b, 0x20, 0xa0,
];

/// Addresses and storage that a transaction announces, see EIP-2930.
pub type AccessList = Vec<(Address, Vec<[u8; 32]>)>;

/// A signed transaction of type 0 (with a chain id), 1 or 2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transaction {
    raw: Bytes,
    /// Identifies it.
    pub hash: Digest,
    /// What the wallet signed.
    signed: B256,
    /// Its type.
    pub kind: u8,
    /// The chain it is for.
    pub chain_id: u64,
    /// How many transactions the wallet sent before.
    pub nonce: u64,
    /// Most that it pays for a unit of gas.
    pub max_fee: u128,
    /// What it offers on top of the chain's price.
    pub tip: u128,
    /// Most gas that it can use.
    pub gas: u64,
    /// The account to call, or `None` to create a contract.
    pub to: Option<Address>,
    /// Ether to send along.
    pub value: u64,
    /// Input, or the code that creates the contract.
    pub data: Bytes,
    /// What it announces.
    pub access: AccessList,
    /// Which of two keys signed it.
    pub parity: bool,
    /// First half of the signature.
    pub r: [u8; 32],
    /// Second half of the signature.
    pub s: [u8; 32],
}

/// Reads a string.
fn string<'a>(buf: &mut &'a [u8]) -> Result<&'a [u8], &'static str> {
    Header::decode_bytes(buf, false).map_err(|_| "malformed transaction")
}

/// Reads a list.
fn list<'a>(buf: &mut &'a [u8]) -> Result<&'a [u8], &'static str> {
    Header::decode_bytes(buf, true).map_err(|_| "malformed transaction")
}

/// Reads a number of at most this many bytes.
fn number<const N: usize>(buf: &mut &[u8]) -> Result<[u8; N], &'static str> {
    let digits = string(buf)?;
    if digits.first() == Some(&0) {
        return Err("malformed transaction");
    }
    let mut number = [0; N];
    let start = N.checked_sub(digits.len()).ok_or("a number in the transaction is too large")?;
    number[start..].copy_from_slice(digits);
    Ok(number)
}

fn exact<const N: usize>(bytes: &[u8]) -> Result<[u8; N], &'static str> {
    bytes.try_into().map_err(|_| "malformed transaction")
}

/// Encodes a list from its encoded items.
fn wrap(kind: Option<u8>, items: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = kind.into_iter().collect();
    Header { list: true, payload_length: items.len() }.encode(&mut out);
    out.extend(items);
    out
}

impl Transaction {
    /// Reads what a wallet sends. Does not check the signature, see [`Self::sender`].
    pub fn parse(raw: Bytes) -> Result<Self, &'static str> {
        if raw.len() > MAX_RAW {
            return Err("oversized data");
        }
        let kind = match raw.first() {
            Some(1) => 1,
            Some(2) => 2,
            Some(0xc0..) => 0,
            _ => return Err("transaction type not supported"),
        };
        let mut outer = &raw[usize::from(kind > 0)..];
        let mut rest = list(&mut outer)?;
        if outer.has_remaining() {
            return Err("malformed transaction");
        }
        let items = rest;
        let word = |buf: &mut &[u8]| number::<8>(buf).map(u64::from_be_bytes);
        let mut chain_id = if kind > 0 { word(&mut rest)? } else { 0 };
        let nonce = word(&mut rest)?;
        let fee = |buf: &mut &[u8]| number::<16>(buf).map(u128::from_be_bytes);
        let tip = fee(&mut rest)?;
        let max_fee = if kind == 2 { fee(&mut rest)? } else { tip };
        let gas = word(&mut rest)?;
        let to = match string(&mut rest)? {
            [] => None,
            to => Some(exact(to)?),
        };
        // No account has more than that.
        let value = u128::from_be_bytes(number::<16>(&mut rest)?);
        let value = value.try_into().map_err(|_| "insufficient funds for gas * price + value")?;
        let data = string(&mut rest)?;
        if data.len() > MAX_DATA {
            return Err("oversized data");
        }
        let data = raw.slice_ref(data);
        let mut access = AccessList::new();
        if kind > 0 {
            let mut entries = list(&mut rest)?;
            while !entries.is_empty() {
                let mut entry = list(&mut entries)?;
                let (address, mut words) = (exact(string(&mut entry)?)?, list(&mut entry)?);
                let mut places = Vec::new();
                while !words.is_empty() {
                    places.push(exact(string(&mut words)?)?);
                }
                if !entry.is_empty() {
                    return Err("malformed transaction");
                }
                access.push((address, places));
            }
        }
        let mut terms = items[..items.len() - rest.len()].to_vec();
        let v = word(&mut rest)?;
        let parity = if kind > 0 {
            v
        } else {
            // Without a chain id, others could repeat it on another chain.
            let v = v.checked_sub(35).ok_or("only replay-protected transactions are allowed")?;
            chain_id = v / 2;
            (chain_id, 0u8, 0u8).encode_items(&mut terms);
            v % 2
        };
        if parity > 1 {
            return Err("invalid signature");
        }
        let (r, s) = (number(&mut rest)?, number(&mut rest)?);
        if !rest.is_empty() {
            return Err("malformed transaction");
        }
        if s > HALF_ORDER {
            return Err("invalid signature");
        }
        let signed = keccak256(wrap((kind > 0).then_some(kind), &terms));
        let hash = Digest::from(keccak256(&raw).0);
        let parity = parity == 1;
        Ok(Self {
            raw,
            hash,
            signed,
            kind,
            chain_id,
            nonce,
            max_fee,
            tip,
            gas,
            to,
            value,
            data,
            access,
            parity,
            r,
            s,
        })
    }

    /// The wallet that signed it. Takes a while.
    pub fn sender(&self) -> Option<Address> {
        let signature = FixedBytes::<64>::from_slice(&[self.r, self.s].concat());
        let word = ecrecover(&signature, self.parity.into(), &self.signed).ok()?;
        word[12..].try_into().ok()
    }

    /// What it pays for a unit of gas on a chain that asks for this much, or `None` if that is too little.
    pub fn price(&self, asks: u64) -> Option<u64> {
        let price = self.max_fee.min(self.tip.saturating_add(asks.into()));
        price.try_into().ok().filter(|price| *price >= asks && self.tip <= self.max_fee)
    }

    /// What it does, if this wallet signed it.
    pub(crate) fn call(&self, from: Address) -> Call {
        Call {
            from: UserId::wallet(from),
            to: self.to,
            value: self.value,
            gas: self.gas,
            data: self.data.clone(),
            access: self.access.clone(),
        }
    }
}

/// Appends numbers to an encoded list.
trait EncodeItems {
    fn encode_items(&self, out: &mut Vec<u8>);
}

impl EncodeItems for (u64, u8, u8) {
    fn encode_items(&self, out: &mut Vec<u8>) {
        self.0.encode(out);
        self.1.encode(out);
        self.2.encode(out);
    }
}

// The rest follows from what the wallet sent.
impl Write for Transaction {
    fn write(&self, buf: &mut impl BufMut) {
        self.raw.write(buf);
    }
}

impl EncodeSize for Transaction {
    fn encode_size(&self) -> usize {
        self.raw.encode_size()
    }
}

impl Read for Transaction {
    type Cfg = ();
    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let raw = Bytes::read_cfg(buf, &RangeCfg::from(..=MAX_RAW))?;
        Self::parse(raw).map_err(|error| Error::Invalid("Transaction", error))
    }
}

/// Transactions of wallets that wait for a block, by wallet and nonce. The refusals have the words that
/// wallets look for.
#[derive(Clone, Debug, Default)]
pub struct Pool(BTreeMap<(Address, u64), Arc<Transaction>>);

impl Pool {
    /// Adds a transaction that may run after the ones before it.
    pub fn add(&mut self, state: &State, tx: Transaction) -> Result<(), &'static str> {
        let evm = state.evm.as_ref().filter(|evm| evm.rules.wallets);
        let evm = evm.ok_or("this chain takes no transactions from wallets")?;
        if tx.chain_id != evm.rules.chain_id {
            return Err("invalid chain id for signer");
        }
        if tx.gas > BLOCK_GAS {
            return Err("exceeds block gas limit");
        }
        if tx.tip > tx.max_fee {
            return Err("max priority fee per gas higher than max fee per gas");
        }
        let asks = evm.rules.gas_price;
        let price = tx.price(asks).ok_or("transaction underpriced")?;
        let from = tx.sender().ok_or("invalid signature")?;
        let next = evm.nonce(&from);
        if tx.nonce < next {
            return Err("nonce too low");
        }
        if tx.nonce - next >= MAX_QUEUE {
            return Err("nonce too high");
        }
        if !evm.affords(&tx.call(from), price) {
            return Err("insufficient funds for gas * price + value");
        }
        let key = (from, tx.nonce);
        if let Some(old) = self.0.get(&key) {
            if old.hash == tx.hash {
                return Err("already known");
            }
            let old = old.price(asks).unwrap_or(0);
            if price < old.saturating_add((old / 10).max(1)) {
                return Err("replacement transaction underpriced");
            }
        } else if self.0.len() >= MAX_POOL {
            // The worst price makes room for a better one.
            let worst = self.0.iter().map(|(key, tx)| (tx.price(asks), *key)).min();
            let (lowest, worst) = worst.expect("not empty");
            if Some(price) <= lowest {
                return Err("txpool is full");
            }
            self.0.remove(&worst);
        }
        self.0.insert(key, Arc::new(tx));
        Ok(())
    }

    /// Drops transactions that ran, or cannot be paid any more.
    pub(crate) fn update(&mut self, state: &State) {
        let Some(evm) = &state.evm else { return };
        self.0.retain(|(from, nonce), tx| {
            let price = tx.price(evm.rules.gas_price);
            *nonce >= evm.nonce(from) && price.is_some_and(|p| evm.affords(&tx.call(*from), p))
        });
    }

    pub(crate) fn remove(&mut self, from: Address, nonce: u64, hash: &Digest) {
        if self.0.get(&(from, nonce)).is_some_and(|tx| tx.hash == *hash) {
            self.0.remove(&(from, nonce));
        }
    }

    /// The wallet's transaction with this nonce.
    pub(crate) fn get(&self, from: Address, nonce: u64) -> Option<&Arc<Transaction>> {
        self.0.get(&(from, nonce))
    }

    /// All of them.
    pub fn iter(&self) -> impl Iterator<Item = (Address, &Transaction)> {
        self.0.iter().map(|((from, _), tx)| (*from, tx.as_ref()))
    }

    /// The wallets that have any.
    pub(crate) fn wallets(&self) -> Vec<Address> {
        let mut wallets: Vec<_> = self.0.keys().map(|(from, _)| *from).collect();
        wallets.dedup();
        wallets
    }

    /// The nonce after the wallet's waiting transactions, if the next one is `next`.
    pub fn next(&self, from: Address, next: u64) -> u64 {
        (next..).find(|nonce| !self.0.contains_key(&(from, *nonce))).unwrap_or(next)
    }
}

/// Who asked for a transaction in a block.
#[derive(Clone, Debug)]
pub enum Origin {
    /// A program did, see [`Op::Evm`](crate::tx::Op::Evm).
    Program(Call),
    /// A wallet signed it.
    Wallet(Transaction),
    /// The chain itself, for a call of a merged program that took effect, or to tell someone who agreed to a
    /// program how that ended.
    Chain(Call),
}

/// A finalized block as wallets see it.
#[derive(Clone, Debug)]
pub struct PastBlock {
    /// Its height.
    pub height: u64,
    /// Its digest.
    pub digest: Digest,
    /// Digest of the block below.
    pub parent: Digest,
    /// Its time, in milliseconds since 1970.
    pub time: u64,
    /// Size of its encoding.
    pub size: usize,
    /// Its EVM transactions in order, and what they did.
    pub transactions: Vec<(Origin, Done)>,
}

/// Recent blocks. Validators do not agree on how far back it goes: it starts over with a restart from a
/// saved state, or after a state sync.
#[derive(Debug, Default)]
pub struct Past {
    blocks: BTreeMap<u64, Arc<PastBlock>>,
    heights: HashMap<Digest, u64>,
    /// Block and index of each transaction.
    places: HashMap<Digest, (u64, usize)>,
    bytes: usize,
}

impl Past {
    /// Adds a finalized block, with the state after it.
    pub(crate) fn add(&mut self, block: &Block, state: &State) {
        let Some(evm) = &state.evm else { return };
        let programs = block.calls.iter().filter_map(|c| Some((c.id(), Origin::Program(c.evm()?))));
        let wallets = block.ethereum.iter().map(|tx| (tx.hash, Origin::Wallet(tx.clone())));
        let calls = evm.merged.iter().zip(&evm.results);
        let calls =
            calls.filter_map(|(op, done)| Some((done.id, Origin::Chain(op.transaction()?))));
        let mut origins: HashMap<_, _> = programs.chain(wallets).chain(calls).collect();
        let done = evm.results.iter();
        let transactions = done.filter_map(|done| {
            let origin = origins.remove(&done.id).or_else(|| told(done).map(Origin::Chain))?;
            Some((origin, done.clone()))
        });
        let transactions: Vec<_> = transactions.collect();
        let (height, digest) = (block.height, block.digest());
        for (i, (_, done)) in transactions.iter().enumerate() {
            self.places.insert(done.id, (height, i));
        }
        self.heights.insert(digest, height);
        let (parent, time, size) = (block.parent, block.time, block.encode_size());
        let past = PastBlock { height, digest, parent, time, size, transactions };
        self.bytes += past.weight();
        self.blocks.insert(height, Arc::new(past));
        while self.blocks.len() > MAX_PAST.0 || (self.bytes > MAX_PAST.1 && self.blocks.len() > 1) {
            let (_, old) = self.blocks.pop_first().expect("not empty");
            self.bytes -= old.weight();
            self.heights.remove(&old.digest);
            for (_, done) in &old.transactions {
                self.places.remove(&done.id);
            }
        }
    }

    /// Forgets the blocks above this height, because the chain gave them up.
    pub(crate) fn undo(&mut self, height: u64) {
        for old in self.blocks.split_off(&height.saturating_add(1)).into_values() {
            self.bytes -= old.weight();
            self.heights.remove(&old.digest);
            for (_, done) in &old.transactions {
                self.places.remove(&done.id);
            }
        }
    }

    /// The block at this height.
    pub fn block(&self, height: u64) -> Option<&Arc<PastBlock>> {
        self.blocks.get(&height)
    }

    /// The block with this digest.
    pub fn find(&self, digest: &Digest) -> Option<&Arc<PastBlock>> {
        self.block(*self.heights.get(digest)?)
    }

    /// The block with this transaction, and its index there. A program's transaction has the program's id.
    pub fn transaction(&self, id: &Digest) -> Option<(&Arc<PastBlock>, usize)> {
        let (height, index) = self.places.get(id)?;
        Some((self.block(*height)?, *index))
    }

    /// The height from which on no block is missing.
    pub fn since(&self) -> Option<u64> {
        let mut heights = self.blocks.keys().rev();
        let last = *heights.next()?;
        Some(heights.zip((0..last).rev()).take_while(|(a, b)| *a == b).last().map_or(last, |x| x.1))
    }
}

impl PastBlock {
    fn weight(&self) -> usize {
        let logs = self.transactions.iter().map(|(_, done)| done.encode_size());
        256 + self.size + logs.sum::<usize>()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        evm::{FEES, MARKET, RELAY, Rules, SYSTEM},
        market::{Contracts, Slot, genesis},
        state::Refusal,
        tx::{Asset, Transfer, User as _},
    };
    use chimera_lane::keys::PrivateKey;
    use commonware_codec::{Decode as _, DecodeExt as _};
    use commonware_cryptography::Signer as _;
    use commonware_formatting::from_hex;
    use k256::ecdsa::SigningKey;

    pub(crate) const CHAIN_ID: u64 = 77;
    pub(crate) const GAS: u64 = 100_000;

    /// What a transaction says besides its signature.
    #[derive(Clone)]
    pub(crate) struct Terms {
        pub kind: u8,
        pub chain_id: u64,
        pub nonce: u64,
        pub tip: u128,
        pub max_fee: u128,
        pub gas: u64,
        pub to: Option<Address>,
        pub value: u64,
        pub data: Vec<u8>,
        pub access: AccessList,
    }

    impl Terms {
        pub(crate) fn pay(nonce: u64, to: Address, value: u64) -> Self {
            let (chain_id, to, data, access) = (CHAIN_ID, Some(to), vec![], vec![]);
            Self { kind: 2, chain_id, nonce, tip: 0, max_fee: 1, gas: GAS, to, value, data, access }
        }

        /// The encoded items without a signature.
        fn items(&self) -> Vec<u8> {
            let mut out = Vec::new();
            if self.kind > 0 {
                self.chain_id.encode(&mut out);
            }
            self.nonce.encode(&mut out);
            if self.kind == 2 {
                self.tip.encode(&mut out);
            }
            self.max_fee.encode(&mut out);
            self.gas.encode(&mut out);
            self.to.as_ref().map_or(&[][..], |to| to).encode(&mut out);
            self.value.encode(&mut out);
            self.data.as_slice().encode(&mut out);
            if self.kind > 0 {
                let entries = self.access.iter().flat_map(|(address, places)| {
                    let words = places.iter().flat_map(|word| [&[0xa0][..], word].concat());
                    let words = wrap(None, &words.collect::<Vec<_>>());
                    wrap(None, &[&[0x94], &address[..], &words].concat())
                });
                out.extend(wrap(None, &entries.collect::<Vec<_>>()));
            }
            out
        }

        /// What a wallet would send.
        pub(crate) fn raw(&self, key: &SigningKey) -> Bytes {
            let kind = (self.kind > 0).then_some(self.kind);
            let mut terms = self.items();
            if self.kind == 0 {
                (self.chain_id, 0u8, 0u8).encode_items(&mut terms);
            }
            let hash = keccak256(wrap(kind, &terms));
            let (signature, id) = key.sign_prehash_recoverable(hash.as_slice()).unwrap();
            let parity = u64::from(id.is_y_odd());
            let v = if self.kind > 0 { parity } else { 35 + 2 * self.chain_id + parity };
            let mut items = self.items();
            v.encode(&mut items);
            for half in signature.to_bytes().chunks(32) {
                let start = half.iter().position(|x| *x > 0).unwrap();
                half[start..].encode(&mut items);
            }
            wrap(kind, &items).into()
        }

        pub(crate) fn sign(&self, key: &SigningKey) -> Transaction {
            Transaction::parse(self.raw(key)).unwrap()
        }
    }

    pub(crate) fn wallet(seed: u8) -> (SigningKey, Address) {
        let key = SigningKey::from_slice(&[seed; 32]).unwrap();
        let point = key.verifying_key().to_encoded_point(false);
        let hash = keccak256(&point.as_bytes()[1..]);
        (key, hash[12..].try_into().unwrap())
    }

    pub(crate) fn contracts(gas_price: u64) -> Contracts {
        let rules = Rules { gas_price, chain_id: CHAIN_ID, wallets: true };
        Contracts { reserves: [500_000, 400_000], evm: Some(rules), ..Contracts::default() }
    }

    /// Chain B, where gas costs 1 and wallets 1 and 2 have a million each.
    fn chain() -> State {
        let purse = [1, 2].map(|seed| (UserId::wallet(wallet(seed).1), 1_000_000));
        let accounts = [BTreeMap::new(), purse.into()];
        let [_, b] = genesis(&accounts, &[Contracts::default(), contracts(1)]).unwrap();
        b
    }

    fn has(state: &State, address: Address) -> u64 {
        state.balance(&UserId::wallet(address))
    }

    #[test]
    fn known_transactions_are_understood() {
        use commonware_codec::Encode as _;
        // The example in EIP-155.
        let raw = "f86c098504a817c800825208943535353535353535353535353535353535353535880de0b6b3a764\
                   00008025a028ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276a067cbe\
                   9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83";
        let tx = Transaction::parse(from_hex(raw).unwrap().into()).unwrap();
        assert_eq!((tx.kind, tx.chain_id, tx.nonce, tx.gas), (0, 1, 9, 21_000));
        assert_eq!((tx.max_fee, tx.value), (20_000_000_000, 1_000_000_000_000_000_000));
        assert_eq!(tx.to, Some([0x35; 20]));
        let signer = from_hex("9d8a62f656a8d1615c1294fd71e9cfb3e4855a4f").unwrap();
        assert_eq!(tx.sender().unwrap().to_vec(), signer);
        assert_eq!(Transaction::decode(tx.encode()).unwrap(), tx);
    }

    #[test]
    fn only_exact_encodings_count() {
        let (key, address) = wallet(1);
        for kind in 0..3 {
            let terms = Terms { kind, data: vec![1, 2, 3], ..Terms::pay(5, [9; 20], 7) };
            let raw = terms.raw(&key);
            let tx = Transaction::parse(raw.clone()).unwrap();
            assert_eq!(tx.sender(), Some(address));
            assert_eq!((tx.kind, tx.chain_id, tx.nonce, tx.value), (kind, CHAIN_ID, 5, 7));
            assert_eq!(tx.data.as_ref(), [1, 2, 3]);
            // Whoever changes any bit gets nothing, or another sender.
            for bit in 0..8 * raw.len() {
                let mut other = raw.to_vec();
                other[bit / 8] ^= 1 << (bit % 8);
                if let Ok(other) = Transaction::parse(other.into()) {
                    assert_ne!(other.sender(), Some(address), "type {kind}, bit {bit}");
                }
            }
            for raw in [[&raw[..], &[0]].concat(), raw[..raw.len() - 1].to_vec()] {
                assert!(Transaction::parse(raw.into()).is_err());
            }
        }
        // Another item at the end would give the same transaction another hash.
        for kind in 0..3 {
            let raw = Terms { kind, ..Terms::pay(5, [9; 20], 7) }.raw(&key);
            let start = usize::from(kind > 0);
            let items = list(&mut &raw[start..]).unwrap();
            let same = wrap((kind > 0).then_some(kind), items);
            assert_eq!(same, raw);
            let more = wrap((kind > 0).then_some(kind), &[items, &[0x80]].concat());
            assert_eq!(Transaction::parse(more.into()), Err("malformed transaction"));
        }
        // From before chain ids, when v was 27 or 28.
        let mut items = Terms { kind: 0, ..Terms::pay(0, [9; 20], 1) }.items();
        items.extend([27, 1, 1]);
        let error = Err("only replay-protected transactions are allowed");
        assert_eq!(Transaction::parse(wrap(None, &items).into()), error);
        // The same signature the other way around: the order minus s.
        let tx = Terms::pay(0, [9; 20], 1).sign(&key);
        let (raw, s) = (tx.raw.to_vec(), k256::Scalar::from_repr(tx.s.into()).unwrap());
        let mut other = raw[..raw.len() - 32].to_vec();
        other.extend(s.negate().to_bytes());
        let parity = raw.len() - 67;
        assert!(raw[parity] == 1 || raw[parity] == 0x80);
        other[parity] ^= 0x81;
        assert_eq!(Transaction::parse(other.into()), Err("invalid signature"));
    }

    use k256::elliptic_curve::PrimeField as _;

    #[test]
    fn wallets_spend_their_own_ether() {
        use commonware_codec::Encode as _;
        let mut state = chain();
        let ((key, one), (_, two)) = (wallet(1), wallet(2));
        let total = state.holdings(Asset::B, Asset::B);
        let tx = Terms { tip: 2, max_fee: 9, ..Terms::pay(0, two, 500) }.sign(&key);
        assert!(state.begin(Asset::B, 1));
        assert_eq!(state.ethereum(&tx), Ok(()));
        // The chain's price and the tip.
        assert_eq!(has(&state, one), 1_000_000 - 500 - 3 * 21_000);
        assert_eq!(has(&state, two), 1_000_500);
        assert_eq!(state.get(&Slot::Fees), 3 * 21_000);
        assert_eq!(state.holdings(Asset::B, Asset::B), total);
        let evm = state.evm.as_ref().unwrap();
        assert_eq!((evm.nonce(&one), evm.results.len()), (1, 1));
        let done = &evm.results[0];
        assert_eq!((done.id, done.from, done.nonce, done.price), (tx.hash, one, 0, 3));
        assert!(done.receipt.ran && done.receipt.gas == 21_000);
        assert_eq!(State::decode_cfg(state.encode(), &()).unwrap(), state);

        // It runs once, in order, and not for others.
        let before = state.clone();
        assert_eq!(state.ethereum(&tx), Err(Refusal::Repeated));
        let refused = |state: &mut State, terms: Terms| state.ethereum(&terms.sign(&key));
        assert_eq!(refused(&mut state, Terms::pay(2, two, 1)), Err(Refusal::Early));
        let next = Terms::pay(1, two, 1);
        for bad in [
            Terms { chain_id: CHAIN_ID + 1, ..next.clone() },
            Terms { max_fee: 0, ..next.clone() },
            Terms { tip: 2, ..next.clone() },
            Terms { value: 1_000_000, ..next.clone() },
            Terms { gas: 20_000, ..next.clone() },
            Terms { gas: BLOCK_GAS + 1, ..next.clone() },
        ] {
            assert_eq!(refused(&mut state, bad), Err(Refusal::Failed));
        }
        state.locks.insert(Slot::Native(UserId::wallet(two)));
        assert_eq!(refused(&mut state, next.clone()), Err(Refusal::Locked));
        state.locks.clear();
        assert_eq!(state, before);
        // Only where the chain allows it.
        state.evm.as_mut().unwrap().rules.wallets = false;
        assert_eq!(refused(&mut state, next.clone()), Err(Refusal::Failed));
        state.evm.as_mut().unwrap().rules.wallets = true;
        assert_eq!(refused(&mut state, next), Ok(()));
        assert!(state.begin(Asset::B, 2));
        assert!(state.evm.as_ref().unwrap().results.is_empty());
    }

    #[test]
    fn wallets_announce_what_they_use_and_pay_for_it() {
        let mut state = chain();
        // Whoever only got ether from others has an address of their own once they send something.
        let (key, three) = wallet(3);
        state.set([(Slot::Native(UserId::wallet(three)), 200_000)]);
        assert!(!state.users().contains(&UserId::wallet(three)));
        let access = vec![([7; 20], vec![[1; 32], [2; 32]]), ([8; 20], vec![])];
        let tx = Terms { access: access.clone(), ..Terms::pay(0, [9; 20], 1) }.sign(&key);
        assert_eq!((tx.sender(), &tx.access), (Some(three), &access));
        assert_eq!(state.ethereum(&tx), Ok(()));
        let gas = state.evm.as_ref().unwrap().results[0].receipt.gas;
        assert_eq!(gas, 21_000 + 2 * 2400 + 2 * 1900);
        assert!(state.users().contains(&UserId::wallet(three)));
    }

    #[test]
    fn wallets_trade_and_leave_events() {
        let mut state = chain();
        let (key, one) = wallet(1);
        // Sells 1000 ether for at least 1 of the token.
        let selector = &keccak256(b"sellEther(uint256)")[..4];
        let data = [selector, &[0; 31], &[1]].concat();
        let tx = Terms { data, ..Terms::pay(0, MARKET, 1000) }.sign(&key);
        assert_eq!(state.ethereum(&tx), Ok(()));
        let bought = state.get(&Slot::Bridged(UserId::wallet(one)));
        assert!(bought > 1200 && bought < 1250, "{bought}");
        let done = &state.evm.as_ref().unwrap().results[0];
        assert!(done.receipt.ran);
        let [log] = done.logs.as_slice() else { panic!("one event") };
        assert_eq!(log.address, MARKET);
        assert_eq!(log.topics[0], keccak256(b"Transfer(address,address,uint256)").0);
        assert_eq!(log.topics[2][12..], one);
        assert_eq!(log.data[24..], bought.to_be_bytes());
        assert!(state.users().contains(&UserId::wallet(one)));
        // A failed one pays, and leaves none. This one reports something before it fails.
        let data = vec![0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0xfd];
        let bad = Terms { to: None, data, ..Terms::pay(1, MARKET, 0) }.sign(&key);
        assert_eq!(state.ethereum(&bad), Ok(()));
        let done = &state.evm.as_ref().unwrap().results[1];
        assert!(!done.receipt.ran && done.logs.is_empty());
        let bad = Terms { data: vec![1, 2, 3, 4], ..Terms::pay(2, MARKET, 0) }.sign(&key);
        assert_eq!(state.ethereum(&bad), Ok(()));
        let done = &state.evm.as_ref().unwrap().results[2];
        assert!(!done.receipt.ran && done.receipt.gas > 21_000 && done.logs.is_empty());
    }

    #[test]
    fn anyone_can_pay_a_wallet_but_not_the_fee_account() {
        let user = PrivateKey::from_seed(1);
        let accounts = [BTreeMap::new(), [(user.id(), 100)].into()];
        let with = [Contracts::default(), contracts(1)];
        let [_, mut state] = genesis(&accounts, &with).unwrap();
        let _ = user.public_key();
        let to = UserId::wallet(wallet(3).1);
        assert!(state.transfer(Asset::B, &Transfer::sign(&user, Asset::B, &to, 40, 0)));
        assert_eq!(state.balance(&to), 40);
        for address in [FEES, MARKET, SYSTEM, RELAY] {
            let to = UserId::wallet(address);
            let before = state.clone();
            assert!(!state.transfer(Asset::B, &Transfer::sign(&user, Asset::B, &to, 40, 1)));
            assert_eq!(state, before);
        }
    }

    #[test]
    fn the_pool_keeps_what_can_run() {
        let mut state = chain();
        let mut pool = Pool::default();
        let ((key, one), (_, two)) = (wallet(1), wallet(2));
        let pay = |nonce| Terms { max_fee: 5, tip: 4, ..Terms::pay(nonce, two, 1) };
        let mut add = |state: &State, terms: Terms| pool.add(state, terms.sign(&key));
        assert_eq!(add(&state, pay(0)), Ok(()));
        assert_eq!(add(&state, pay(0)), Err("already known"));
        assert_eq!(add(&state, pay(1)), Ok(()));
        assert_eq!(add(&state, pay(3)), Ok(()));
        let faster = |x: u128| Terms { max_fee: 5 + x, tip: 4 + x, ..pay(0) };
        for low in [Terms { value: 2, ..pay(0) }, Terms { max_fee: 9, ..pay(0) }] {
            assert_eq!(add(&state, low), Err("replacement transaction underpriced"));
        }
        assert_eq!(add(&state, faster(1)), Ok(()));
        for (bad, why) in [
            (pay(MAX_QUEUE), "nonce too high"),
            (Terms { chain_id: 1, ..pay(2) }, "invalid chain id for signer"),
            (Terms { max_fee: 0, tip: 0, ..pay(2) }, "transaction underpriced"),
            (Terms { value: 1_000_000, ..pay(2) }, "insufficient funds for gas * price + value"),
            (Terms { gas: BLOCK_GAS + 1, ..pay(2) }, "exceeds block gas limit"),
            (
                Terms { max_fee: 3, ..pay(2) },
                "max priority fee per gas higher than max fee per gas",
            ),
        ] {
            assert_eq!(add(&state, bad), Err(why));
        }
        assert_eq!((pool.next(one, 0), pool.next(one, 2), pool.next(two, 0)), (2, 2, 0));
        assert_eq!(pool.wallets(), [one]);

        assert_eq!(state.ethereum(&faster(1).sign(&key)), Ok(()));
        pool.update(&state);
        assert_eq!(pool.iter().map(|(_, tx)| tx.nonce).collect::<Vec<_>>(), [1, 3]);
        assert_eq!(pool.add(&state, pay(0).sign(&key)), Err("nonce too low"));
        state.set([(Slot::Native(UserId::wallet(one)), 5)]);
        pool.update(&state);
        assert_eq!(pool.iter().count(), 0, "nobody pays for them");
    }

    #[test]
    fn a_full_pool_drops_the_worst_price() {
        let mut state = chain();
        let two = wallet(2).1;
        let mut pool = Pool::default();
        // Different senders need different keys, so fill it with copies of one.
        let (key, one) = wallet(1);
        let cheap = Arc::new(Terms { max_fee: 2, tip: 1, ..Terms::pay(0, two, 1) }.sign(&key));
        for i in 0..MAX_POOL as u64 {
            pool.0.insert(([7; 20], i), cheap.clone());
        }
        state.set([(Slot::Native(UserId::wallet(one)), 10_000_000)]);
        let offer = |tip| Terms { max_fee: 9, tip, ..Terms::pay(0, two, 1) }.sign(&key);
        assert_eq!(pool.add(&state, offer(1)), Err("txpool is full"));
        assert_eq!(pool.add(&state, offer(2)), Ok(()));
        assert_eq!(pool.0.len(), MAX_POOL);
        assert!(pool.get(one, 0).is_some() && pool.get([7; 20], 0).is_none());
    }

    #[test]
    fn the_past_goes_back_to_the_first_gap() {
        let mut past = Past::default();
        assert_eq!(past.since(), None);
        let state = chain();
        let block = |height| Block {
            chain: Asset::B,
            parent: Digest::from([0; 32]),
            height,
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
        for (height, since) in [(5, 5), (6, 5), (9, 9), (10, 9), (11, 9)] {
            past.add(&block(height), &state);
            assert_eq!(past.since(), Some(since));
        }
        assert_eq!(past.find(&block(6).digest()).unwrap().height, 6);
        // The chain gives up some.
        let bytes = past.bytes;
        past.undo(9);
        assert_eq!((past.since(), past.blocks.len(), past.heights.len()), (Some(9), 3, 3));
        assert!(past.block(10).is_none() && past.find(&block(10).digest()).is_none());
        [10, 11].into_iter().for_each(|height| past.add(&block(height), &state));
        assert_eq!(past.bytes, bytes);
        for height in 12..12 + MAX_PAST.0 as u64 {
            past.add(&block(height), &state);
        }
        assert_eq!((past.since(), past.blocks.len()), (Some(12), MAX_PAST.0));
        assert!(past.find(&block(6).digest()).is_none() && past.heights.len() == MAX_PAST.0);
    }
}
