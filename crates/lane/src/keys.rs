//! The signature scheme of validators and users: ML-DSA-65 (FIPS 204), which is believed to
//! withstand quantum computers.
//!
//! A signature has 3309 bytes and a public key 1952. A private key is stored as its 32-byte seed.
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest};
use commonware_cryptography_ml_dsa::{self as ml_dsa, MlDsa65};

/// Signs messages.
pub type PrivateKey = ml_dsa::PrivateKey<MlDsa65>;
/// Identifies a signer.
pub type PublicKey = ml_dsa::PublicKey<MlDsa65>;
/// What a signer adds to a message.
pub type Signature = ml_dsa::Signature<MlDsa65>;
/// The parameter set, for certificate schemes.
pub type Variant = MlDsa65;
/// Names a validator on the network and in certificates: the hash of its public key. Network queues
/// hold a name per message, so everyone keeps the long keys just once, next to the names.
pub type Name = Digest;

/// The name of the validator with this key.
pub fn name(key: &PublicKey) -> Name {
    Sha256::hash(&[b"chimera-validator", key.as_ref()])
}
