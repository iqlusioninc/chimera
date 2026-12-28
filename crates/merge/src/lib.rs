//! Example application: merged blocks on demand.
//!
//! Each chain runs its own Commonware Simplex consensus over its own accounts. When a user asks
//! both chains for a merge:
//!
//! 1. Each chain finalizes a [`Join`](tx::Join) of the programs that wait. It charges for them, locks
//!    the accounts they touch and records their balances. Every other account keeps working.
//! 2. A finalized join makes validators connect to the other chain's validators and start one
//!    heterogeneous Paxos block in the lane.
//! 3. That block runs the programs that both chains joined over their locked accounts, one after the
//!    other. Either every step of a program succeeds or it changes nothing, so it can do what
//!    neither chain could validate alone.
//! 4. Each chain applies its half in its next block and unlocks. The extra connections close.
//!
//! If the partner never joins, the lane decides to abort and the accounts unlock. A chain needs
//! only its own quorum for that. It keeps the [`Fee`](tx::Fee) either way, so locking is not free.
//!
//! Chains that share few validators cannot always abort alone. They can settle a merge in their own blocks
//! if the shared validators stop, see [`Exit`](tx::Exit).
//!
//! Assets can cross to the other chain, which also has a swap pool and a lending market for them.
//! See [`market`]. A program that needs just one chain runs there without a merge.
//!
//! Only chain A's quorum can certify A's balances, and programs cannot create assets. A captured
//! partner can lie about its own accounts but cannot mint the other chain's asset, or return more
//! of it than went there.
//!
//! Two rollups on the same L1 can use all of this, see [`rollup`].
//!
//! [`Validator`](validator::Validator) runs on any Commonware runtime and network. [`sim`] runs
//! a whole network in one process, and the `chimera-node` crate runs real ones.

pub mod base;
pub mod calls;
pub mod demand;
pub mod eth;
pub mod evm;
pub mod market;
pub mod merger;
pub mod rollup;
#[cfg(test)]
mod settling;
pub mod sim;
pub mod simulate;
pub mod state;
pub mod sync;
#[cfg(test)]
mod trace;
pub mod tx;
pub mod validator;

#[cfg(test)]
mod across;
#[cfg(test)]
mod asked;
#[cfg(test)]
mod called;
