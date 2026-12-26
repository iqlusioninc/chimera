//! Example application: merged blocks on demand.
//!
//! Each chain runs its own Commonware Simplex consensus over its own accounts. When a user asks
//! both chains for a merge:
//!
//! 1. Each chain finalizes a [`Join`](tx::Join), which locks the accounts the program touches and
//!    records their balances. Every other account keeps working.
//! 2. A finalized join makes validators connect to the other chain's validators and start one
//!    heterogeneous Paxos block in the lane.
//! 3. That block runs the program over both chains' locked accounts. Either every step succeeds
//!    or nothing changes, so it can do what neither chain could validate alone.
//! 4. Each chain applies its half in its next block and unlocks. The extra connections close.
//!
//! If the partner never joins, the lane decides to abort and the accounts unlock. A chain needs
//! only its own quorum for that.
//!
//! Assets can cross to the other chain, which also has a swap pool and a lending market for them.
//! See [`market`]. A program that needs just one chain runs there without a merge.
//!
//! Only chain A's quorum can certify A's balances, and programs cannot create assets. A captured
//! partner can lie about its own accounts but cannot mint the other chain's asset, or return more
//! of it than went there.
//!
//! [`Validator`](validator::Validator) runs on any Commonware runtime and network. [`sim`] runs
//! a whole network in one process, and the `chimera-node` crate runs real ones.

pub mod base;
pub mod market;
pub mod merger;
pub mod sim;
pub mod state;
pub mod sync;
#[cfg(test)]
mod trace;
pub mod tx;
pub mod validator;
