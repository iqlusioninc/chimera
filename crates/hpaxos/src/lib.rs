//! Heterogeneous Paxos for two chains whose validator sets partly overlap.
//!
//! One set of messages decides a value for both chains at once. Each chain counts only its own
//! validators, so a chain keeps deciding when the other one is down, and the other chain's
//! faults cannot make it contradict itself. The two chains decide the same value as long as few
//! enough of their *shared* validators are faulty (see [`Graph::cross_faults`]).
//!
//! Chains that share too few validators for that can use [`Graph::with_few_shared`]. Then every value
//! but one, which aborts, needs votes of enough shared validators.
//!
//! This crate is the pure state machine: no networking, clocks, signatures, or storage.
//!
//! - [`Graph`] holds the trust assumptions.
//! - [`Dag`] stores messages and derives what each one proves.
//! - [`Acceptor`] decides which message a validator signs next.
//!
//! # Protocol
//!
//! A leader proposes a value under a [`Ballot`]. Every validator answers with a vote that
//! references everything it has seen. A vote gains *depth* for a chain each time it references a
//! quorum of that chain's votes from the previous depth. A chain decides once a quorum of its
//! validators reach [`Graph::max_depth`], which is 2 for partly overlapping chains.
//!
//! The depth rule is an independent implementation of the idea in Isaac Sheff's
//! [reworked HPaxos](https://github.com/isheff/HPaxos-NRounds-Public), specialized to two chains
//! with one vote per validator. Agreement is proven for a Lean model of it in the repository's
//! `proofs` directory, and tests compare that model with this code.
#![cfg_attr(not(test), warn(clippy::unwrap_used))]

mod acceptor;
mod bits;
mod conduct;
mod dag;
mod graph;
#[cfg(test)]
mod trace;

pub use acceptor::{Acceptor, Draft};
pub use bits::Bits;
pub use dag::{Ballot, Body, Dag, Info, InsertError, Message, Outcome};
pub use graph::{Chain, Graph, GraphError};
