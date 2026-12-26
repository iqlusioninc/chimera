//! A shared lane where two chains produce atomic blocks while each keeps its own consensus.
//!
//! Every validator of either chain runs one [`Engine`]. The lane decides one block per height
//! with [`chimera_hpaxos`]. Each chain decides with its own quorum, so a chain never waits for a
//! failed partner. While few enough shared validators are faulty, both chains decide the same
//! blocks. The lane is silent when nobody has submitted anything.
//!
//! [`Node`] is the whole protocol as a synchronous state machine. [`Engine`] connects it to a
//! network and a write-ahead log, and makes votes durable before sending them.

mod engine;
mod fetch;
pub mod keys;
mod node;
mod wire;

pub use chimera_hpaxos::{Chain, Graph, GraphError};
pub use engine::{Engine, EngineConfig, Mailbox};
pub use node::{Application, Config, Decided, Node, Output, Submission, Target};
pub use wire::{Content, Have, Key, MAX_REFS, Packet, Record, Signed, block_digest};
