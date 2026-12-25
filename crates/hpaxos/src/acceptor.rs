use crate::{Ballot, Body, Dag, Graph, InsertError, Message};
use std::{collections::BTreeSet, fmt, hash::Hash};

/// A vote for the caller to sign, give an id, make durable, and pass to [`Acceptor::sent`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use = "an unsent vote stalls the protocol"]
pub struct Draft<D> {
    /// References to include, already sorted.
    pub refs: Vec<D>,
}

/// One validator's voting state for one consensus instance.
///
/// Signing two votes that do not reference each other exposes a validator as faulty. After a
/// restart, replay every message, including the validator's own, before voting again.
#[derive(Clone, Debug)]
pub struct Acceptor<D> {
    me: usize,
    dag: Dag<D>,
    /// Known messages that no other known message references.
    tips: BTreeSet<D>,
    /// Ballot and depths of the last vote.
    last: Option<(Ballot<D>, [u8; 2])>,
}

impl<D: Copy + Ord + Hash + fmt::Debug> Acceptor<D> {
    /// Creates the state for validator `me`.
    pub fn new(me: usize, graph: Graph) -> Self {
        Self { me, dag: Dag::new(graph), tips: BTreeSet::new(), last: None }
    }

    /// Every message known.
    pub fn dag(&self) -> &Dag<D> {
        &self.dag
    }

    /// Adds a received message and returns the vote it calls for, if any.
    pub fn receive(&mut self, message: Message<D>) -> Result<Option<Draft<D>>, InsertError<D>> {
        if self.dag.contains(&message.id) {
            return Ok(None);
        }
        self.add(message)?;
        Ok(self.poll())
    }

    /// Records this validator's own signed message. Call it before sending, and on replay.
    ///
    /// Returns a further vote if recording this one completed a quorum.
    pub fn sent(&mut self, message: Message<D>) -> Result<Option<Draft<D>>, InsertError<D>> {
        debug_assert_eq!(message.signer, self.me);
        self.receive(message)
    }

    /// References for a new proposal: everything this validator knows.
    pub fn proposal_refs(&self) -> Vec<D> {
        self.tips.iter().copied().collect()
    }

    fn add(&mut self, message: Message<D>) -> Result<(), InsertError<D>> {
        let (id, signer, body) = (message.id, message.signer, message.body);
        let info = self.dag.insert(message)?;
        if signer == self.me && body == Body::Vote {
            self.last = Some((info.ballot, info.depth));
        }
        let dag = &self.dag;
        self.tips.retain(|t| !dag.precedes(t, &id));
        self.tips.insert(id);
        Ok(())
    }

    /// Votes once on a new ballot, then only when a vote would prove more than the last one.
    /// This bounds honest traffic and can only withhold messages, so it cannot harm agreement.
    /// Call it directly after replaying a log, where drafts from replayed messages are stale.
    pub fn poll(&self) -> Option<Draft<D>> {
        let refs = self.proposal_refs();
        let info = self.dag.evaluate(self.me, Body::Vote, &refs).ok()?;
        let progress = match self.last {
            Some((ballot, depth)) if ballot == info.ballot => {
                (0..2).any(|c| info.depth[c] > depth[c])
            }
            Some((ballot, _)) => info.ballot > ballot,
            None => true,
        };
        progress.then_some(Draft { refs })
    }
}
