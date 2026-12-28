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
    /// Id, ballot and depths of the last vote.
    last: Option<(D, Ballot<D>, [u8; 2])>,
    /// Leader round this validator is in.
    round: u64,
}

impl<D: Copy + Ord + Hash + fmt::Debug> Acceptor<D> {
    /// Creates the state for validator `me`.
    pub fn new(me: usize, graph: Graph) -> Self {
        Self { me, dag: Dag::new(graph), tips: BTreeSet::new(), last: None, round: 0 }
    }

    /// Names the value that aborts, see [`Dag::aborting`].
    pub fn aborting(mut self, value: D) -> Self {
        self.dag = self.dag.aborting(value);
        self
    }

    /// Moves to a later round. Ballots of earlier rounds get no more votes, so whoever hears
    /// everything sent until now knows every earlier vote of this validator.
    pub fn enter(&mut self, round: u64) {
        self.round = self.round.max(round);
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
            self.last = Some((id, info.ballot, info.depth));
        }
        let dag = &self.dag;
        self.tips.retain(|t| !dag.precedes(t, &id));
        self.tips.insert(id);
        Ok(())
    }

    /// Votes for at most one ballot per round, then again only when a vote would prove more than the
    /// last one. This bounds honest traffic, however many ballots a faulty leader proposes, and can
    /// only withhold messages, so it cannot harm agreement.
    ///
    /// The first vote references only the proposal and this validator's last vote. Referencing
    /// everything would let a faulty validator spoil the vote, by revealing an old quorum that the
    /// leader had no way to know about. Later votes reference everything.
    ///
    /// Call it directly after replaying a log, where drafts from replayed messages are stale.
    pub fn poll(&self) -> Option<Draft<D>> {
        let ballot = self.dag.highest_ballot()?;
        if ballot.round < self.round {
            return None;
        }
        if let Some((_, voted, depth)) = self.last
            && voted.round == ballot.round
        {
            if voted != ballot {
                return None;
            }
            let refs = self.proposal_refs();
            let info = self.dag.evaluate(self.me, Body::Vote, &refs).ok()?;
            return (0..2).any(|c| info.depth[c] > depth[c]).then_some(Draft { refs });
        }
        let is_proposal = |m: &&Message<D>| m.body == Body::Proposal(ballot);
        let proposal = self.dag.messages().iter().find(is_proposal)?.id;
        let mut refs = vec![proposal];
        refs.extend(self.last.map(|(id, ..)| id).filter(|id| !self.dag.precedes(id, &proposal)));
        refs.sort_unstable();
        self.dag.evaluate(self.me, Body::Vote, &refs).ok()?;
        Some(Draft { refs })
    }
}
