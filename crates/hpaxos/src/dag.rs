use crate::{Bits, Chain, Graph};
use std::{collections::HashMap, fmt, hash::Hash};

/// Orders proposals. Includes the value, so one ballot never carries two values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ballot<D> {
    /// Leader round.
    pub round: u64,
    /// Proposed value.
    pub value: D,
}

/// What a message says beyond its references.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Body<D> {
    /// A leader proposes a value.
    Proposal(Ballot<D>),
    /// A validator acknowledges everything it references.
    Vote,
}

/// A signed protocol message. The caller authenticates `signer` and computes `id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message<D> {
    /// Collision-resistant digest of the rest of the message.
    pub id: D,
    /// Index of the validator that signed it.
    pub signer: usize,
    /// Proposal or vote.
    pub body: Body<D>,
    /// Digests of earlier messages, strictly increasing.
    pub refs: Vec<D>,
}

/// Why a message was not added.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InsertError<D> {
    /// These references must be inserted first.
    Missing(Vec<D>),
    /// The message can never be valid.
    Invalid(&'static str),
}

impl<D: fmt::Debug> fmt::Display for InsertError<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing(ids) => write!(f, "missing references {ids:?}"),
            Self::Invalid(why) => write!(f, "invalid message: {why}"),
        }
    }
}

impl<D: fmt::Debug> std::error::Error for InsertError<D> {}

/// What a message proves, derived from its history.
#[derive(Clone, Debug)]
pub struct Info<D> {
    /// The message and everything it references, directly or not, as [`Dag`] positions.
    pub(crate) history: Bits,
    /// Highest ballot in the history.
    pub ballot: Ballot<D>,
    /// Validators whose equivocation is visible in the history.
    pub caught: Bits,
    /// For each chain, whether this is a first vote (cast before seeing any other vote in its
    /// ballot) that may count toward deciding its value.
    pub(crate) fresh: [bool; 2],
    /// Votes only: quorum rounds this message completes for each chain. Zero proves nothing.
    pub depth: [u8; 2],
}

impl<D> Info<D> {
    /// Whether the message shows a quorum of `chain` supporting its value.
    fn attests(&self, chain: Chain) -> bool {
        self.depth[chain.index()] > 0
    }
}

/// A chain's decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcome<D> {
    /// The deciding ballot and value.
    pub ballot: Ballot<D>,
    /// Whether the partner chain is still bound to the same value, given every equivocation
    /// seen when the decision was made. Later evidence can revoke this, never the decision.
    pub partner_bound: bool,
}

/// Every message a node knows for one consensus instance.
#[derive(Clone, Debug)]
pub struct Dag<D> {
    graph: Graph,
    /// The value that a chain can decide without [`Graph::needed`] shared validators.
    abort: Option<D>,
    index: HashMap<D, usize>,
    messages: Vec<Message<D>>,
    info: Vec<Info<D>>,
    decided: [Option<Outcome<D>>; 2],
}

impl<D: Copy + Ord + Hash + fmt::Debug> Dag<D> {
    /// Creates an empty instance.
    pub fn new(graph: Graph) -> Self {
        Self {
            graph,
            abort: None,
            index: HashMap::new(),
            messages: Vec::new(),
            info: Vec::new(),
            decided: [None; 2],
        }
    }

    /// Names the value that aborts. There can only be one, or a chain could decide two of them.
    pub fn aborting(mut self, value: D) -> Self {
        assert!(self.messages.is_empty(), "has to be known before the first message");
        self.abort = Some(value);
        self
    }

    /// Whether these validators are enough for `chain` to decide `value`.
    fn decides(&self, chain: Chain, value: D, signers: &Bits) -> bool {
        self.graph.decides(chain, self.abort == Some(value), signers)
    }

    /// The trust assumptions.
    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    /// Returns whether the message is known.
    pub fn contains(&self, id: &D) -> bool {
        self.index.contains_key(id)
    }

    /// Looks up a known message.
    pub fn get(&self, id: &D) -> Option<(&Message<D>, &Info<D>)> {
        self.index.get(id).map(|&i| (&self.messages[i], &self.info[i]))
    }

    /// Known messages, references first.
    pub fn messages(&self) -> &[Message<D>] {
        &self.messages
    }

    /// What the message at a position proves.
    pub(crate) fn info(&self, position: usize) -> Option<&Info<D>> {
        self.info.get(position)
    }

    /// The chain's decision, if reached. Never changes once set.
    pub fn decision(&self, chain: Chain) -> Option<Outcome<D>> {
        self.decided[chain.index()]
    }

    /// Whether `ancestor` is `id` or in its history.
    pub fn precedes(&self, ancestor: &D, id: &D) -> bool {
        match (self.index.get(ancestor), self.index.get(id)) {
            (Some(&a), Some(&m)) => self.info[m].history.contains(a),
            _ => false,
        }
    }

    /// Validates a message, adds it, and updates decisions. Known messages are ignored.
    pub fn insert(&mut self, message: Message<D>) -> Result<&Info<D>, InsertError<D>> {
        if let Some(&i) = self.index.get(&message.id) {
            return Ok(&self.info[i]);
        }
        let info = self.evaluate(message.signer, message.body, &message.refs)?;
        let i = self.messages.len();
        self.index.insert(message.id, i);
        self.messages.push(message);
        self.info.push(info);
        self.decide(i);
        Ok(&self.info[i])
    }

    /// Derives what a message with these contents would prove, or why it is invalid.
    pub fn evaluate(
        &self,
        signer: usize,
        body: Body<D>,
        refs: &[D],
    ) -> Result<Info<D>, InsertError<D>> {
        if !self.graph.is_acceptor(signer) {
            return Err(InsertError::Invalid("unknown signer"));
        }
        if !refs.is_sorted_by(|a, b| a < b) {
            return Err(InsertError::Invalid("references not strictly increasing"));
        }
        let missing: Vec<D> = refs.iter().filter(|r| !self.contains(r)).copied().collect();
        if !missing.is_empty() {
            return Err(InsertError::Missing(missing));
        }
        let mut history = Bits::default();
        for r in refs {
            history.union_with(&self.info[self.index[r]].history);
        }
        let past: Vec<usize> = history.iter().collect();
        let highest = past.iter().map(|&i| self.info[i].ballot).max();
        let caught = self.caught(&past);
        history.insert(self.messages.len()); // position it takes if inserted next

        let ballot = match body {
            Body::Proposal(ballot) => {
                if highest.is_some_and(|h| h >= ballot) {
                    return Err(InsertError::Invalid("proposal not above its history"));
                }
                return Ok(Info { history, ballot, caught, fresh: [false; 2], depth: [0; 2] });
            }
            Body::Vote => highest.ok_or(InsertError::Invalid("vote without a proposal"))?,
        };
        let current: Vec<usize> =
            past.iter().copied().filter(|&i| self.info[i].ballot == ballot).collect();
        let first = current.len() == 1; // only the proposal itself
        let fresh = Chain::ALL.map(|c| first && self.is_fresh(c, ballot, &caught, &past));
        let depth = Chain::ALL.map(|c| self.depth(c, ballot.value, &current));
        if !first && depth == [0; 2] {
            return Err(InsertError::Invalid("vote proves nothing new"));
        }
        Ok(Info { history, ballot, caught, fresh, depth })
    }

    /// Validators with two votes in `set` where neither references the other. `set` is in
    /// insertion order, so an honest signer's votes form a chain in that order.
    fn caught(&self, set: &[usize]) -> Bits {
        let mut last: HashMap<usize, usize> = HashMap::new();
        let mut caught = Bits::default();
        for &i in set {
            let m = &self.messages[i];
            if m.body != Body::Vote {
                continue;
            }
            if let Some(previous) = last.insert(m.signer, i)
                && !self.info[i].history.contains(previous)
            {
                caught.insert(m.signer);
            }
        }
        caught
    }

    /// Whether voting for `ballot` respects every earlier value that `chain`, or a chain it must
    /// agree with, might have decided. An earlier value is released by newer quorum support.
    fn is_fresh(&self, chain: Chain, ballot: Ballot<D>, caught: &Bits, past: &[usize]) -> bool {
        self.binding(chain, caught, past).is_none_or(|b| b.value == ballot.value)
    }

    /// Highest ballot in `past` attested for a chain that `chain` must agree with.
    fn binding(&self, chain: Chain, caught: &Bits, past: &[usize]) -> Option<Ballot<D>> {
        past.iter()
            .map(|&i| &self.info[i])
            .filter(|x| {
                Chain::ALL.iter().any(|c| x.attests(*c) && self.graph.connected(chain, *c, caught))
            })
            .map(|x| x.ballot)
            .max()
    }

    /// Quorum rounds visible in `current`, the earlier messages of one ballot.
    fn depth(&self, chain: Chain, value: D, current: &[usize]) -> u8 {
        let c = chain.index();
        (1..=self.graph.max_depth(chain))
            .take_while(|&d| {
                let signers = current
                    .iter()
                    .filter(|&&i| {
                        let x = &self.info[i];
                        if d == 1 { x.fresh[c] } else { x.depth[c] >= d - 1 }
                    })
                    .map(|&i| self.messages[i].signer)
                    .collect();
                self.decides(chain, value, &signers)
            })
            .last()
            .unwrap_or(0)
    }

    fn decide(&mut self, new: usize) {
        let ballot = self.info[new].ballot;
        for chain in Chain::ALL {
            let (c, goal) = (chain.index(), self.graph.max_depth(chain));
            if self.decided[c].is_some() || self.info[new].depth[c] < goal {
                continue;
            }
            let signers = (0..self.info.len())
                .filter(|&i| self.info[i].ballot == ballot && self.info[i].depth[c] >= goal)
                .map(|i| self.messages[i].signer)
                .collect();
            if self.decides(chain, ballot.value, &signers) {
                let caught = self.known_caught();
                let partner_bound = self.graph.connected(chain, chain.other(), &caught);
                self.decided[c] = Some(Outcome { ballot, partner_bound });
            }
        }
    }

    /// Validators proven faulty by everything known here.
    pub fn known_caught(&self) -> Bits {
        self.caught(&(0..self.messages.len()).collect::<Vec<_>>())
    }

    /// The value a leader must propose for `chain` to make progress, or `None` if it is free to
    /// choose. The proposal has to reference everything the leader knows.
    pub fn required_value(&self, chain: Chain) -> Option<D> {
        let all: Vec<usize> = (0..self.messages.len()).collect();
        self.binding(chain, &self.known_caught(), &all).map(|b| b.value)
    }

    /// Highest ballot known.
    pub fn highest_ballot(&self) -> Option<Ballot<D>> {
        self.info.iter().map(|i| i.ballot).max()
    }
}
