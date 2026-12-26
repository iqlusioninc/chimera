use crate::{Ballot, Body, Dag, Info, Message};
use std::{collections::HashSet, fmt, hash::Hash};

/// Rules that every message of a correct validator follows, beyond being valid.
///
/// They bound what a faulty validator can add in each round. Whether a message follows them
/// depends only on its history, so all validators agree, and refusing the others is safe: it only
/// withholds votes. Correct validators follow them if they only take in messages through
/// [`Dag::conflicts`] and this check.
impl<D: Copy + Ord + Hash + fmt::Debug> Dag<D> {
    /// Checks a message that [`Dag::evaluate`] accepted with result `info`.
    pub fn check_conduct(&self, message: &Message<D>, info: &Info<D>) -> Result<(), &'static str> {
        let mut voters = HashSet::new();
        let mut rounds = HashSet::new();
        for id in &message.refs {
            let (referenced, _) = self.get(id).ok_or("unknown reference")?;
            let new = match referenced.body {
                Body::Vote => voters.insert(referenced.signer),
                Body::Proposal(ballot) => rounds.insert(ballot.round),
            };
            if !new {
                return Err("references conflicting messages directly");
            }
        }
        if info.caught.contains(message.signer) {
            return Err("references conflicting votes of its signer");
        }
        match message.body {
            Body::Proposal(ballot) => {
                if self.past(info).any(|(_, x)| x.ballot.round >= ballot.round) {
                    return Err("proposal not from a later round than its history");
                }
            }
            Body::Vote => {
                let own = |m: &Message<D>| m.body == Body::Vote && m.signer == message.signer;
                if let Some((_, last)) = self.past(info).filter(|(m, _)| own(m)).last() {
                    let same = last.ballot == info.ballot;
                    if same && (0..2).all(|c| info.depth[c] <= last.depth[c]) {
                        return Err("vote proves no more than the last one");
                    }
                    if !same && last.ballot.round >= info.ballot.round {
                        return Err("second ballot in one round");
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether the signer of a message, which [`Dag::evaluate`] accepted with result `info`, is
    /// known to have sent something that a correct validator would not have sent along with it.
    pub fn conflicts(&self, message: &Message<D>, info: &Info<D>) -> bool {
        let round = |body: Body<D>| match body {
            Body::Proposal(Ballot { round, .. }) => Some(round),
            Body::Vote => None,
        };
        self.messages().iter().enumerate().any(|(i, m)| {
            m.signer == message.signer
                && m.id != message.id
                && round(m.body) == round(message.body)
                && (m.body != Body::Vote || !info.history.contains(i))
        })
    }

    fn past<'a>(
        &'a self,
        info: &'a Info<D>,
    ) -> impl Iterator<Item = (&'a Message<D>, &'a Info<D>)> {
        // The history also has the message's own position, which is not taken yet.
        info.history.iter().filter_map(|i| Some((self.messages().get(i)?, self.info(i)?)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Graph;

    fn dag() -> Dag<u64> {
        Dag::new(Graph::new(0..4, 0..4).unwrap())
    }

    fn proposal(id: u64, signer: usize, round: u64, refs: Vec<u64>) -> Message<u64> {
        Message { id, signer, body: Body::Proposal(Ballot { round, value: id }), refs }
    }

    fn vote(id: u64, signer: usize, refs: Vec<u64>) -> Message<u64> {
        Message { id, signer, body: Body::Vote, refs }
    }

    /// Adds a message, and returns whether it was well behaved and whether it conflicted.
    fn add(dag: &mut Dag<u64>, m: Message<u64>) -> (bool, bool) {
        let info = dag.evaluate(m.signer, m.body, &m.refs).unwrap();
        let result = (dag.check_conduct(&m, &info).is_ok(), dag.conflicts(&m, &info));
        dag.insert(m).unwrap();
        result
    }

    #[test]
    fn a_normal_round_follows_the_rules() {
        let mut dag = dag();
        assert_eq!(add(&mut dag, proposal(1, 0, 0, vec![])), (true, false));
        for i in 0..4 {
            assert_eq!(add(&mut dag, vote(10 + i, i as usize, vec![1])), (true, false));
        }
        assert_eq!(add(&mut dag, vote(20, 0, vec![10, 11, 12])), (true, false));
        assert_eq!(add(&mut dag, proposal(30, 1, 1, vec![13, 20])), (true, false));
        assert_eq!(add(&mut dag, vote(31, 0, vec![30])), (true, false));
    }

    #[test]
    fn misconduct_is_refused() {
        let mut dag = dag();
        assert_eq!(add(&mut dag, proposal(1, 0, 0, vec![])), (true, false));
        assert_eq!(add(&mut dag, proposal(2, 0, 0, vec![])), (true, true), "same round");
        assert!(!add(&mut dag, proposal(3, 0, 0, vec![2])).0, "above a ballot of its round");
        assert!(!add(&mut dag, proposal(4, 1, 1, vec![1, 2])).0, "both proposals of a round");
        for i in 0..3 {
            assert_eq!(add(&mut dag, vote(10 + i, i as usize, vec![1])), (true, false));
        }
        assert!(!add(&mut dag, vote(20, 0, vec![2, 10])).0, "second ballot in a round");
        assert_eq!(add(&mut dag, vote(21, 1, vec![2])), (true, true), "forgets its own vote");
        assert!(!add(&mut dag, proposal(5, 2, 2, vec![11, 21])).0, "two votes of one signer");
        assert_eq!(add(&mut dag, vote(22, 2, vec![10, 11, 12])), (true, false));
        assert!(!add(&mut dag, vote(23, 2, vec![22])).0, "proves nothing new");
    }
}
