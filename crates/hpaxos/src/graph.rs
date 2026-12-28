use crate::Bits;
use std::fmt;

/// One of the two chains sharing the lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Chain {
    /// The first chain.
    A,
    /// The second chain.
    B,
}

impl Chain {
    /// Both chains.
    pub const ALL: [Self; 2] = [Self::A, Self::B];

    /// Position in [`Self::ALL`].
    pub const fn index(self) -> usize {
        self as usize
    }

    /// The partner chain.
    pub const fn other(self) -> Self {
        match self {
            Self::A => Self::B,
            Self::B => Self::A,
        }
    }
}

/// Why two validator sets cannot share a lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphError {
    /// A chain has no validators.
    Empty,
    /// Two quorums, one per chain, might share no validator, so nothing would tie the chains
    /// together.
    InsufficientOverlap {
        /// Validators on both chains.
        shared: usize,
        /// Fewest shared validators that work for these sizes.
        required: usize,
    },
}

impl fmt::Display for GraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => write!(f, "a chain has no validators"),
            Self::InsufficientOverlap { shared, required } => {
                write!(f, "{shared} shared validators, at least {required} required")
            }
        }
    }
}

impl std::error::Error for GraphError {}

#[derive(Clone, Debug)]
struct Members {
    set: Bits,
    faults: usize,
    quorum: usize,
}

/// Trust assumptions of two chains (HPaxos calls this a learner graph).
///
/// Each validator has one vote. A chain of `n` tolerates `f = (n - 1) / 3` faults and decides
/// with `n - f` votes.
#[derive(Clone, Debug)]
pub struct Graph {
    chains: [Members; 2],
    shared: Bits,
    cross_faults: usize,
    /// Shared validators that every value except the abort needs, whatever the chain.
    needed: usize,
    max_depth: [u8; 2],
}

impl Graph {
    /// Builds the graph from each chain's validator indices.
    ///
    /// Fails unless more than `f_a + f_b` validators are shared, about two thirds for chains of
    /// equal size.
    pub fn new(
        a: impl IntoIterator<Item = usize>,
        b: impl IntoIterator<Item = usize>,
    ) -> Result<Self, GraphError> {
        let (chains, shared) = Self::members(a, b)?;
        // A quorum of either chain can miss at most that chain's `f` shared validators.
        let missed = chains[0].faults + chains[1].faults;
        let Some(cross_faults) = shared.len().checked_sub(missed + 1) else {
            return Err(GraphError::InsufficientOverlap {
                shared: shared.len(),
                required: missed + 1,
            });
        };
        Ok(Self::finish(chains, shared, cross_faults, 0))
    }

    /// Like [`Self::new`], for chains that share fewer validators. They still agree if up to
    /// `cross_faults` of those are faulty.
    ///
    /// Every value except one, which aborts, then also needs votes of [`Self::needed`] shared
    /// validators. So a chain cannot always decide alone. See `docs/low-overlap.md`.
    pub fn with_few_shared(
        a: impl IntoIterator<Item = usize>,
        b: impl IntoIterator<Item = usize>,
        cross_faults: usize,
    ) -> Result<Self, GraphError> {
        let (chains, shared) = Self::members(a, b)?;
        // A quorum that aborts can miss `f` shared validators, so one that does not needs more.
        let faults = chains[0].faults.max(chains[1].faults);
        let needed = faults.saturating_add(cross_faults).saturating_add(1);
        if needed > shared.len() {
            let shared = shared.len();
            return Err(GraphError::InsufficientOverlap { shared, required: needed });
        }
        Ok(Self::finish(chains, shared, cross_faults, needed))
    }

    fn members(
        a: impl IntoIterator<Item = usize>,
        b: impl IntoIterator<Item = usize>,
    ) -> Result<([Members; 2], Bits), GraphError> {
        let members = |set: Bits| {
            let n = set.len();
            let faults = n.checked_sub(1).ok_or(GraphError::Empty)? / 3;
            Ok(Members { set, faults, quorum: n - faults })
        };
        let chains = [members(a.into_iter().collect())?, members(b.into_iter().collect())?];
        let shared = chains[0].set.iter().filter(|i| chains[1].set.contains(*i)).collect();
        Ok((chains, shared))
    }

    fn finish(chains: [Members; 2], shared: Bits, cross_faults: usize, needed: usize) -> Self {
        let mut graph = Self { chains, shared, cross_faults, needed, max_depth: [1; 2] };
        graph.max_depth = Chain::ALL.map(|c| graph.compute_max_depth(c));
        graph
    }

    /// Returns whether validator `i` belongs to `chain`.
    pub fn is_member(&self, chain: Chain, i: usize) -> bool {
        self.chains[chain.index()].set.contains(i)
    }

    /// Returns whether validator `i` belongs to either chain.
    pub fn is_acceptor(&self, i: usize) -> bool {
        Chain::ALL.iter().any(|c| self.is_member(*c, i))
    }

    /// Faults `chain` tolerates among its own validators.
    pub fn faults(&self, chain: Chain) -> usize {
        self.chains[chain.index()].faults
    }

    /// Faulty *shared* validators tolerated before the chains may decide different values.
    pub fn cross_faults(&self) -> usize {
        self.cross_faults
    }

    /// Shared validators that have to vote for any value except the abort. Zero if a quorum of either
    /// chain is always enough.
    pub fn needed(&self) -> usize {
        self.needed
    }

    /// Returns whether `signers` are enough for `chain` to decide a value, which may be the abort.
    pub fn decides(&self, chain: Chain, aborts: bool, signers: &Bits) -> bool {
        self.is_quorum(chain, signers) && (aborts || self.shared.common(signers) >= self.needed)
    }

    /// Returns whether `signers` include a quorum of `chain`.
    pub fn is_quorum(&self, chain: Chain, signers: &Bits) -> bool {
        let c = &self.chains[chain.index()];
        c.set.common(signers) >= c.quorum
    }

    /// Returns whether `x` and `y` must still agree when the validators in `caught` are known to
    /// be faulty. `connected(x, x)` asks whether `x` can still trust its own quorums.
    pub fn connected(&self, x: Chain, y: Chain, caught: &Bits) -> bool {
        let within = |c: Chain| {
            let c = &self.chains[c.index()];
            c.set.common(caught) <= c.faults
        };
        within(x) && within(y) && (x == y || self.shared.common(caught) <= self.cross_faults)
    }

    /// Vote depth at which `chain` decides.
    ///
    /// This is the number of times `chain`'s set of connected chains can shrink as more faults
    /// are exposed: from both chains to only itself to none.
    pub fn max_depth(&self, chain: Chain) -> u8 {
        self.max_depth[chain.index()]
    }

    #[cfg(test)]
    pub(crate) fn with_max_depth(self, max_depth: [u8; 2]) -> Self {
        Self { max_depth, ..self }
    }

    fn compute_max_depth(&self, chain: Chain) -> u8 {
        // Look for faults that disconnect the partner while `chain` still trusts itself. Only
        // how many are shared or partner-only matters, and partner-only faults are free.
        let (own, partner) = (&self.chains[chain.index()], &self.chains[chain.other().index()]);
        let partner_only = partner.set.len() - self.shared.len();
        let splits = (0..=self.shared.len().min(own.faults))
            .any(|s| s > self.cross_faults || s + partner_only > partner.faults);
        1 + u8::from(splits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn overlap_thresholds() {
        let g = Graph::new(0..100, 20..120).unwrap();
        assert_eq!((g.faults(Chain::A), g.cross_faults(), g.max_depth(Chain::A)), (33, 13, 2));
        assert_eq!(Graph::new(0..100, 33..133).unwrap().cross_faults(), 0);
        assert_eq!(
            Graph::new(0..100, 34..134).unwrap_err(),
            GraphError::InsufficientOverlap { shared: 66, required: 67 }
        );
        let same = Graph::new(0..4, 0..4).unwrap();
        assert_eq!((same.cross_faults(), same.max_depth(Chain::A)), (1, 1));
        assert_eq!(Graph::new(0..0, 0..4).unwrap_err(), GraphError::Empty);
    }

    #[test]
    fn few_shared_thresholds() {
        // The table in docs/low-overlap.md.
        for (shared, survives, needed) in
            [(34, 0, 34), (40, 3, 37), (50, 8, 42), (50, 14, 48), (67, 16, 50), (80, 23, 57)]
        {
            let split = 100 - shared;
            let g = Graph::with_few_shared(0..100, split..split + 100, survives).unwrap();
            assert_eq!((g.needed(), g.cross_faults()), (needed, survives));
        }
        assert_eq!(
            Graph::with_few_shared(0..100, 67..167, 0).unwrap_err(),
            GraphError::InsufficientOverlap { shared: 33, required: 34 }
        );
        assert_eq!(Graph::new(0..100, 33..133).unwrap().needed(), 0);
    }

    /// Two quorums for different values must have a correct validator in common, unless both would
    /// be aborts. There is only one of those.
    #[test]
    fn few_shared_quorums_meet() {
        for (a, b, survives) in [
            (0..4, 2..6, 0),
            (0..4, 1..5, 1),
            (0..4, 0..4, 2),
            (0..7, 4..11, 0),
            (0..7, 3..10, 1),
            (0..5, 3..7, 0),
            (0..4, 0..7, 0),
            (0..7, 3..7, 1),
        ] {
            let n = a.end.max(b.end);
            let g = Graph::with_few_shared(a, b, survives).unwrap();
            let sets: Vec<Bits> =
                (0..1u32 << n).map(|m| (0..n).filter(|i| m >> i & 1 == 1).collect()).collect();
            let smallest = |c, aborts| {
                let decides = |m: &u32| g.decides(c, aborts, &sets[*m as usize]);
                let least = |m: &u32| (0..n).all(|i| m >> i & 1 == 0 || !decides(&(m & !(1 << i))));
                (0..1u32 << n).filter(|m| decides(m) && least(m)).collect::<Vec<_>>()
            };
            let quorums = Chain::ALL.map(|c| [false, true].map(|aborts| smallest(c, aborts)));
            let mut tight = false;
            for (aborts, theirs) in [(false, false), (false, true), (true, false)] {
                for p in &quorums[0][usize::from(aborts)] {
                    for q in &quorums[1][usize::from(theirs)] {
                        let common = (p & q).count_ones() as usize;
                        assert!(common > survives);
                        tight |= common == survives + 1;
                    }
                }
            }
            assert!(tight, "it could survive more");
        }
    }

    /// The trust graph must satisfy the two conditions HPaxos relies on. Checked by brute force.
    #[test]
    fn graph_is_valid_and_condensed() {
        for (a, b) in [(0..4, 1..5), (0..4, 0..4), (0..5, 1..7), (0..7, 2..9)] {
            let n = a.end.max(b.end);
            let g = Graph::new(a, b).unwrap();
            let set = |m: u32| (0..n).filter(|i| m >> i & 1 == 1).collect::<Bits>();
            let quorums =
                |c| (0..1u32 << n).filter(|m| g.is_quorum(c, &set(*m))).collect::<Vec<_>>();
            let (qa, qb) = (quorums(Chain::A), quorums(Chain::B));
            let mut depth = [0u8; 2];
            for faulty in 0..1u32 << n {
                let bad = set(faulty);
                for (x, y, qx, qy) in [
                    (Chain::A, Chain::B, &qa, &qb),
                    (Chain::A, Chain::A, &qa, &qa),
                    (Chain::B, Chain::B, &qb, &qb),
                ] {
                    if g.connected(x, y, &bad) {
                        assert!(qx.iter().all(|p| qy.iter().all(|q| p & q & !faulty != 0)));
                        assert!(g.connected(x, x, &bad) && g.connected(y, y, &bad));
                    }
                }
                for c in Chain::ALL {
                    if g.connected(c, c, &bad) && !g.connected(c, c.other(), &bad) {
                        depth[c.index()] = 1;
                    }
                }
            }
            for c in Chain::ALL {
                assert_eq!(g.max_depth(c), 1 + depth[c.index()]);
            }
        }
    }
}
