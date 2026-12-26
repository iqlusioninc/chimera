//! Fetching what is missing, and bounds on what faulty validators can make the others store and
//! send.
use crate::wire::{Content, Key, Record, Signed};
use commonware_codec::EncodeSize as _;
use commonware_cryptography::sha256::Digest;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    time::SystemTime,
};

/// Bytes of messages held back for one signer, per instance.
const MAX_AREA: usize = 32 << 20;

/// Bytes kept of what a peer sends in answer to a [`Fetch`].
const MAX_HELD: usize = 8 << 20;

/// Messages held back because of one signer: its own, and what those reference.
///
/// Every signer has a separate area, so a faulty one cannot use up the space that a correct
/// one's history needs.
#[derive(Default)]
pub(crate) struct Area {
    messages: BTreeMap<Digest, Signed>,
    /// References of `messages` that are neither here nor adopted.
    wanted: BTreeSet<Digest>,
    bytes: usize,
}

impl Area {
    pub fn is_empty(&self) -> bool {
        self.messages.is_empty()
    }

    pub fn contains(&self, id: &Digest) -> bool {
        self.messages.contains_key(id)
    }

    pub fn wants(&self, id: &Digest) -> bool {
        self.wanted.contains(id)
    }

    pub fn wanted(&self) -> impl Iterator<Item = &Digest> {
        self.wanted.iter()
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    /// Holds a message. An area that gets too large starts over.
    pub fn insert(&mut self, id: Digest, signed: Signed, adopted: &HashMap<Digest, Signed>) {
        if self.contains(&id) {
            return;
        }
        let size = signed.encode_size();
        if self.bytes + size > MAX_AREA {
            self.clear();
        }
        self.bytes += size;
        self.wanted.remove(&id);
        let known = |r: &&Digest| adopted.contains_key(r) || self.messages.contains_key(r);
        let missing: Vec<Digest> = signed.refs.iter().filter(|r| !known(r)).copied().collect();
        self.wanted.extend(missing);
        self.messages.insert(id, signed);
    }

    /// Notes that a message was adopted.
    pub fn adopted(&mut self, id: &Digest) {
        self.wanted.remove(id);
        if let Some(signed) = self.messages.remove(id) {
            self.bytes -= signed.encode_size();
        }
    }

    /// The latest round that `signer` has reached, going by its own messages here: it proposed in
    /// that round, or referenced a proposal of it.
    pub fn reached(&self, signer: u32) -> u64 {
        let round = |m: &Signed| match m.content {
            Content::Proposal { round, .. } => round,
            Content::Vote => 0,
        };
        let own = self.messages.values().filter(|m| m.signer == signer);
        let rounds = own.map(|m| {
            let refs = m.refs.iter().filter_map(|r| self.messages.get(r));
            refs.map(round).fold(round(m), u64::max)
        });
        rounds.max().unwrap_or(0)
    }

    /// The first message by `signer` whose whole history is here or adopted, after the part of
    /// it that is here. Proposals of rounds after `round` have to wait.
    pub fn complete(
        &self,
        signer: u32,
        round: u64,
        adopted: &HashMap<Digest, Signed>,
    ) -> Option<Vec<(Digest, Signed)>> {
        let own = self.messages.iter().filter(|(_, m)| m.signer == signer);
        self.first_complete(own.map(|(id, _)| *id), round, adopted)
    }

    /// A message after the part of its history that is here, unless something is missing.
    pub fn history(
        &self,
        id: Digest,
        adopted: &HashMap<Digest, Signed>,
    ) -> Option<Vec<(Digest, Signed)>> {
        self.first_complete([id].into_iter(), u64::MAX, adopted)
    }

    /// Visits each message at most once over all `roots`.
    fn first_complete(
        &self,
        mut roots: impl Iterator<Item = Digest>,
        round: u64,
        adopted: &HashMap<Digest, Signed>,
    ) -> Option<Vec<(Digest, Signed)>> {
        let mut order = Vec::new();
        let mut entered = HashSet::new();
        let mut blocked = HashSet::new();
        let ready = |id: &Digest| {
            self.messages.get(id).is_some_and(
                |m| !matches!(m.content, Content::Proposal { round: r, .. } if r > round),
            )
        };
        let root = roots.find(|root| {
            let mut stack = vec![(*root, false)];
            while let Some((id, finished)) = stack.pop() {
                if finished {
                    order.push(id);
                } else if blocked.contains(&id) || !ready(&id) {
                    // Everything entered but not finished depends on this message.
                    blocked.insert(id);
                    blocked.extend(stack.iter().filter(|(_, open)| *open).map(|(id, _)| *id));
                    return false;
                } else if entered.insert(id) {
                    stack.push((id, true));
                    let refs = self.messages[&id].refs.iter();
                    stack.extend(refs.filter(|r| !adopted.contains_key(r)).map(|r| (*r, false)));
                }
            }
            true
        })?;
        // Leave out what only other roots needed.
        let mut needed = HashSet::from([root]);
        for id in order.iter().rev() {
            if needed.contains(id) {
                needed.extend(&self.messages[id].refs);
            }
        }
        let ids = order.into_iter().filter(|id| needed.contains(id));
        Some(ids.map(|id| (id, self.messages[&id].clone())).collect())
    }
}

/// A request for the blocks that this validator missed.
pub(crate) struct Fetch {
    pub peer: usize,
    /// The instance this validator was working on when it asked.
    pub key: Key,
    /// When to stop waiting for the answer.
    pub deadline: SystemTime,
    /// Whether the answer is complete.
    pub answered: bool,
    /// What the answer contained so far. Some of it is only taken in once later messages turn
    /// out to need it, and asking again would take a round trip each time.
    held: HashMap<Digest, Signed>,
    bytes: usize,
}

impl Fetch {
    pub fn new(peer: usize, key: Key, deadline: SystemTime) -> Self {
        Self { peer, key, deadline, answered: false, held: HashMap::new(), bytes: 0 }
    }

    pub fn hold(&mut self, id: Digest, signed: &Signed) {
        let size = signed.encode_size();
        if self.bytes + size <= MAX_HELD && self.held.insert(id, signed.clone()).is_none() {
            self.bytes += size;
        }
    }

    pub fn held(&self, id: &Digest) -> Option<&Signed> {
        self.held.get(id)
    }
}

/// Where the log has the messages of each instance.
#[derive(Default)]
pub(crate) struct Index {
    /// Positions in the log, and the total size of the messages there.
    instances: BTreeMap<Key, (Vec<u64>, usize)>,
    /// Messages below this height are not kept.
    low: u64,
    next: u64,
}

impl Index {
    /// An index of a log whose first record is at `first`.
    pub fn new(first: u64) -> Self {
        Self { next: first, ..Self::default() }
    }

    /// Notes that a record was appended to the log, and returns its position.
    pub fn append(&mut self, record: &Record) -> u64 {
        if let Record::Message(signed) = record
            && signed.key.height >= self.low
        {
            let (positions, bytes) = self.instances.entry(signed.key).or_default();
            positions.push(self.next);
            *bytes += signed.encode_size();
        }
        self.next += 1;
        self.next - 1
    }

    /// Forgets the messages below this height, and returns the position of the first other one.
    pub fn prune(&mut self, height: u64) -> u64 {
        self.low = self.low.max(height);
        self.instances.retain(|key, _| key.height >= self.low);
        let first = self.instances.values().map(|(positions, _)| positions[0]);
        first.min().unwrap_or(self.next)
    }

    /// Positions of all messages from `height` on, and their size. Stops after the instance that
    /// exceeds `limit` bytes, so that there is progress whatever the size of an instance, and
    /// before heights that this validator skipped, since what follows would be of no use.
    pub fn from(&self, height: u64, limit: usize) -> (Vec<u64>, usize) {
        let (mut found, mut total) = (Vec::new(), 0);
        let first = Key { height, parent: Digest::from([0; 32]) };
        let mut next = height;
        for (key, (positions, bytes)) in self.instances.range(first..) {
            if total >= limit || key.height > next {
                break;
            }
            next = key.height.saturating_add(1);
            found.extend(positions);
            total += bytes;
        }
        (found, total)
    }
}

/// What a peer may still ask for. Refills over time.
pub(crate) struct Allowance {
    per_second: f64,
    left: f64,
    updated: SystemTime,
}

impl Allowance {
    /// Allows `per_second` on average, and as much at once.
    pub fn new(per_second: u32, now: SystemTime) -> Self {
        Self { per_second: per_second.into(), left: per_second.into(), updated: now }
    }

    /// Whether anything is left.
    pub fn any(&mut self, now: SystemTime) -> bool {
        let passed = now.duration_since(self.updated).unwrap_or_default().as_secs_f64();
        self.updated = self.updated.max(now);
        self.left = (self.left + passed * self.per_second).min(self.per_second);
        self.left > 0.0
    }

    /// Uses up some of it. The last use may take more than is left, which delays the next one.
    pub fn spend(&mut self, amount: usize) {
        self.left -= amount as f64;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys::PrivateKey;
    use commonware_cryptography::Signer as _;
    use std::time::Duration;

    fn vote(signer: u32, refs: Vec<Digest>) -> (Digest, Signed) {
        let key = Key { height: 1, parent: Digest::from([0; 32]) };
        let private = PrivateKey::from_seed(signer.into());
        let signed = Signed::sign(b"test", &private, signer, key, Content::Vote, refs);
        (signed.id(), signed)
    }

    #[test]
    fn a_message_is_complete_with_its_history() {
        let adopted = HashMap::new();
        let mut area = Area::default();
        let base = vote(1, vec![]);
        let missing = vote(2, vec![]);
        let stuck = vote(0, vec![base.0, missing.0]);
        let good = vote(0, vec![base.0]);
        let above_stuck = vote(0, vec![stuck.0]);
        for (id, m) in [above_stuck.clone(), stuck.clone(), good.clone()] {
            area.insert(id, m, &adopted);
        }
        assert!(area.wants(&base.0) && area.wants(&missing.0));
        assert_eq!(area.complete(0, 0, &adopted), None);
        area.insert(base.0, base.1.clone(), &adopted);
        assert!(!area.wants(&base.0));
        assert_eq!(area.complete(0, 0, &adopted), Some(vec![base.clone(), good.clone()]));
        // Without the good one, nothing is complete until the missing message arrives.
        area.adopted(&good.0);
        assert_eq!(area.complete(0, 0, &adopted), None);
        area.insert(missing.0, missing.1.clone(), &adopted);
        let order = area.complete(0, 0, &adopted).unwrap();
        let position = |id| order.iter().position(|(i, _)| *i == id).unwrap();
        assert!(position(base.0) < position(stuck.0) && position(missing.0) < position(stuck.0));
    }

    #[test]
    fn allowances_refill() {
        let start = SystemTime::UNIX_EPOCH;
        let mut allowance = Allowance::new(10, start);
        let mut uses = |now, amount| {
            let mut used = 0;
            while allowance.any(now) {
                allowance.spend(amount);
                used += 1;
            }
            used
        };
        assert_eq!(uses(start, 1), 10);
        let half = Duration::from_millis(500);
        assert_eq!(uses(start + half, 1), 5);
        assert_eq!(uses(start, 1), 0, "clocks may go back");
        assert_eq!(uses(start + 200 * half, 1), 10);
        assert_eq!(uses(start + 400 * half, 25), 1, "a large use is allowed");
        assert_eq!(uses(start + 402 * half, 1), 0, "and paid for later");
        assert_eq!(uses(start + 404 * half, 1), 5);
    }
}
