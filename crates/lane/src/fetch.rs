//! Bounds on what a faulty validator can make the others store, sign for and send.
use crate::wire::{Content, Signed};
use commonware_codec::EncodeSize as _;
use commonware_cryptography::sha256::Digest;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    time::SystemTime,
};

/// Bytes of messages held back for one signer, per instance.
const MAX_AREA: usize = 32 << 20;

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
    use crate::wire::Key;
    use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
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
