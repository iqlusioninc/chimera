//! How the minimum bid for joins follows demand.
//!
//! Blocks have no room for more joins or larger ones when many programs wait, so the best bids go first
//! and the others wait. The minimum rises then, and falls again when there is room.
use crate::{
    base::JOIN_BODY,
    tx::{Request, record},
};
use bytes::BufMut;
use commonware_codec::{Buf, EncodeSize, Error, Read, Write};

/// How long the minimum bid stays the same, in milliseconds of the time in blocks.
pub const PERIOD: u64 = 10_000;

/// The minimum rises if joins had more bytes of programs than this on average, half of what every
/// block has room for.
pub(crate) const BUSY: u64 = JOIN_BODY as u64 / 2;

record!(
    /// The minimum bid that a chain asks for, and how full its joins are.
    Demand {
        /// The minimum in this period. The network's own minimum if that is higher.
        bid: u64 = (),
        /// The minimum in the period before.
        before: u64 = (),
        /// Number of the current period, counted from 1970.
        period: u64 = (),
        /// Joins in this period.
        joins: u64 = (),
        /// Bytes of the programs in them, see [`Request::room`].
        bytes: u64 = (),
    }
);

impl Demand {
    /// Before the first block.
    pub(crate) const NONE: Self = Self { bid: 0, before: 0, period: 0, joins: 0, bytes: 0 };

    /// Counts a join of these programs.
    pub(crate) fn joined<'a>(&mut self, programs: impl Iterator<Item = &'a Request>) {
        self.joins += 1;
        self.bytes += programs.map(|request| request.room() as u64).sum::<u64>();
    }

    /// Starts the next period. The bid rises or falls by an eighth, rounded up, but not below `least`.
    fn step(&mut self, least: u64) {
        let bid = self.bid.max(least);
        let change = bid.div_ceil(8);
        let busy = self.bytes > self.joins * BUSY;
        let next = if busy { bid.saturating_add(change) } else { least.max(bid - change) };
        *self = Self { bid: next, before: bid, period: self.period + 1, joins: 0, bytes: 0 };
    }

    /// Goes on to the period of this time.
    pub(crate) fn advance(&mut self, least: u64, time: u64) {
        let period = time / PERIOD;
        while self.period < period {
            if self.joins == 0 && (self.bid, self.before) == (least, least) {
                self.period = period; // Nothing changes any more.
                return;
            }
            self.step(least);
        }
    }
}

/// A bid that a chain accepts at this time, if it asked for `asks` when it last joined, in `period`, and
/// for no less than its fixed minimum.
///
/// Without joins, the minimum can only rise once more, and what was enough before still counts then.
/// After that it falls. The clock of the chain may be up to a period behind.
pub(crate) fn enough(asks: u64, period: u64, time: u64) -> u64 {
    let period = period.saturating_add(2);
    let mut demand = Demand { bid: asks, before: asks, period, joins: 0, bytes: 0 };
    demand.advance(0, time);
    demand.before
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_a_join_asks_for_stays_enough() {
        for bid in (1..200).chain([12_345, u64::MAX]) {
            for bytes in [0, BUSY + 1] {
                let mut demand = Demand { bid, before: bid, period: 7, joins: 1, bytes };
                for period in 7..60 {
                    demand.advance(1, period * PERIOD);
                    let accepted = demand.bid.min(demand.before);
                    for clock in [period, period + 1] {
                        let enough = enough(bid, 7, clock * PERIOD).max(1);
                        assert!(accepted <= enough, "{bid}, {period}: {accepted} > {enough}");
                    }
                }
            }
        }
        // It does not ask for much more than that.
        let after = [9, 10, 11, 12, 13].map(|period| enough(800, 7, period * PERIOD));
        assert_eq!(after, [800, 800, 700, 612, 535]);
        assert_eq!(enough(u64::MAX, 7, u64::MAX), 0);
        assert_eq!(enough(5, u64::MAX, 0), 5);
    }

    #[test]
    fn the_bid_follows_demand() {
        let mut demand = Demand::NONE;
        let mut period = 0;
        let mut after = |demand: &mut Demand, joins, bytes, periods| {
            (demand.joins, demand.bytes) = (joins, bytes);
            period += periods;
            demand.advance(8, period * PERIOD - 1);
            assert_eq!((demand.joins, demand.bytes), (joins, bytes), "not yet");
            demand.advance(8, period * PERIOD);
            assert_eq!((demand.period, demand.joins, demand.bytes), (period, 0, 0));
            (demand.before, demand.bid)
        };
        assert_eq!(after(&mut demand, 0, 0, 1), (8, 8));
        assert_eq!(after(&mut demand, 1, BUSY, 1), (8, 8), "half full");
        assert_eq!(after(&mut demand, 1, BUSY + 1, 1), (8, 9));
        assert_eq!(after(&mut demand, 3, 3 * BUSY + 1, 1), (9, 11), "on average");
        assert_eq!(after(&mut demand, 2, BUSY + 1, 1), (11, 9));
        demand.bid = 800;
        assert_eq!(after(&mut demand, 2, 2 * BUSY + 1, 1), (800, 900));
        assert_eq!(after(&mut demand, 0, 0, 1), (900, 787));
        demand.bid = u64::MAX;
        assert_eq!(after(&mut demand, 1, u64::MAX, 1), (u64::MAX, u64::MAX));

        // A long outage. The time of the first block is as far away from zero.
        demand.advance(8, u64::MAX);
        assert_eq!((demand.before, demand.bid, demand.period), (8, 8, u64::MAX / PERIOD));

        // A chain that asks for nothing never does.
        let mut free = Demand { joins: 1, bytes: u64::MAX, ..Demand::NONE };
        free.advance(0, PERIOD);
        assert_eq!((free.before, free.bid), (0, 0));
    }
}
