import Merge.Main
import Merge.Examples

-- The build prints the axioms behind each result. Only Lean's standard ones may appear.
#print axioms Merge.merge_is_atomic
#print axioms Merge.abort_only_unlocks
#print axioms Merge.skip_only_unlocks
#print axioms Merge.supply_conserved
#print axioms Merge.locks_are_live
#print axioms Merge.can_abort_alone
#print axioms Merge.locks_are_paid
#print axioms Merge.accepted_bid_bounds
#print axioms Merge.asked_is_enough
#print axioms Merge.bid_follows_demand
#print axioms Merge.bid_returns
#print axioms Merge.payments_are_paid
#print axioms Merge.keys_are_paid
#print axioms Merge.never_again
#print axioms Merge.expired_never_joins
#print axioms Merge.joins_expire_soon
#print axioms Merge.only_recent_kept
#print axioms Merge.lagging_agrees
#print axioms Merge.lanes_agree
#print axioms Merge.Examples.good_merge
#print axioms Merge.Examples.forged_claim_mints
