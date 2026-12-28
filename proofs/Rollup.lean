import Rollup.Main
import Rollup.Exec
import Rollup.Examples

-- The build prints the axioms behind each result. Only Lean's standard ones may appear.
#print axioms Rollup.outcomes_are_final
#print axioms Rollup.rollups_agree
#print axioms Rollup.bridges_can_pay
#print axioms Rollup.tokens_conserved
#print axioms Rollup.can_unlock_alone
#print axioms Rollup.confirmed_run
#print axioms Rollup.confirmed_skip
#print axioms Rollup.fast_batches_hold
#print axioms Rollup.can_run
#print axioms Rollup.committees_agree
#print axioms Rollup.merge_is_atomic
#print axioms Rollup.exec_sound
#print axioms Rollup.Examples.one
#print axioms Rollup.Examples.confirmed_early
#print axioms Rollup.Examples.unchecked_cannot_pay
#print axioms Rollup.Examples.careless_cannot_pay
#print axioms Rollup.Examples.unbacked_cannot_pay
#print axioms Rollup.Examples.unproven_cannot_pay
#print axioms Rollup.Examples.late_changes_outcome
#print axioms Rollup.Examples.uncertified_breaks_confirmation
