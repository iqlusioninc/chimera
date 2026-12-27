import Merge.Main

/-! # Concrete merges -/

namespace Merge.Examples
open HPaxos (Chain)

/-- Account 0 pays 100 on chain A for 90 on chain B, and 2 per account in fees on each chain. -/
def swap : Request 3 := ⟨[.move .A 0 1 100, .move .B 1 0 90], 7, some 2, 2, 2, 5, 0, [0, 1, 2]⟩

/-- Account 0 pays 950 more, which it does not have any more by then. -/
def greedy : Request 3 := ⟨[.move .A 0 1 950, .move .B 1 0 1], 8, some 2, 1, 1, 5, 0, [0, 1, 2]⟩

/-- Only chain A joins this one. -/
def alone : Request 3 := ⟨[.move .A 1 0 1, .move .B 1 0 1], 9, some 2, 1, 1, 5, 0, [0, 1, 2]⟩

def balance : Chain → Fin 3 → Nat
  | .A => fun i => [1000, 0, 10][i]
  | .B => fun i => [0, 1000, 10][i]

def join : Chain → Join 3
  | .A => ⟨1, [⟨swap, false⟩, ⟨greedy, false⟩, ⟨alone, false⟩], [(0, 1000), (1, 0)], 1, 0⟩
  | .B => ⟨1, [⟨swap, false⟩, ⟨greedy, false⟩], [(0, 0), (1, 1000)], 1, 0⟩

/-- Each chain joins in its first block and applies the merge in its second. -/
def past (c : Chain) : List (Block 3) := [⟨c, 0, 0, [], some (join c)⟩]
def next (c : Chain) : Block 3 := ⟨c, 0, 1, [], none⟩
def lane : List (Merged 3) := [.execute (join .A) (join .B)]

theorem finalized (c : Chain) :
    Finalized c (.new (balance c) 1 1 0) lane (past c ++ next c :: []) where
  valid := by cases c <;> decide
  verified := by simp only [lane, List.mem_singleton, forall_eq]; decide
  genuine m hm j hj := by
    simp only [lane, List.mem_singleton] at hm
    subst hm
    refine ⟨_, List.mem_append_left _ (List.mem_singleton.mpr rfl), ?_⟩
    cases c <;> (simp only [Merged.claim] at hj; exact hj)

theorem past_runs (c : Chain) :
    (run c (ofLane lane) (.new (balance c) 1 1 0) (past c)).isSome := by cases c <;> decide
def before (c : Chain) : State 3 := Option.get _ (past_runs c)

theorem next_settles (c : Chain) : ((before c).settle c (ofLane lane) 1).isSome := by
  cases c <;> decide
def after (c : Chain) : State 3 := Option.get _ (next_settles c)

/-- The assumptions of `merge_is_atomic` can all hold at once. The first program then takes effect,
the second one fails without undoing it, and the third one can still run later. All have paid. -/
theorem good_merge :
    Settles lane 1 (.execute (join .A) (join .B)) ∧
    (∀ c, Applies c (balance c) 1 1 0 lane 1 (before c) (after c)) ∧
    ((after .A).balance 0, (after .A).balance 1, (after .B).balance 0, (after .B).balance 1)
      = (900, 100, 90, 910) ∧
    ((after .A).fees, (after .B).fees) = (8, 6) ∧
    (after .A).spent = [swap.id, greedy.id] ∧ (after .A).tries = [alone.id] := by
  refine ⟨⟨by decide, rfl, rfl⟩, fun c => ?_, by decide, by decide, by decide, by decide⟩
  exact ⟨past c, [], next c, finalized c, (Option.some_get _).symm, (Option.some_get _).symm,
    by cases c <;> decide, Nat.le_refl _⟩

/-- **Certificates matter.** If chain A's quorum certified a join that chain A never made, applying
the merge could create units of A's own asset. `genuine` in `Finalized` rules this out. -/
def forged : Join 3 := { join .A with locked := [(0, 5000), (1, 0)] }

theorem forged_claim_mints :
    ((run .A (ofLane [.execute forged (join .B)]) (.new (balance .A) 1 1 0)
      (past .A ++ [next .A])).map fun s => decide (5000 < total s.balance)) = some true ∧
    total (balance .A) = 1010 ∧ (Merged.execute forged (join .B)).verify = true := by decide

end Merge.Examples
