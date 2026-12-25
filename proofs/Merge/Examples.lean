import Merge.Main

/-! # Concrete merges -/

namespace Merge.Examples
open HPaxos (Chain)

/-- Account 0 pays 100 on chain A for 90 on chain B. -/
def request : Request 2 := ⟨[.move .A 0 1 100, .move .B 1 0 90], 7, [0, 1]⟩

def start : Chain → Fin 2 → Nat
  | .A => fun i => if i = 0 then 1000 else 0
  | .B => fun i => if i = 0 then 0 else 1000

def join (c : Chain) : Join 2 := ⟨request, [(0, start c 0), (1, start c 1)]⟩

/-- Each chain joins in its first block and applies the merge in its second. -/
def past (c : Chain) : List (Block 2) := [⟨c, 0, [], [join c]⟩]
def next (c : Chain) : Block 2 := ⟨c, 1, [], []⟩
def lane : List (Merged 2) := [.execute (join .A) (join .B)]

theorem finalized (c : Chain) : Finalized c (start c) lane (past c ++ next c :: []) where
  valid := by cases c <;> decide
  verified := by simp only [lane, List.mem_singleton, forall_eq]; decide
  genuine a b h := by
    simp only [lane, List.mem_singleton, Merged.execute.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, List.mem_append_left _ (List.mem_singleton.mpr rfl), by cases c <;> decide⟩

theorem past_runs (c : Chain) :
    (run c (ofLane lane) (State.new (start c)) (past c)).isSome := by cases c <;> decide
def before (c : Chain) : State 2 := Option.get _ (past_runs c)

theorem next_settles (c : Chain) : ((before c).settle c (ofLane lane) 1).isSome := by
  cases c <;> decide
def after (c : Chain) : State 2 := Option.get _ (next_settles c)

/-- The assumptions of `merge_is_atomic` can all hold at once, and the merge then takes effect. -/
theorem good_merge :
    Settles lane 1 (.execute (join .A) (join .B)) ∧
    (∀ c, Applies c (start c) lane 1 (before c) (after c)) ∧
    ((after .A).balance 0, (after .A).balance 1, (after .B).balance 0, (after .B).balance 1)
      = (900, 100, 90, 910) := by
  refine ⟨⟨rfl, List.mem_singleton.mpr rfl⟩, fun c => ?_, by decide⟩
  exact ⟨past c, [], next c, finalized c, (Option.some_get _).symm, (Option.some_get _).symm,
    by cases c <;> decide, Nat.le_refl _⟩

/-- **Certificates matter.** If chain A's quorum certified a join that chain A never made, applying
the merge could create units of A's own asset. `genuine` in `Finalized` rules this out. -/
def forged : Join 2 := ⟨request, [(0, 5000), (1, 0)]⟩

theorem forged_claim_mints :
    ((run .A (ofLane [.execute forged (join .B)]) (State.new (start .A))
      [⟨.A, 0, [], [join .A]⟩, ⟨.A, 1, [], []⟩]).map fun s => total s.balance) = some 5000 ∧
    total (start .A) = 1000 ∧ (Merged.execute forged (join .B)).verify = true := by decide

end Merge.Examples
