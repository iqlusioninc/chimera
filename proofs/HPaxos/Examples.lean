import HPaxos.Main

/-!
# Concrete runs

Four validators per chain, three of them shared: `a = 0`, `s1..s3 = 1..3`, `b = 4`. Lean's kernel
evaluates the transcribed algorithm on these messages.
-/

namespace HPaxos.Examples

def G : Graph where
  N := 5
  mem
    | .A => fun i => decide (i ≤ 3)
    | .B => fun i => decide (1 ≤ i ∧ i ≤ 4)

theorem valid : G.Valid := ⟨by intro c; cases c <;> decide, by decide⟩

theorem depth_is_two : G.maxDepth .A = 2 ∧ G.maxDepth .B = 2 := by decide

/-- With everybody honest, both chains decide. So the agreement theorems are not vacuous. -/
def good : List Msg :=
  [⟨1, 0, some ⟨0, 7⟩, []⟩,
   ⟨2, 0, none, [1]⟩, ⟨3, 1, none, [1]⟩, ⟨4, 2, none, [1]⟩, ⟨5, 3, none, [1]⟩, ⟨6, 4, none, [1]⟩,
   ⟨7, 0, none, [2, 3, 4, 5, 6]⟩, ⟨8, 1, none, [2, 3, 4, 5, 6]⟩, ⟨9, 2, none, [2, 3, 4, 5, 6]⟩,
   ⟨10, 3, none, [2, 3, 4, 5, 6]⟩, ⟨11, 4, none, [2, 3, 4, 5, 6]⟩,
   ⟨12, 0, none, [7, 8, 9, 10, 11]⟩, ⟨13, 1, none, [7, 8, 9, 10, 11]⟩,
   ⟨14, 2, none, [7, 8, 9, 10, 11]⟩, ⟨15, 3, none, [7, 8, 9, 10, 11]⟩]

theorem good_decides :
    (run G G.maxDepth good).decided = ⟨some ⟨0, 7⟩, some ⟨0, 7⟩⟩ := by decide +kernel

/-- `s3` and `b` are faulty: one fault in chain A, which it tolerates, and two in chain B. -/
def common : List Msg :=
  [⟨1, 0, some ⟨1, 1⟩, []⟩,
   ⟨2, 0, none, [1]⟩, ⟨3, 2, none, [1]⟩, ⟨4, 3, none, [1]⟩,
   -- `a`, `s2` and `s3` attest value 1 for chain A.
   ⟨5, 0, none, [2, 3, 4]⟩, ⟨6, 2, none, [2, 3, 4]⟩, ⟨7, 3, none, [2, 3, 4]⟩]

def later : List Msg :=
  [⟨8, 4, some ⟨2, 2⟩, []⟩,
   -- `s3` hides vote 7 and supports value 2 in chain B, together with `s1` and `b`.
   ⟨9, 1, none, [8]⟩, ⟨10, 3, none, [4, 8]⟩, ⟨11, 4, none, [8]⟩,
   ⟨12, 4, none, [9, 10, 11]⟩,
   -- To `a` and `s2`, chain B's newer support for value 2 releases them from value 1.
   ⟨13, 1, some ⟨3, 2⟩, [12]⟩,
   ⟨14, 0, none, [5, 13]⟩, ⟨15, 1, none, [13]⟩, ⟨16, 2, none, [6, 13]⟩,
   ⟨17, 0, none, [14, 15, 16]⟩, ⟨18, 1, none, [14, 15, 16]⟩, ⟨19, 2, none, [14, 15, 16]⟩]

def withoutVote7 : List Msg := (common ++ later).filter (·.id != 7)

def faulty : Validators := fun i => i == 3 || i == 4

instance (F : Validators) (d d' : DagState) : Decidable (Honest F d d') :=
  decidable_of_iff (∀ x ∈ d ++ d', ∀ y ∈ d ++ d', x.isVote = true → y.isVote = true →
    x.msg.signer = y.msg.signer → F x.msg.signer = false →
    x.msg.id = y.msg.id ∨ x.msg.id ∈ y.info.history ∨ y.msg.id ∈ x.info.history)
    (by simp only [Honest, List.mem_append]
        exact ⟨fun h x y hx hy => h x hx y hy, fun h x hx y hy => h x y hx hy⟩)

instance (ms ms' : List Msg) : Decidable (CollisionFree ms ms') := by
  unfold CollisionFree; infer_instance

/-- **One round is not enough.** If chains decided at depth 1, chain A could decide both values
although it is within its fault limit. Every other assumption of `self_agreement` holds. -/
theorem depth_one_forks :
    CollisionFree common withoutVote7 ∧
    Honest faulty (run G (fun _ => 1) common).dag (run G (fun _ => 1) withoutVote7).dag ∧
    G.common (G.mem .A) faulty ≤ G.faults .A ∧
    (run G (fun _ => 1) common).decided.get .A = some ⟨1, 1⟩ ∧
    (run G (fun _ => 1) withoutVote7).decided.get .A = some ⟨3, 2⟩ := by
  decide +kernel

/-- With the real depth, the first of those decisions does not happen. -/
theorem depth_two_waits : (run G G.maxDepth common).decided.get .A = none := by decide +kernel

end HPaxos.Examples
