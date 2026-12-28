import Rollup.Model

/-!
# The contract as a program

`exec` runs one call, or refuses it. `exec_sound` says that it only does what `Step` allows, so everything in `Main` holds
for it. `Conform.lean` compares it with the contract in `crates/merge/src/rollup.rs`.
-/

namespace Rollup
open HPaxos (Chain)
variable {V : Type}

/-- What a transaction in a rollup does. -/
inductive Act (V : Type) where
  | apply (o : Option V)
  | join (h : Nat)
  | withdraw (x : Nat)

def act (moves : Moves V) (c : Chain) (s : State V) : Act V → Option (State V)
  | .apply o =>
    some { s with closed := s.closed ++ [o], held := none, free := s.free + gain moves c s.held o }
  | .join h =>
    if s.held = none ∧ h ≤ s.free then some { s with held := some h, free := s.free - h } else none
  | .withdraw x =>
    if x ≤ s.free then some { s with free := s.free - x, out := s.out + x } else none

def acts (moves : Moves V) (c : Chain) : State V → List (Act V) → Option (State V)
  | s, [] => some s
  | s, a :: as => (act moves c s a).bind (acts moves c · as)

theorem acts_sound {moves : Moves V} {c : Chain} {r s t : State V} {as : List (Act V)}
    (h : Acts moves c r s) (e : acts moves c s as = some t) : Acts moves c r t := by
  induction as generalizing s with
  | nil => cases e; exact h
  | cons a as ih =>
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.mp e
    refine ih ?_ e
    cases a with
    | apply o => cases hu; exact .apply o h
    | join x =>
      simp only [act] at hu
      split at hu
      · rename_i g; cases hu; exact .join x h g.1 g.2
      · cases hu
    | withdraw x =>
      simp only [act] at hu
      split at hu
      · rename_i g; cases hu; exact .withdraw x h g
      · cases hu

/-- Whether the contract decided everything as this state has it. -/
def settled [DecidableEq V] (slots : Nat → Slot V) (time : Nat) (r : State V) : Bool :=
  r.closed.zipIdx.all fun (o, k) => (slots k).outcome time = some o

theorem settled_iff [DecidableEq V] {slots : Nat → Slot V} {time : Nat} {r : State V} :
    settled slots time r = true ↔ Settled slots time r := by
  simp [settled, Settled, List.all_eq_true, List.mem_zipIdx_iff_getElem?]
  exact forall_comm

/-- What somebody asks the contract. Numbers of batches count from the newest one. -/
inductive Call (V : Type) where
  | block (time : Nat)
  | batch (c : Chain) (as : List (Act V))
  | prove (c : Chain) (newer : Nat)
  | revert (c : Chain) (gone : Nat)
  | run (k : Nat) (v : V)
  | skip (k : Nat)
  | pay (c : Chain) (x : Nat)
  | leave (c : Chain) (as : List (Act V))

/-- Runs one call. Whoever calls `run` or `skip` has a certificate. -/
def exec [DecidableEq V] (moves : Moves V) (wait : Nat) (w : World V) : Call V → Option (World V)
  | .block time => if w.time < time then some { w with time } else none
  | .batch c as =>
    if w.left c then none else
    (acts moves c (w.top c) as).map fun after =>
      { w with posted := put w.posted c (after :: w.posted c) }
  | .prove c newer =>
    if w.left c then none else
    match (w.posted c)[newer]? with
    | none => none
    | some r =>
      if settled w.slots w.time r then
        some { w with
          posted := put w.posted c ((w.posted c).take newer), proven := put w.proven c r
          slots := note wait w.time w.slots r }
      else none
  | .revert c gone => some { w with posted := put w.posted c ((w.posted c).drop gone) }
  | .run k v =>
    match (w.slots k).deadline with
    | none => none
    | some d =>
      if (w.slots k).ran = none ∧ (w.slots k).skipped = false ∧ w.time < d ∧
          (w.proven .A).closed.length = k ∧ (w.proven .A).held = some (moves.old v .A) ∧
          (w.proven .B).closed.length = k ∧ (w.proven .B).held = some (moves.old v .B) ∧
          moves.new v .A + moves.new v .B = moves.old v .A + moves.old v .B then
        some { w with
          slots := fun i => if i = k then { w.slots k with ran := some v } else w.slots i
          bridge := fun c => w.bridge c + moves.new v c - moves.old v c }
      else none
  | .skip k =>
    if (w.slots k).ran = none then
      some { w with
        slots := fun i => if i = k then { w.slots k with skipped := true } else w.slots i }
    else none
  | .pay c x =>
    if w.paid c + x ≤ (w.proven c).out ∧ x ≤ w.bridge c then
      some { w with
        bridge := put w.bridge c (w.bridge c - x), paid := put w.paid c (w.paid c + x) }
    else none
  | .leave c as =>
    (acts moves c (w.proven c) as).bind fun after =>
      if settled w.slots w.time after then
        some { w with
          posted := put w.posted c [], proven := put w.proven c after, left := put w.left c true }
      else none

/-- What a call needs a certificate for. -/
def Call.Certified (cert : Nat → Option V → Prop) : Call V → Prop
  | .run k v => cert k (some v)
  | .skip k => cert k none
  | _ => True

/-- **The program follows the rules.** -/
theorem exec_sound [DecidableEq V] {moves : Moves V} {cert : Nat → Option V → Prop} {wait : Nat}
    {w w' : World V} {call : Call V} (hc : call.Certified cert)
    (h : exec moves wait w call = some w') : ∃ e, Step {} moves cert wait w e w' := by
  cases call with
  | block time =>
    simp only [exec] at h
    split at h <;> cases h
    exact ⟨_, .block time ‹_›⟩
  | batch c as =>
    simp only [exec] at h
    split at h
    · cases h
    · obtain ⟨after, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, .batch c after (Bool.eq_false_iff.mpr ‹_›) (acts_sound .done ha)⟩
  | prove c newer =>
    simp only [exec] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hl _ r hr
        split at h <;> cases h
        rename_i hs
        obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp hr
        refine ⟨_, .prove c ((w.posted c).take newer) ((w.posted c).drop (newer + 1)) r
          (Bool.eq_false_iff.mpr hl) ?_ fun _ => settled_iff.mp hs⟩
        rw [← e, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  | revert c gone =>
    simp only [exec] at h
    cases h
    exact ⟨_, .revert c ((w.posted c).take gone) _ (List.take_append_drop ..).symm⟩
  | run k v =>
    simp only [exec] at h
    split at h
    · cases h
    · rename_i d hd
      split at h <;> cases h
      rename_i g
      obtain ⟨hr, hs, ht, a, a', b, b', hv⟩ := g
      exact ⟨_, .run k d v (fun _ => hc) hr hs hd (fun _ => ht)
        (by intro c; cases c <;> simp_all) hv⟩
  | skip k =>
    simp only [exec] at h
    split at h <;> cases h
    exact ⟨_, .skip k hc ‹_›⟩
  | pay c x =>
    simp only [exec] at h
    split at h <;> cases h
    rename_i g
    exact ⟨_, .pay c x g.1 g.2⟩
  | leave c as =>
    obtain ⟨after, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    exact ⟨_, .leave c after (acts_sound .done ha) fun _ => settled_iff.mp ‹_›⟩

end Rollup
