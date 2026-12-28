import Rollup.Main

/-! # A concrete run, and what goes wrong with weaker rules -/

namespace Rollup.Examples
open HPaxos (Chain)

/-- Merge 1 moves one token from A to B. Any other merge gives it back. -/
def moves : Moves Nat where
  old _ c := match c with | .A => 1 | .B => 0
  new v c := match c with
    | .A => if v = 1 then 0 else 1
    | .B => if v = 1 then 1 else 0

/-- The committees confirm merge 1, and nothing else. -/
def cert : Nat → Option Nat → Prop := fun k o => k = 0 ∧ o = some 1

theorem one : ∀ k o o', cert k o → cert k o' → o = o' := by
  rintro k _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl

/-- All tokens are on A. -/
def start : World Nat := .start fun c => match c with | .A => 1 | .B => 0

/-- A rollup after it joined. -/
def joined : Chain → State Nat
  | .A => ⟨[], some 1, 0, 0⟩
  | .B => ⟨[], some 0, 0, 0⟩

theorem joins (c : Chain) : Acts moves c (start.proven c) (joined c) := by
  cases c
  · exact .join 1 .done rfl (by decide)
  · exact .join 0 .done rfl (by decide)

/-- Chain B gets the token and withdraws it. -/
def got : State Nat := ⟨[some 1], none, 0, 1⟩

theorem gets : Acts moves .B (joined .B) got := .withdraw 1 (.apply (some 1) .done) (by decide)

/-- Chain A skips the merge, keeps its token and withdraws it. -/
def kept : State Nat := ⟨[none], none, 0, 1⟩

theorem keeps : Acts moves .A (joined .A) kept := .withdraw 1 (.apply none .done) (by decide)

variable {rules : Rules} {cert' : Nat → Option Nat → Prop}

/-- Both rollups have posted their joins. -/
def posted : World Nat := { start with posted := fun c => [joined c] }

theorem posts : ∃ es, Reach rules moves cert' 2 start es posted := by
  have s1 : Step rules moves cert' 2 start (.batch .A)
      { start with posted := put start.posted .A [joined .A] } := .batch .A _ rfl (joins .A)
  have s2 : Step rules moves cert' 2 { start with posted := put start.posted .A [joined .A] }
      (.batch .B) posted := by
    have := Step.batch (rules := rules) (cert := cert') (wait := 2)
      (w := { start with posted := put start.posted .A [joined .A] }) .B _ rfl (joins .B)
    have e : posted = { start with
        posted := put (put start.posted .A [joined .A]) .B [joined .B] } := by
      simp only [posted, World.mk.injEq, true_and, and_true]
      funext c; cases c <;> rfl
    rw [e]; exact this
  exact ⟨_, .step (.step .refl s1) s2⟩

/-- What the contract knows of the first merge. -/
def slots (s : Slot Nat) : Nat → Slot Nat := fun k => if k = 0 then s else ⟨none, none, false⟩

/-- Both joins are proven at time 0, and `rest` is posted on top. -/
def open_ (rest : Chain → List (State Nat)) : World Nat :=
  { start with posted := rest, proven := joined, slots := slots ⟨some 2, none, false⟩ }

theorem settled_joined (s : Nat → Slot Nat) (t : Nat) (c : Chain) : Settled s t (joined c) := by
  intro k o e; cases c <;> simp [joined] at e

/-- Both rollups prove their joins, whatever they posted since. -/
theorem proves (rest : Chain → List (State Nat)) :
    ∃ es, Reach rules moves cert' 2 { start with posted := fun c => rest c ++ [joined c] } es
      (open_ rest) := by
  have s1 := Step.prove (rules := rules) (moves := moves) (cert := cert') (wait := 2)
    (w := { start with posted := fun c => rest c ++ [joined c] }) .A (rest .A) [] (joined .A) rfl
    rfl fun _ => settled_joined _ _ _
  have s2 := Step.prove (rules := rules) (moves := moves) (cert := cert') (wait := 2)
    (w := { start with
      posted := put (fun c => rest c ++ [joined c]) .A (rest .A)
      proven := put start.proven .A (joined .A)
      slots := note 2 0 start.slots (joined .A) }) .B (rest .B) [] (joined .B) rfl
    rfl fun _ => settled_joined _ _ _
  refine ⟨_, Eq.mp (congrArg _ ?_) (Reach.step (.step .refl s1) s2)⟩
  simp only [open_, World.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    by_cases h : k = 0 <;> simp [h, note, slots, joined, start, World.start]
  · funext c; cases c <;> rfl
  · funext c; cases c <;> rfl

theorem trans {a b c : World Nat} (h : ∃ es, Reach rules moves cert' 2 a es b)
    (h' : ∃ es, Reach rules moves cert' 2 b es c) : ∃ es, Reach rules moves cert' 2 a es c := by
  obtain ⟨es, h⟩ := h
  obtain ⟨es', h'⟩ := h'
  induction h' with
  | refl => exact ⟨_, h⟩
  | step _ s ih => obtain ⟨_, r⟩ := ih; exact ⟨_, .step r s⟩

/-- The rollups post their joins, and `rest` on top of them. Then they prove the joins. -/
theorem opens (rest : Chain → List (State Nat))
    (h : ∃ es, Reach rules moves cert' 2 posted es
      { start with posted := fun c => rest c ++ [joined c] }) :
    ∃ es, Reach rules moves cert' 2 start es (open_ rest) := trans (trans posts h) (proves rest)

/-- Chain A posted nothing else, and chain B `got`. -/
def onlyB : Chain → List (State Nat) := fun c => match c with | .A => [] | .B => [got]

/-- Chain A posted `kept`, and chain B nothing else. -/
def onlyA : Chain → List (State Nat) := fun c => match c with | .A => [kept] | .B => []

theorem posts_got : Step rules moves cert' 2 posted (.batch .B)
    { start with posted := fun c => onlyB c ++ [joined c] } := by
  have := Step.batch (rules := rules) (cert := cert') (wait := 2) (w := posted) .B _ rfl gets
  refine Eq.mp (congrArg _ ?_) this
  simp only [posted, World.mk.injEq, true_and, and_true]
  funext c; cases c <;> rfl

theorem posts_kept : Step rules moves cert' 2 posted (.batch .A)
    { start with posted := fun c => onlyA c ++ [joined c] } := by
  have := Step.batch (rules := rules) (cert := cert') (wait := 2) (w := posted) .A _ rfl keeps
  refine Eq.mp (congrArg _ ?_) this
  simp only [posted, World.mk.injEq, true_and, and_true]
  funext c; cases c <;> rfl

/-- Chain B has built on the confirmed merge, although nothing is proven yet. -/
def fast : World Nat := { start with posted := fun c => onlyB c ++ [joined c] }

/-- The contract has run merge 1, and moved the token to the other bridge. -/
def ran (rest : Chain → List (State Nat)) : World Nat :=
  { open_ rest with
    slots := slots ⟨some 2, some 1, false⟩
    bridge := fun c => match c with | .A => 0 | .B => 1 }

theorem runs (rest : Chain → List (State Nat)) (hc : rules.certified = true → cert' 0 (some 1))
    (hp : rules.proven = true) (hb : rules.backing = true) :
    Step rules moves cert' 2 (open_ rest) .run (ran rest) := by
  have := Step.run (rules := rules) (moves := moves) (cert := cert') (wait := 2)
    (w := open_ rest) 0 2 1 hc rfl rfl rfl (fun _ => Nat.zero_lt_two)
    (by intro c; simp only [hp, ite_true]; cases c <;> exact ⟨rfl, rfl⟩) rfl
  refine Eq.mp (congrArg _ ?_) this
  simp only [ran, World.mk.injEq, true_and, and_true, hb, ite_true]
  refine ⟨?_, ?_⟩
  · funext k; by_cases h : k = 0 <;> simp [h, slots, open_]
  · funext c; cases c <;> rfl

theorem got_settled : Settled (slots ⟨some 2, some 1, false⟩) 0 got := by
  intro k o e
  match k with
  | 0 => simp [got] at e; subst e; rfl
  | k + 1 => simp [got] at e

/-- **Nobody waits for the L1.** Chain B's user withdraws the token in a batch that is posted before any join is
proven, so before the contract can run the merge. Later the L1 accepts that batch, and pays. -/
theorem confirmed_early : (∃ es, Reach {} moves cert 2 start es fast) ∧
    got ∈ fast.posted .B ∧ fast.proven .A = start.proven .A ∧ fast.proven .B = start.proven .B ∧
    (fast.slots 0).ran = none ∧
    ∃ es w, Reach {} moves cert 2 fast es w ∧ (w.slots 0).ran = some 1 ∧ w.paid .B = 1 := by
  refine ⟨?_, by simp [fast, onlyB], rfl, rfl, rfl, ?_⟩
  · obtain ⟨es, h⟩ := posts (rules := {}) (cert' := cert)
    exact ⟨_, .step h posts_got⟩
  · obtain ⟨es, h⟩ := proves (rules := {}) (cert' := cert) onlyB
    have s1 := runs (rules := {}) (cert' := cert) onlyB (fun _ => ⟨rfl, rfl⟩) rfl rfl
    have s2 := Step.prove (rules := {}) (moves := moves) (cert := cert) (wait := 2)
      (w := ran onlyB) .B [] [] got rfl rfl fun _ => got_settled
    have s3 := Step.pay (rules := {}) (moves := moves) (cert := cert) (wait := 2)
      (w := { ran onlyB with
        posted := put onlyB .B []
        proven := put joined .B got
        slots := note 2 0 (slots ⟨some 2, some 1, false⟩) got }) .B 1 (by decide) (by decide)
    exact ⟨_, _, .step (.step (.step h s1) s2) s3, by decide, by decide⟩

/-- A bridge has less than what its rollup has proven. -/
def Short (rules : Rules) : Prop := ∃ es w, Reach rules moves cert 2 start es w ∧
  ∃ c, w.bridge c < (w.proven c).out - w.paid c

/-- **The contract has to compare outcomes.** Otherwise chain A can prove that it skipped a merge that ran. -/
theorem unchecked_cannot_pay : Short { checked := false } := by
  obtain ⟨es, h⟩ := opens onlyA ⟨_, .step .refl (posts_kept (rules := { checked := false }) (cert' := cert))⟩
  have s1 := runs (rules := { checked := false }) (cert' := cert) onlyA (fun _ => ⟨rfl, rfl⟩) rfl rfl
  have s2 := Step.prove (rules := { checked := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := ran onlyA) .A [] [] kept rfl rfl (by simp)
  exact ⟨_, _, .step (.step h s1) s2, .A, by decide⟩

/-- **So it has to when users leave a dead rollup.** -/
theorem careless_cannot_pay : Short { careful := false } := by
  obtain ⟨es, h⟩ := opens onlyB ⟨_, .step .refl (posts_got (rules := { careful := false }) (cert' := cert))⟩
  have s1 := runs (rules := { careful := false }) (cert' := cert) onlyB (fun _ => ⟨rfl, rfl⟩) rfl rfl
  have s2 := Step.leave (rules := { careful := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := ran onlyB) .A kept keeps (by simp)
  exact ⟨_, _, .step (.step h s1) s2, .A, by decide⟩

/-- **A merge has to move the tokens behind it, too.** -/
theorem unbacked_cannot_pay : Short { backing := false } := by
  obtain ⟨es, h⟩ := opens onlyB ⟨_, .step .refl (posts_got (rules := { backing := false }) (cert' := cert))⟩
  have s1 := Step.run (rules := { backing := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := open_ onlyB) 0 2 1 (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl (fun _ => by decide)
    (by intro c; cases c <;> exact ⟨rfl, rfl⟩) rfl
  have s2 := Step.prove (rules := { backing := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := { open_ onlyB with
      slots := fun i => if i = 0 then { slots ⟨some 2, none, false⟩ 0 with ran := some 1 }
        else slots ⟨some 2, none, false⟩ i }) .B [] [] got rfl rfl
    (fun _ k o e => by
      match k with
      | 0 => simp [got] at e; subst e; rfl
      | k + 1 => simp [got] at e)
  exact ⟨_, _, .step (.step h s1) s2, .B, by decide⟩

/-- Chain A withdraws its token without any merge. -/
def spent : State Nat := ⟨[], none, 0, 1⟩

/-- **Joins have to be proven.** Otherwise chain A can give up its join after the merge ran, and withdraw the token. -/
theorem unproven_cannot_pay : Short { proven := false } := by
  obtain ⟨es, h⟩ := posts (rules := { proven := false }) (cert' := cert)
  have s1 := Step.prove (rules := { proven := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := posted) .B [] [] (joined .B) rfl rfl fun _ => settled_joined _ _ _
  have s2 := Step.run (rules := { proven := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := { posted with
      posted := put posted.posted .B []
      proven := put posted.proven .B (joined .B)
      slots := note 2 0 posted.slots (joined .B) }) 0 2 1 (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl
    (fun _ => by decide) (by intro c; cases c <;> exact ⟨rfl, rfl⟩) rfl
  refine ⟨_, _, .step (.step (.step h s1) s2) (.leave .A spent (.withdraw 1 .done ?_) ?_), .A, ?_⟩
  · decide
  · intro _ k o e; simp [spent] at e
  · decide

/-- **Nothing may run after the deadline.** Otherwise a merge that everybody saw skipped can still run. -/
theorem late_changes_outcome : ∃ es es' w w', Reach { punctual := false } moves cert 2 start es w ∧
    Reach { punctual := false } moves cert 2 w es' w' ∧
    (w.slots 0).outcome w.time = some none ∧ (w'.slots 0).outcome w'.time = some (some 1) := by
  obtain ⟨es, h⟩ := opens onlyB ⟨_, .step .refl (posts_got (rules := { punctual := false }) (cert' := cert))⟩
  have s1 := Step.block (rules := { punctual := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := open_ onlyB) 2 (by decide)
  have s2 := Step.run (rules := { punctual := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := { open_ onlyB with time := 2 }) 0 2 1 (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl (by simp)
    (by intro c; cases c <;> exact ⟨rfl, rfl⟩) rfl
  exact ⟨_, _, _, _, .step h s1, .step .refl s2, by decide, by decide⟩

/-- **Running a merge needs a certificate.** Otherwise anybody can run another merge than the confirmed one, in time.
Bridges can still pay then, but what was built on the confirmation is lost. -/
theorem uncertified_breaks_confirmation : cert 0 (some 1) ∧
    ∃ es w, Reach { certified := false } moves cert 2 start es w ∧
      (w.slots 0).outcome w.time = some (some 2) ∧ (w.slots 0).deadline = some 2 ∧ w.time < 2 := by
  obtain ⟨es, h⟩ := opens onlyB ⟨_, .step .refl (posts_got (rules := { certified := false }) (cert' := cert))⟩
  have s1 := Step.run (rules := { certified := false }) (moves := moves) (cert := cert) (wait := 2)
    (w := open_ onlyB) 0 2 2 (by simp) rfl rfl rfl (fun _ => by decide)
    (by intro c; cases c <;> exact ⟨rfl, rfl⟩) rfl
  exact ⟨⟨rfl, rfl⟩, _, _, .step h s1, by decide, by decide, by decide⟩

end Rollup.Examples
