import Exit.Main

/-! # Concrete runs, and what goes wrong with weaker rules -/

namespace Exit.Examples
open HPaxos (Chain)
open Exit

/-- `Merge::Skip` is 0. The lane decides merge 1, then merge 2. -/
def lane : Chain → List Nat → Nat → Prop := fun _ below v =>
  below = [] ∧ v = 1 ∨ below = [1] ∧ v = 2

theorem lane_agrees : Agrees lane := by
  rintro c c' below v v' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp_all

variable {rule : Rule Nat} {w : World Nat} {c : Chain}

/-- A chain applies the first merge as the lane says. -/
theorem hears (time : Nat) (h : w.now c = ⟨[], false⟩) :
    Step rule 5 lane none time w (w.put c ⟨[1], false⟩) := by
  refine .block c [1] ⟨none, ⟨[1], false⟩⟩ _ ?_ (by simp) (by simp [h, execute, Lane.settle])
  intro xs v below e _
  cases xs with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    exact .inl ⟨e.2.symm, e.1.symm⟩
  | cons x xs => simp at e

/-- And the second one. -/
theorem hears_more (time : Nat) (h : w.now c = ⟨[1], false⟩) :
    Step rule 5 lane none time w (w.put c ⟨[2, 1], false⟩) := by
  refine .block c [2, 1] ⟨none, ⟨[2, 1], false⟩⟩ _ ?_ (by simp)
    (by simp [h, execute, Lane.settle])
  intro xs v below e hs
  match xs with
  | [] =>
    simp only [List.nil_append, List.cons.injEq] at e
    exact .inr ⟨e.2.symm, e.1.symm⟩
  | [x] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    have := hs.length_le
    simp [h, ← e.2.2] at this
  | x :: y :: xs => simp at e

/-- A chain settles something itself. -/
theorem settles (opened : Option Nat) (time : Nat) (e : Exit Nat) (t : Lane Nat)
    (h : rule 5 c opened time (w.now c) e = some t)
    (hm : ∀ m, e.mark? = some m → m ∈ w.past (other c)) :
    Step rule 5 lane opened time w (w.put c t) :=
  .block c [] ⟨some e, t⟩ t (by simp) (by rintro _ m ⟨⟩ h; exact hm m h) (by simp [execute, h])

/-- Chain A applies merge 1, and nobody tells chain B. -/
def one : World Nat := World.start.put .A ⟨[1], false⟩

/-- Chain B gives up its say. -/
def two : World Nat := one.put .B ⟨[], true⟩

/-- Chain B follows. -/
def three : World Nat := two.put .B ⟨[1], false⟩

/-- **A commit stands.** Chain A may not abort what it has applied, and chain B follows. -/
theorem commit_survives : Reach (exit 0) 5 lane .start three ∧
    three.now .A = ⟨[1], false⟩ ∧ three.now .B = ⟨[1], false⟩ ∧ ⟨[], true⟩ ∈ three.past .B ∧
    exit 0 5 .A none 9 (two.now .A) (.abort ⟨[], true⟩) = none := by
  have s1 : Step (exit 0) 5 lane none 1 .start one := hears 1 rfl
  have s2 : Step (exit 0) 5 lane (some 2) 7 one two :=
    settles _ _ .yield _ (by decide) (by simp [Exit.mark?])
  have s3 : Step (exit 0) 5 lane (some 2) 8 two three :=
    settles _ _ (.follow ⟨[1], false⟩ [1]) _ (by decide) (by rintro m ⟨⟩; decide)
  exact ⟨.step (.step (.step .refl s1) s2) s3, by decide, by decide, by decide, by decide⟩

/-- An exit rule that is too weak lets the chains disagree, although the lane agrees. -/
def Forks (rule : Rule Nat) : Prop := ∃ w, Reach rule 5 lane .start w ∧
  ¬ ((w.now .A).applied <:+ (w.now .B).applied ∨ (w.now .B).applied <:+ (w.now .A).applied)

/-- Chain A aborts after a while without asking. -/
def impatient : Rule Nat := fun giveUp c opened time s e =>
  match c, opened, e with
  | .A, some t, .abort _ => if t + giveUp ≤ time then some ⟨0 :: s.applied, false⟩ else none
  | _, _, _ => exit 0 giveUp c opened time s e

/-- Chain B applies merge 1, and nobody tells chain A. -/
def alone : World Nat := World.start.put .B ⟨[1], false⟩

/-- **Chain A has to wait for chain B.** Otherwise chain B may just have committed. -/
theorem impatient_forks : Forks impatient := by
  have s1 : Step impatient 5 lane none 1 .start alone := hears 1 rfl
  have s2 : Step impatient 5 lane (some 0) 5 alone (alone.put .A ⟨[0], false⟩) :=
    settles _ _ (.abort ⟨[], false⟩) _ (by decide) (by rintro m ⟨⟩; decide)
  exact ⟨_, .step (.step .refl s1) s2, by decide⟩

/-- Chain A accepts that chain B gave up its say on any merge, not only on the next one. -/
def careless : Rule Nat := fun giveUp c opened time s e =>
  match c, e with
  | .A, .abort m => if m.yielded then some ⟨0 :: s.applied, false⟩ else none
  | _, _ => exit 0 giveUp c opened time s e

/-- After it followed, chain B applies merge 2. -/
def four : World Nat := three.put .B ⟨[2, 1], false⟩

/-- **An old mark says nothing.** Chain B gave up its say on the first merge, which chain A had applied
already. If chain A uses that to abort the second one, chain B may have committed it. -/
theorem careless_forks : Forks careless := by
  have s1 : Step careless 5 lane none 1 .start one := hears 1 rfl
  have s2 : Step careless 5 lane (some 2) 7 one two :=
    settles _ _ .yield _ (by decide) (by simp [Exit.mark?])
  have s3 : Step careless 5 lane (some 2) 8 two three :=
    settles _ _ (.follow ⟨[1], false⟩ [1]) _ (by decide) (by rintro m ⟨⟩; decide)
  have s4 : Step careless 5 lane none 9 three four := hears_more 9 (by decide)
  have s5 : Step careless 5 lane none 10 four (four.put .A ⟨[0, 1], false⟩) :=
    settles _ _ (.abort ⟨[], true⟩) _ (by decide) (by rintro m ⟨⟩; decide)
  exact ⟨_, .step (.step (.step (.step (.step .refl s1) s2) s3) s4) s5, by decide⟩

end Exit.Examples
