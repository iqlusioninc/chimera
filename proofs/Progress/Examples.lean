import Progress.Main

/-! # Concrete runs -/

namespace Progress.Examples
open HPaxos Restart

/-- Two chains with the same four validators. -/
def G : Graph := .plain 4 fun _ i => decide (i < 4)

theorem valid : G.Valid := Graph.plain_valid (by intro c; cases c <;> decide) (by decide)

/-! ## The assumptions can hold

Validator 3 never says anything. The others decide within the first tick. -/

inductive Event
  | hear (m : Msg)
  | cast (id : Nat)

def happen (leader : Nat → Nat) (me round : Nat) (a : Acceptor) : Event → Option Acceptor
  | .hear m =>
    if (m.signer == me && m.body.isNone)
        || m.body.any (fun b => !(decide (b.round ≤ round) && m.signer == leader b.round))
    then none else a.add G me m
  | .cast id =>
    if a.node.dag.any (·.msg.id == id) then none
    else (a.poll G me round).bind fun refs => a.add G me ⟨id, me, none, refs⟩

theorem act_of_happen {leader : Nat → Nat} {me round : Nat} {a a' : Acceptor} {e : Event}
    (h : happen leader me round a e = some a') : Act G leader me round a a' := by
  cases e with
  | hear m =>
    simp only [happen] at h
    split at h
    · cases h
    rename_i hc
    simp only [Bool.or_eq_true, not_or] at hc
    refine .learn (fun h1 h2 => absurd ?_ hc.1) (fun b hb => ?_) h
    · simp [h1, h2]
    · have := hc.2
      simp only [hb, Option.any_some, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at this
      exact this
  | cast id =>
    simp only [happen] at h
    split at h
    · cases h
    rename_i hc
    obtain ⟨refs, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact .vote h1 (by simpa using hc) h2

def play (leader : Nat → Nat) (me round : Nat) (a : Acceptor) : List Event → Option Acceptor
  | [] => some a
  | e :: l => (happen leader me round a e).bind fun a' => play leader me round a' l

theorem Acts.head {leader : Nat → Nat} {me round : Nat} {a b c : Acceptor}
    (h : Act G leader me round a b) (h' : Acts G leader me round b c) :
    Acts G leader me round a c := by
  induction h' with
  | refl => exact .step .refl h
  | step _ h2 ih => exact .step ih h2

theorem acts_of_play {leader : Nat → Nat} {me round : Nat} {l : List Event} :
    ∀ {a a' : Acceptor}, play leader me round a l = some a' → Acts G leader me round a a' := by
  induction l with
  | nil => intro a a' h; simp only [play, Option.some.injEq] at h; subst h; exact .refl
  | cons e l ih =>
    intro a a' h
    obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Acts.head (act_of_happen h1) (ih h2)

def p : Msg := ⟨1, 0, some ⟨0, 7⟩, []⟩
def first (i : Nat) : Msg := ⟨2 + i, i, none, [1]⟩
def second (i : Nat) : Msg := ⟨5 + i, i, none, [2, 3, 4]⟩

def events (i : Nat) : List Event :=
  let others := [0, 1, 2].filter (· != i)
  [.hear p, .cast (2 + i)] ++ others.map (.hear ∘ first) ++ [.cast (5 + i)]
    ++ others.map (.hear ∘ second)

def T : Timing := ⟨leaderAt 4 0, servesAt 4 .A, fun r => r + 1, 1⟩
def H : Validators := fun i => decide (i < 3)

def final (i : Nat) : Acceptor := (play T.leader i 0 .new (events i)).getD .new

def R : Run := ⟨fun i t => if t = 0 then .new else final i, fun _ _ => 0⟩

theorem honest {i : Nat} (h : H i = true) : i ∈ [0, 1, 2] := by
  simp only [H, decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem decided_after {t : Nat} (h : 0 < t) : ¬ R.Open H .A t := by
  intro ho
  have h1 := ho 0 rfl
  have : (final 0).node.decided.get .A = some ⟨0, 7⟩ := by decide +kernel
  simp only [R, show t ≠ 0 by omega, ite_false, this] at h1
  cases h1

theorem dag_cases {i t : Nat} {e : Entry} (h : e ∈ (R.state i t).node.dag) :
    0 < t ∧ e ∈ (final i).node.dag := by
  simp only [R] at h
  split at h
  · simp [Acceptor.new, Node.empty] at h
  · exact ⟨by omega, h⟩

/-- The assumptions of `Stable.decides` hold in a concrete run with a dead validator. -/
theorem stable : Stable G .A H T R 0 where
  quorum v := by show G.isQuorum .A 0 H = true; decide
  members i hi := by
    simp only [H, decide_eq_true_eq] at hi
    simp only [G, Graph.plain, decide_eq_true_eq]; omega
  logs i _ := ⟨[], ⟨1, 0⟩, rfl⟩
  rounds i _ e he := by have := (dag_cases he).1; omega
  acts i hi t _ := by
    by_cases ht : t = 0
    · subst ht
      have : ∀ i ∈ [0, 1, 2], play T.leader i 0 .new (events i) = some (final i) := by
        decide +kernel
      exact acts_of_play (this i (honest hi))
    · simp only [R, ht, show t + 1 ≠ 0 by omega, ite_false]; exact .refl
  prompt i hi t _ := by
    have h0 : ∀ i ∈ [0, 1, 2], Acceptor.poll G i 0 .new = none := by decide +kernel
    have h1 : ∀ i ∈ [0, 1, 2], (final i).poll G i 0 = none := by decide +kernel
    simp only [R]
    split
    · exact h0 i (honest hi)
    · exact h1 i (honest hi)
  same i j hi hj t t' e he e' he' h := by
    have : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∀ e ∈ (final i).node.dag, ∀ e' ∈ (final j).node.dag,
        e.msg.id = e'.msg.id → e.msg = e'.msg := by decide +kernel
    exact this i (honest hi) j (honest hj) e (dag_cases he).2 e' (dag_cases he').2 h
  delivered i j hi hj t _ e he _ _ := by
    have : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∀ e ∈ (final i).node.dag,
        ∃ e' ∈ (final j).node.dag, e'.msg = e.msg := by decide +kernel
    obtain ⟨e', h1, h2⟩ := this i (honest hi) j (honest hj) e (dag_cases he).2
    exact ⟨e', by simp only [R, T, show t + 1 ≠ 0 by omega, ite_false]; exact h1, h2⟩
  forward _ _ _ := Nat.le_refl _
  ends i _ t _ r _ ho := absurd ho (decided_after (by simp only [T]; omega))
  enters i _ t _ h := absurd h (Nat.lt_irrefl _)
  proposes r _ _ t ht _ _ ho := absurd ho (decided_after (by omega))
  once r _ i j hi hj t t' e he e' he' v v' hb hb' := by
    have : ∀ i ∈ [0, 1, 2], ∀ e ∈ (final i).node.dag, e.msg.body ≠ none → e.msg = p := by
      decide +kernel
    rw [this i (honest hi) e (dag_cases he).2 (by simp [hb]),
      this j (honest hj) e' (dag_cases he').2 (by simp [hb'])]
  grows n := ⟨n, fun r h => by simp only [T]; omega⟩
  rotates n := by
    obtain ⟨r, h1, h2, h3⟩ := leaders_rotate (n := 4) (i := 0) (by omega) 0 .A n
    exact ⟨r, h1, by simp only [T, h2]; rfl, h3⟩

/-! ## Why the first vote references so little -/

/-- Validators 1 and 2 voted for value 1. Faulty validator 3 completed that quorum with message 6,
which it showed to nobody but validator 1. The new leader proposes value 9 with message 7. -/
def revealed : Acceptor :=
  [⟨1, 3, some ⟨0, 1⟩, []⟩, ⟨2, 1, none, [1]⟩, ⟨3, 2, none, [1]⟩, ⟨4, 3, none, [1]⟩,
    ⟨6, 3, none, [2, 3, 4]⟩, ⟨7, 0, some ⟨1, 9⟩, [2, 3]⟩].foldl
    (fun a m => (a.add G 1 m).getD a) .new

/-- **Referencing everything lets a faulty validator spoil a vote.** Then validator 1 cannot support
the honest proposal, and the leader could not have known. The vote that `poll` asks for can. -/
theorem revealing_spoils_votes :
    ((evaluate G G.maxDepth revealed.node.dag ⟨8, 1, none, revealed.tips⟩).map (·.fresh.a))
      = some false ∧
    revealed.poll G 1 1 = some [7] ∧
    ((evaluate G G.maxDepth revealed.node.dag ⟨8, 1, none, [7]⟩).map (·.fresh.a)) = some true := by
  decide +kernel

end Progress.Examples
