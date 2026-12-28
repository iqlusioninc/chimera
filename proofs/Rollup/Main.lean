import Rollup.Model
import Merge.Main

/-!
# Rollups agree on every merge, their bridges can pay, and confirmations hold

`Inv` says that a rollup which has not applied a merge that ran still has the join that it closes, and that each
bridge has what its rollup is worth. It only talks about proven states, since any other can be given up.
-/

namespace Rollup
open HPaxos (Chain)
open scoped List
variable {V : Type} {moves : Moves V} {cert : Nat → Option V → Prop} {wait : Nat}

/-! ## Outcomes are final -/

theorem outcome_ran {s : Slot V} {time : Nat} {v : V} :
    s.outcome time = some (some v) ↔ s.ran = some v := by
  unfold Slot.outcome
  cases s.ran with
  | some x => simp
  | none => cases s.skipped <;> cases s.deadline <;> simp

theorem outcome_skipped {s : Slot V} {time : Nat} : s.outcome time = some none ↔
    s.ran = none ∧ (s.skipped = true ∨ ∃ d, s.deadline = some d ∧ d ≤ time) := by
  unfold Slot.outcome
  cases s.ran with
  | some x => simp
  | none => cases s.skipped <;> cases s.deadline <;> simp

/-- What was settled stays that way. -/
def Keeps (s : Nat → Slot V) (time : Nat) (s' : Nat → Slot V) (time' : Nat) : Prop :=
  ∀ k o, (s k).outcome time = some o → (s' k).outcome time' = some o

theorem Keeps.trans {s s' s'' : Nat → Slot V} {t t' t'' : Nat} (h : Keeps s t s' t')
    (h' : Keeps s' t' s'' t'') : Keeps s t s'' t'' := fun k o e => h' k o (h k o e)

theorem keeps_later {s : Nat → Slot V} {t t' : Nat} (h : t ≤ t') : Keeps s t s t' := by
  intro k o e
  cases o with
  | some v => exact outcome_ran.mpr (outcome_ran.mp e)
  | none =>
    obtain ⟨a, b⟩ := outcome_skipped.mp e
    exact outcome_skipped.mpr ⟨a, b.imp id fun ⟨d, b, l⟩ => ⟨d, b, Nat.le_trans l h⟩⟩

theorem note_ran (time : Nat) (s : Nat → Slot V) (r : State V) (k : Nat) :
    (note wait time s r k).ran = (s k).ran := by
  unfold note; split <;> rfl

theorem keeps_note {time : Nat} {s : Nat → Slot V} {r : State V} :
    Keeps s time (note wait time s r) time := by
  intro k o e
  cases o with
  | some v => exact outcome_ran.mpr ((note_ran ..).trans (outcome_ran.mp e))
  | none =>
    obtain ⟨a, b⟩ := outcome_skipped.mp e
    refine outcome_skipped.mpr ⟨(note_ran ..).trans a, b.imp (fun b => ?_) fun ⟨d, b, l⟩ => ⟨d, ?_, l⟩⟩
    · unfold note; split <;> exact b
    · simp [note, b]

theorem keeps_run {time k d : Nat} {s : Nat → Slot V} {v : V} (hr : (s k).ran = none)
    (hs : (s k).skipped = false) (hd : (s k).deadline = some d) (ht : time < d) :
    Keeps s time (fun i => if i = k then { s k with ran := some v } else s i) time := by
  intro i o e
  by_cases h : i = k
  · subst h
    simp [Slot.outcome, hr, hs, hd, Nat.not_le.mpr ht] at e
  · simpa [h] using e

theorem keeps_skip {time k : Nat} {s : Nat → Slot V} (hr : (s k).ran = none) :
    Keeps s time (fun i => if i = k then { s k with skipped := true } else s i) time := by
  intro i o e
  by_cases h : i = k
  · subst h
    cases o with
    | some v => rw [outcome_ran.mp e] at hr; cases hr
    | none => simp [Slot.outcome, hr]
  · simpa [h] using e

theorem Step.keeps {w w' : World V} {e : Event} (h : Step {} moves cert wait w e w') :
    Keeps w.slots w.time w'.slots w'.time := by
  cases h with
  | block time ht => exact keeps_later (Nat.le_of_lt ht)
  | prove => exact keeps_note
  | run k d v _ hr hs hd ht => exact keeps_run hr hs hd (ht rfl)
  | skip k _ hr => exact keeps_skip hr
  | _ => exact fun _ _ e => e

theorem Reach.keeps {w w' : World V} {es : List Event} (h : Reach {} moves cert wait w es w') :
    Keeps w.slots w.time w'.slots w'.time := by
  induction h with
  | refl => exact fun _ _ e => e
  | step _ s ih => exact ih.trans s.keeps

/-! ## States of a rollup -/

/-- What a rollup has, and will get for a merge that ran. -/
def worth (moves : Moves V) (slots : Nat → Slot V) (c : Chain) (r : State V) : Nat :=
  r.free + r.out + gain moves c r.held (slots r.closed.length).ran

/-- If a rollup has not applied a merge that ran, it still has the join. -/
def Joined (moves : Moves V) (slots : Nat → Slot V) (c : Chain) (r : State V) : Prop :=
  ∀ k v, (slots k).ran = some v →
    k < r.closed.length ∨ k = r.closed.length ∧ r.held = some (moves.old v c)

theorem Acts.trans {c : Chain} {r s t : State V} (h : Acts moves c r s) (h' : Acts moves c s t) :
    Acts moves c r t := by
  induction h' with
  | done => exact h
  | apply o _ ih => exact .apply o ih
  | join x _ a b ih => exact .join x ih a b
  | withdraw x _ a ih => exact .withdraw x ih a

/-- If a rollup has applied what the contract decided, it is worth as much as before. -/
theorem Acts.spec {c : Chain} {slots : Nat → Slot V} {time : Nat} {r s : State V}
    (h : Acts moves c r s) (hs : Settled slots time s) (hj : Joined moves slots c r) :
    Joined moves slots c s ∧ r.out ≤ s.out ∧ worth moves slots c s = worth moves slots c r := by
  induction h with
  | done => exact ⟨hj, Nat.le_refl _, rfl⟩
  | @apply s o _ ih =>
    have below : Settled slots time s := fun k o' e => hs k o' (by
      have lt : k < s.closed.length := (List.getElem?_eq_some_iff.mp e).1
      simpa only [List.getElem?_append_left lt] using e)
    have ho := hs s.closed.length o (by simp)
    obtain ⟨f, l, w⟩ := ih below
    refine ⟨fun k v e => .inl ?_, l, ?_⟩
    · rcases f k v e with h | ⟨h, _⟩ <;> simp <;> omega
    · rw [← w]
      simp only [worth]
      have : gain moves c s.held o = gain moves c s.held (slots s.closed.length).ran := by
        cases o with
        | some v => rw [outcome_ran.mp ho]
        | none => rw [(outcome_skipped.mp ho).1]
      simp only [gain] at this ⊢
      omega
  | @join s x _ hn hx ih =>
    obtain ⟨f, l, w⟩ := ih hs
    have nr : (slots s.closed.length).ran = none := by
      cases e : (slots s.closed.length).ran with
      | none => rfl
      | some v =>
        rcases f _ v e with h | ⟨_, h⟩
        · omega
        · rw [hn] at h; cases h
    refine ⟨fun k v e => ?_, l, ?_⟩
    · rcases f k v e with h | ⟨h, _⟩
      · exact .inl h
      · subst h; rw [nr] at e; cases e
    · rw [← w]; simp only [worth, hn, nr, gain]; omega
  | @withdraw s x _ hx ih =>
    obtain ⟨f, l, w⟩ := ih hs
    refine ⟨f, Nat.le_trans l (Nat.le_add_right ..), ?_⟩
    rw [← w]; simp only [worth]; omega

/-! ## The invariant -/

structure Inv (moves : Moves V) (wait total : Nat) (w : World V) : Prop where
  settled : ∀ c, Settled w.slots w.time (w.proven c)
  joined : ∀ c, Joined moves w.slots c (w.proven c)
  worth : ∀ c, worth moves w.slots c (w.proven c) = w.bridge c + w.paid c
  order : ∀ c, (w.line c).Pairwise fun new old => Acts moves c old new
  paid : ∀ c, w.paid c ≤ (w.proven c).out
  total : w.bridge .A + w.paid .A + (w.bridge .B + w.paid .B) = total
  /-- A proven join has a deadline. -/
  noted : ∀ c, w.left c = false → (w.proven c).held.isSome →
    ∃ d, (w.slots (w.proven c).closed.length).deadline = some d
  soon : ∀ k d, (w.slots k).deadline = some d → d ≤ w.time + wait

theorem Inv.start (tokens : Chain → Nat) :
    Inv moves wait (tokens .A + tokens .B) (World.start tokens) := by
  constructor <;> simp [World.start, World.line, Rollup.worth, gain, Settled, Joined]

theorem Settled.keep {s s' : Nat → Slot V} {t t' : Nat} {r : State V} (h : Settled s t r)
    (k : Keeps s t s' t') : Settled s' t' r := fun i o e => k i o (h i o e)

theorem Joined.congr {s s' : Nat → Slot V} (h : ∀ k, (s' k).ran = (s k).ran) {c : Chain}
    {r : State V} (j : Joined moves s c r) : Joined moves s' c r :=
  fun k v e => j k v ((h k).symm.trans e)

theorem worth_congr {s s' : Nat → Slot V} (h : ∀ k, (s' k).ran = (s k).ran) (c : Chain)
    (r : State V) : Rollup.worth moves s' c r = Rollup.worth moves s c r := by
  simp only [Rollup.worth, h]

/-- Every posted state comes after the proven one. -/
theorem Inv.after {total : Nat} {w : World V} (I : Inv moves wait total w) {c : Chain}
    {r : State V} (h : r ∈ w.posted c) : Acts moves c (w.proven c) r :=
  (List.pairwise_append.mp (I.order c)).2.2 r h _ (by simp)

theorem Inv.step {total : Nat} {w w' : World V} {e : Event}
    (I : Inv moves wait total w) (h : Step {} moves cert wait w e w') : Inv moves wait total w' := by
  have keeps := h.keeps
  have settled := fun c => (I.settled c).keep keeps
  cases h with
  | block time ht =>
    exact ⟨settled, I.joined, I.worth, I.order, I.paid, I.total, I.noted,
      fun k d hd => by have := I.soon k d hd; simp only; omega⟩
  | batch c after hl ha =>
    refine ⟨settled, I.joined, I.worth, fun c' => ?_, I.paid, I.total, I.noted, I.soon⟩
    by_cases h : c' = c
    · subst h
      have o := I.order c'
      simp only [World.line, put, ite_true, List.cons_append] at o ⊢
      refine List.pairwise_cons.mpr ⟨fun r hr => ?_, o⟩
      unfold World.top at ha
      cases hp : w.posted c' with
      | nil =>
        rw [hp] at hr ha
        simp only [List.nil_append, List.mem_singleton] at hr
        subst hr; exact ha
      | cons x xs =>
        rw [hp] at hr ha o
        simp only [List.cons_append, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ha
        · exact ((List.pairwise_cons.mp o).1 r hr).trans ha
    · simpa only [World.line, put, h, ite_false] using I.order c'
  | prove c newer older r hl hp hs =>
    have ran := note_ran (wait := wait) w.time w.slots r
    obtain ⟨j, o, e⟩ := (I.after (c := c) (r := r) (by simp [hp])).spec (hs rfl) (I.joined c)
    refine ⟨fun c' => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, I.total,
      fun c' hl' hh => ?_, fun k d hd => ?_⟩
    · by_cases h : c' = c
      · subst h; simp only [put, ite_true]; exact (hs rfl).keep keeps
      · simpa only [put, h, ite_false] using settled c'
    · by_cases h : c' = c
      · subst h; simp only [put, ite_true]; exact j.congr ran
      · simpa only [put, h, ite_false] using (I.joined c').congr ran
    · refine (worth_congr ran c' _).trans ?_
      by_cases h : c' = c
      · subst h; simp only [put, ite_true]; exact e.trans (I.worth _)
      · simpa only [put, h, ite_false] using I.worth c'
    · have p := I.order c'
      by_cases h : c' = c
      · subst h
        simp only [World.line, put, ite_true, hp, List.append_assoc] at p ⊢
        exact p.sublist ((List.Sublist.refl _).append (by simp))
      · simpa only [World.line, put, h, ite_false] using p
    · by_cases h : c' = c
      · subst h; simp only [put, ite_true]; exact Nat.le_trans (I.paid _) o
      · simpa only [put, h, ite_false] using I.paid c'
    · have noted : ∀ k d, (w.slots k).deadline = some d →
          (note wait w.time w.slots r k).deadline = some d := fun k d e => by simp [note, e]
      by_cases h : c' = c
      · subst h
        simp only [put, ite_true] at hh ⊢
        cases e : (w.slots r.closed.length).deadline with
        | some d => exact ⟨d, noted _ _ e⟩
        | none => exact ⟨w.time + wait, by simp [note, hh, e]⟩
      · simp only [put, h, ite_false] at hh ⊢
        obtain ⟨d, e⟩ := I.noted c' hl' hh
        exact ⟨d, noted _ _ e⟩
    · simp only [note] at hd
      split at hd
      · simp at hd; simp only; omega
      · exact I.soon k d hd
  | revert c gone kept hp =>
    refine ⟨settled, I.joined, I.worth, fun c' => ?_, I.paid, I.total, I.noted, I.soon⟩
    have p := I.order c'
    by_cases h : c' = c
    · subst h
      simp only [World.line, put, ite_true, hp, List.append_assoc] at p ⊢
      exact p.sublist (List.sublist_append_right ..)
    · simpa only [World.line, put, h, ite_false] using p
  | skip k _ hr =>
    have ran : ∀ i, (if i = k then { w.slots k with skipped := true } else w.slots i).ran
        = (w.slots i).ran := fun i => by split <;> simp_all
    have dead : ∀ i, (if i = k then { w.slots k with skipped := true } else w.slots i).deadline
        = (w.slots i).deadline := fun i => by split <;> simp_all
    exact ⟨settled, fun c => (I.joined c).congr ran,
      fun c => (worth_congr ran c _).trans (I.worth c), I.order, I.paid, I.total,
      fun c hl hh => by simpa only [dead] using I.noted c hl hh,
      fun i d hd => I.soon i d (by simpa only [dead] using hd)⟩
  | run k d v _ hr hs hd ht hj hv =>
    simp only [ite_true] at hj
    have before : ∀ c, (w.proven c).free + (w.proven c).out + moves.old v c
        = w.bridge c + w.paid c := by
      intro c
      have := I.worth c
      simpa only [Rollup.worth, (hj c).1, (hj c).2, hr, gain] using this
    have enough : ∀ c, moves.old v c ≤ w.bridge c := by
      intro c
      have := before c
      have := I.paid c
      omega
    refine ⟨settled, fun c i x e => ?_, fun c => ?_, I.order, I.paid, ?_, fun c hl hh => ?_,
      fun i x e => ?_⟩
    · by_cases h : i = k
      · simp only [h, ite_true, Option.some.injEq] at e
        subst e; exact .inr ⟨h.trans (hj c).1.symm, (hj c).2⟩
      · simp only [h, ite_false] at e
        exact I.joined c i x e
    · have a := before c
      have b := enough c
      simp only [Rollup.worth, (hj c).1, (hj c).2, ite_true, gain]
      omega
    · have a := enough .A
      have b := enough .B
      have t := I.total
      simp only [ite_true]; omega
    · obtain ⟨x, e⟩ := I.noted c hl hh
      refine ⟨x, ?_⟩
      simp only
      split
      · rename_i h; rw [h] at e; exact e
      · exact e
    · simp only at e
      split at e
      · exact I.soon k x e
      · exact I.soon i x e
  | pay c x hx enough =>
    refine ⟨settled, I.joined, fun c' => ?_, I.order, fun c' => ?_, ?_, I.noted, I.soon⟩
    · have := I.worth c'
      by_cases h : c' = c
      · subst h; simp only [put, ite_true]; exact this.trans (by omega)
      · simpa only [put, h, ite_false] using this
    · by_cases h : c' = c
      · subst h; simpa only [put, ite_true] using hx
      · simpa only [put, h, ite_false] using I.paid c'
    · have := I.total
      cases c <;> simp [put] <;> omega
  | leave c after ha hs =>
    obtain ⟨j, o, e⟩ := ha.spec (hs rfl) (I.joined c)
    refine ⟨fun c' => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, I.total,
      fun c' hl hh => ?_, I.soon⟩ <;> by_cases h : c' = c
    · subst h; simp only [put, ite_true]; exact hs rfl
    · simpa only [put, h, ite_false] using settled c'
    · subst h; simp only [put, ite_true]; exact j
    · simpa only [put, h, ite_false] using I.joined c'
    · subst h; simp only [put, ite_true]; exact e.trans (I.worth _)
    · simpa only [put, h, ite_false] using I.worth c'
    · subst h; simp [World.line, put]
    · simpa only [World.line, put, h, ite_false] using I.order c'
    · subst h; simp only [put, ite_true]; exact Nat.le_trans (I.paid _) o
    · simpa only [put, h, ite_false] using I.paid c'
    · simp [put, h] at hl
    · simp only [put, h, ite_false] at hl hh ⊢; exact I.noted c' hl hh

theorem Inv.reach {total : Nat} {w w' : World V} {es : List Event}
    (I : Inv moves wait total w) (h : Reach {} moves cert wait w es w') : Inv moves wait total w' := by
  induction h with
  | refl => exact I
  | step _ s ih => exact ih.step s

/-! ## Results that need no committee

They hold for any `cert`, so also if every sequencer is faulty. -/

section Main
variable {tokens : Chain → Nat} {es es' : List Event} {w w' : World V}

/-- **Outcomes are final.** Once a merge ran, or it was skipped, or its deadline passed, that never changes. -/
theorem outcomes_are_final (h : Reach {} moves cert wait w es w') {k : Nat} {o : Option V}
    (ho : (w.slots k).outcome w.time = some o) : (w'.slots k).outcome w'.time = some o :=
  h.keeps k o ho

/-- **Rollups agree on every merge.** Take what the two rollups, or one of them, have proven at any two times.
Whatever merge both have applied ran on both, or was skipped by both. -/
theorem rollups_agree (h : Reach {} moves cert wait (.start tokens) es w)
    (h' : Reach {} moves cert wait w es' w') {c c' : Chain} (k : Nat) {o o' : Option V}
    (hk : (w.proven c).closed[k]? = some o) (hk' : (w'.proven c').closed[k]? = some o') :
    o = o' := by
  have I := (Inv.start (moves := moves) (wait := wait) tokens).reach h
  have a := h'.keeps k o (I.settled c k o hk)
  have b := (I.reach h').settled c' k o' hk'
  exact Option.some.inj (a.symm.trans b)

/-- **Bridges can pay.** Each one has all that is proven and not paid yet. -/
theorem bridges_can_pay (h : Reach {} moves cert wait (.start tokens) es w) (c : Chain) :
    (w.proven c).out - w.paid c ≤ w.bridge c := by
  have := ((Inv.start (moves := moves) (wait := wait) tokens).reach h).worth c
  simp only [worth] at this; omega

/-- **Tokens never appear or disappear.** Whenever neither rollup has an open join in its proven state, they have as
many together, with those withdrawn, as at the start. -/
theorem tokens_conserved (h : Reach {} moves cert wait (.start tokens) es w)
    (none_open : ∀ c, (w.proven c).held = none) :
    (w.proven .A).free + (w.proven .A).out + ((w.proven .B).free + (w.proven .B).out)
      = tokens .A + tokens .B := by
  have I := (Inv.start (moves := moves) (wait := wait) tokens).reach h
  have x := I.worth .A
  have y := I.worth .B
  have t := I.total
  simp only [worth, none_open, gain] at x y; omega

/-- **A rollup can always unlock alone.** Take any of its states with an open join that the contract would accept, such
as the proven one. The rollup proves it, waits for at most `wait`, and proves one more batch. The other
rollup does nothing, and nobody needs a certificate. -/
theorem can_unlock_alone (hw : 0 < wait) (h : Reach {} moves cert wait (.start tokens) es w)
    {c : Chain} {r : State V} (hr : r ∈ w.line c) (hl : w.left c = false)
    (hs : Settled w.slots w.time r) (hh : r.held.isSome) :
    ∃ es' w', Reach {} moves cert wait w es' w' ∧
      (∀ e ∈ es', e = .block ∨ e = .prove c ∨ e = .revert c ∨ e = .batch c) ∧
      w'.time = w.time + wait ∧ (w'.proven c).held = none ∧
      ∃ o, (w'.proven c).closed = r.closed ++ [o] := by
  -- First, a world in which this state is proven.
  obtain ⟨es1, u, r1, e1, t1, l1, p1⟩ : ∃ es1 u, Reach {} moves cert wait w es1 u ∧
      (∀ e ∈ es1, e = .block ∨ e = .prove c ∨ e = .revert c ∨ e = .batch c) ∧ u.time = w.time ∧
      u.left c = false ∧ u.proven c = r := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨newer, older, hp⟩ := List.append_of_mem hr
      exact ⟨_, _, .step .refl (.prove c newer older r hl hp fun _ => hs), by simp, rfl, hl,
        by simp [put]⟩
    · exact ⟨[], w, .refl, by simp, rfl, hl, (List.mem_singleton.mp hr).symm⟩
  have I := ((Inv.start (moves := moves) (wait := wait) tokens).reach h).reach r1
  obtain ⟨d, hd⟩ := I.noted c l1 (by rw [p1]; exact hh)
  have soon := I.soon _ d hd
  obtain ⟨o, hout⟩ : ∃ o, (u.slots (u.proven c).closed.length).outcome (u.time + wait) = some o := by
    cases e : (u.slots (u.proven c).closed.length).ran with
    | some v => exact ⟨some v, outcome_ran.mpr e⟩
    | none => exact ⟨none, outcome_skipped.mpr ⟨e, .inr ⟨d, hd, soon⟩⟩⟩
  -- Then it gives up what is newer, the deadline passes, and it applies the outcome.
  let v : World V := { u with posted := put u.posted c [], time := u.time + wait }
  let next : State V := { u.proven c with
    closed := (u.proven c).closed ++ [o]
    held := none
    free := (u.proven c).free + gain moves c (u.proven c).held o }
  have top : v.top c = u.proven c := by simp [v, World.top, put]
  have s1 : Step {} moves cert wait u (.revert c) { u with posted := put u.posted c [] } :=
    .revert c (u.posted c) [] (by simp)
  have s2 : Step {} moves cert wait { u with posted := put u.posted c [] } .block v :=
    .block (u.time + wait) (by simp only; omega)
  have s3 : Step {} moves cert wait v (.batch c)
      { v with posted := put v.posted c (next :: v.posted c) } :=
    .batch c next l1 (by rw [top]; exact .apply o .done)
  have s4 := Step.prove (rules := {}) (moves := moves) (cert := cert) (wait := wait)
    (w := { v with posted := put v.posted c (next :: v.posted c) }) c [] (v.posted c) next l1
    (by simp [put]) (fun _ k x e => by
      simp only [next] at e
      rcases Nat.lt_trichotomy k (u.proven c).closed.length with lt | rfl | gt
      · rw [List.getElem?_append_left lt] at e
        exact keeps_later (Nat.le_add_right ..) k x (I.settled c k x e)
      · simp at e; exact e ▸ hout
      · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e)
  have join : ∀ {a b x : World V} {l l' : List Event}, Reach {} moves cert wait a l b →
      Reach {} moves cert wait b l' x → Reach {} moves cert wait a (l ++ l') x := by
    intro a b x l l' p q
    induction q with
    | refl => simpa using p
    | step _ s ih => rw [← List.append_assoc]; exact .step ih s
  refine ⟨_, _, join r1 (.step (.step (.step (.step .refl s1) s2) s3) s4), ?_, by simp [v, t1], ?_,
    o, ?_⟩
  · intro e he
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at he
    rcases he with he | ((rfl | rfl) | rfl) | rfl
    · exact e1 e he
    all_goals simp
  · simp [next, put]
  · simp [next, put, p1]

/-! ## Fast confirmations

The committees confirm a merge long before the L1 runs it. -/

/-- What the contract did needed a certificate. -/
theorem certified (h : Reach {} moves cert wait (.start tokens) es w) (k : Nat) :
    (∀ v, (w.slots k).ran = some v → cert k (some v)) ∧ ((w.slots k).skipped = true → cert k none) := by
  induction h with
  | refl => simp [World.start]
  | step _ s ih =>
    cases s with
    | prove c newer older r _ _ _ =>
      refine ⟨fun v e => ih.1 v (by rwa [← note_ran]), fun e => ih.2 ?_⟩
      simp only [note] at e
      split at e <;> exact e
    | run i d v hc _ _ _ _ _ _ =>
      by_cases h : k = i
      · subst h; simp only [ite_true]; exact ⟨fun x e => by cases e; exact hc rfl, ih.2⟩
      · simpa [h] using ih
    | skip i hc _ =>
      by_cases h : k = i
      · subst h; simp only [ite_true]; exact ⟨ih.1, fun _ => hc⟩
      · simpa [h] using ih
    | _ => exact ih

/-- **A confirmed merge runs, or its deadline passes first.** Suppose that the committees never certify two
outcomes of the same merge. Once they certified that it runs, nothing else can become of it before the
deadline. So users can rely on it, as long as somebody brings it to the L1 in time. -/
theorem confirmed_run (one : ∀ k o o', cert k o → cert k o' → o = o')
    (h : Reach {} moves cert wait (.start tokens) es w) {k : Nat} {v : V} (hc : cert k (some v))
    {o : Option V} (ho : (w.slots k).outcome w.time = some o) :
    o = some v ∨ ∃ d, (w.slots k).deadline = some d ∧ d ≤ w.time := by
  obtain ⟨a, b⟩ := certified h k
  cases o with
  | some x => exact .inl (one k _ _ (a x (outcome_ran.mp ho)) hc)
  | none =>
    rcases (outcome_skipped.mp ho).2 with e | e
    · cases one k _ _ (b e) hc
    · exact .inr e

/-- **A confirmed skip is certain**, whether or not anybody tells the L1. -/
theorem confirmed_skip (one : ∀ k o o', cert k o → cert k o' → o = o')
    (h : Reach {} moves cert wait (.start tokens) es w) {k : Nat} (hc : cert k none) {o : Option V}
    (ho : (w.slots k).outcome w.time = some o) : o = none := by
  cases o with
  | none => rfl
  | some x => exact one k _ _ ((certified h k).1 x (outcome_ran.mp ho)) hc

/-- **What was built on confirmations can be proven.** Take any batch that only applied confirmed merges. The contract
accepts it as soon as it has decided these merges, unless one that should run missed its deadline. -/
theorem fast_batches_hold (one : ∀ k o o', cert k o → cert k o' → o = o')
    (h : Reach {} moves cert wait (.start tokens) es w) {r : State V}
    (confirmed : ∀ k o, r.closed[k]? = some o → cert k o)
    (decided : ∀ k, k < r.closed.length → ∃ o, (w.slots k).outcome w.time = some o)
    (in_time : ∀ k v d, r.closed[k]? = some (some v) → (w.slots k).deadline = some d →
      d ≤ w.time → (w.slots k).ran = some v) : Settled w.slots w.time r := by
  intro k o hk
  obtain ⟨x, hx⟩ := decided k (List.getElem?_eq_some_iff.mp hk).1
  cases o with
  | none => rw [hx, confirmed_skip one h (confirmed k _ hk) hx]
  | some v =>
    rcases confirmed_run one h (confirmed k _ hk) hx with rfl | ⟨d, hd, hl⟩
    · exact hx
    · exact outcome_ran.mpr (in_time k v d hk hd hl)

/-- **Nobody can stop a confirmed merge.** If both joins are proven before the deadline, whoever has the
certificate can run it at once. -/
theorem can_run (one : ∀ k o o', cert k o → cert k o' → o = o')
    (h : Reach {} moves cert wait (.start tokens) es w) {k : Nat} {v : V}
    (hc : cert k (some v))
    (hj : ∀ c, w.left c = false ∧ (w.proven c).closed.length = k ∧
      (w.proven c).held = some (moves.old v c))
    (fair : moves.new v .A + moves.new v .B = moves.old v .A + moves.old v .B)
    (soon : ∀ d, (w.slots k).deadline = some d → w.time < d) :
    (w.slots k).ran = some v ∨ ∃ w', Step {} moves cert wait w .run w' ∧ (w'.slots k).ran = some v := by
  obtain ⟨a, b⟩ := certified h k
  cases hr : (w.slots k).ran with
  | some x => cases one k _ _ (a x hr) hc; exact .inl rfl
  | none =>
    have hs : (w.slots k).skipped = false := by
      cases e : (w.slots k).skipped with
      | false => rfl
      | true => cases one k _ _ (b e) hc
    obtain ⟨l, e, hh⟩ := hj .A
    obtain ⟨d, hd⟩ := ((Inv.start (moves := moves) (wait := wait) tokens).reach h).noted .A l
      (by simp [hh])
    rw [e] at hd
    exact .inr ⟨_, .run k d v (fun _ => hc) hr hs hd (fun _ => soon d hd) (fun c => (hj c).2) fair, by simp⟩

/-- **Heterogeneous Paxos gives such certificates.** The sequencers of both rollups vote on merge `k` with the rules of
`HPaxos`. A certificate is a decision for either rollup that any node reached. `payload` finds an outcome by its
digest. -/
theorem committees_agree {G : HPaxos.Graph} (hG : G.Valid) {F : HPaxos.Validators}
    (hf : ∀ c, G.common (G.mem c) F ≤ G.faults c) (hfs : G.common G.shared F ≤ G.crossFaults)
    {N : Type} {payload : Nat → Option V} {messages : N → Nat → List HPaxos.Msg}
    (hids : ∀ i j k, HPaxos.CollisionFree (messages i k) (messages j k))
    (hF : ∀ i j k, HPaxos.Honest F (HPaxos.run G G.maxDepth (messages i k)).dag
      (HPaxos.run G G.maxDepth (messages j k)).dag) :
    let cert := fun k o => ∃ i c b,
      (HPaxos.run G G.maxDepth (messages i k)).decided.get c = some b ∧ payload b.value = o
    ∀ k o o', cert k o → cert k o' → o = o' := by
  rintro cert k _ _ ⟨i, c, b, h, rfl⟩ ⟨j, c', b', h', rfl⟩
  congr 1
  cases c <;> cases c'
  · exact HPaxos.self_agreement hG (hids i j k) (hF i j k) (hf _) h h'
  · exact HPaxos.cross_agreement hG (hids i j k) (hF i j k) (hf .A) (hf .B) hfs h h'
  · exact (HPaxos.cross_agreement hG (hids j i k) (hF j i k) (hf .A) (hf .B) hfs h' h).symm
  · exact HPaxos.self_agreement hG (hids i j k) (hF i j k) (hf _) h h'

/-! ## Accounts -/

/-- The merged blocks of `Merge` that a rollup has applied. -/
def blocks {n : Nat} (r : State (Merge.Merged n)) : List (Merge.Merged n) :=
  r.closed.map fun o => o.getD .skip

/-- **Merges stay atomic.** If merges are the blocks of `Merge`, this is `Merge.merge_is_atomic`, for what both
rollups have proven. Nobody has to assume that they agree. -/
theorem merge_is_atomic {n : Nat} {moves : Moves (Merge.Merged n)}
    {cert : Nat → Option (Merge.Merged n) → Prop} {w : World (Merge.Merged n)}
    (h : Reach {} moves cert wait (.start tokens) es w)
    {balance : Chain → Fin n → Nat} {bid fee key : Chain → Nat} {k : Nat} {a b : Merge.Join n}
    {before after : Chain → Merge.State n}
    (hk : Merge.Settles (blocks (w.proven .A)) k (.execute a b))
    (ha : ∀ c, Merge.Applies c (balance c) (bid c) (fee c) (key c) (blocks (w.proven c)) k
      (before c) (after c)) :
    let real : Merge.View n := fun c i =>
      if (before c).locks c i then some ((before c).balance i) else none
    ∀ c, (before c).openJoin = (Merge.Merged.execute a b).claim c ∧ (after c).openJoin = none ∧
      (∀ i, (after c).balance i =
        (Merge.runAll (Merge.shared a b) real c i).getD ((before c).balance i)) ∧
      ∀ q ∈ Merge.shared a b, q.id ∈ (after c).spent := by
  refine Merge.merge_is_atomic (lane := fun c => blocks (w.proven c)) (fun i x y hx hy => ?_) hk ha
  simp only [blocks, List.getElem?_map, Option.map_eq_some_iff] at hx hy
  obtain ⟨o, ho, rfl⟩ := hx
  obtain ⟨o', ho', rfl⟩ := hy
  rw [rollups_agree h .refl i ho ho']

end Main
end Rollup
