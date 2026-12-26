import Progress.Model

/-! # Honest validators end up in the same round for as long as necessary -/

namespace Progress
open HPaxos Restart
variable {G : Graph} {X : Chain} {H : Validators} {T : Timing} {R : Run} {start : Nat}

theorem Stable.mono (S : Stable G X H T R start) {i : Nat} (hi : H i = true) {t t' : Nat}
    (h : t ≤ t') : R.round i t ≤ R.round i t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (S.forward i _ hi)

theorem bounded (N : Nat) (f : Nat → Nat) : ∃ B, ∀ i, i < N → f i ≤ B := by
  induction N with
  | zero => exact ⟨0, by omega⟩
  | succ N ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨max B (f N), fun i hi => ?_⟩
    by_cases e : i = N
    · subst e; omega
    · have := h i (by omega); omega

/-- Nobody reaches round `r + 1` before round `r` has lasted its length. -/
theorem Stable.lower (S : Stable G X H T R start) {r lo : Nat}
    (h0 : ∀ i, H i = true → R.round i start < r)
    (h : ∀ i t, H i = true → start ≤ t → r ≤ R.round i t → lo ≤ t) :
    ∀ i t, H i = true → start ≤ t → r + 1 ≤ R.round i t → lo + T.length r ≤ t := by
  suffices ∀ t i, H i = true → start ≤ t → r + 1 ≤ R.round i t → lo + T.length r ≤ t from
    fun i t => this t i
  intro t
  induction t with
  | zero =>
    intro i hi hs hr
    have : start = 0 := by omega
    subst this
    have := h0 i hi; omega
  | succ t ih =>
    intro i hi hs hr
    by_cases e : start = t + 1
    · subst e; have := h0 i hi; omega
    have hs' : start ≤ t := by omega
    by_cases hb : r + 1 ≤ R.round i t
    · have := ih i hi hs' hb; omega
    · rcases S.enters i hi t hs' (by omega) with ⟨j, hj, hle⟩ | ⟨h1, s, h2, h3, h4⟩
      · have := ih j hj hs' (by omega); omega
      · have hrt : R.round i t = r := by omega
        rw [hrt] at h3 h4
        have hss : start ≤ s := by
          refine Nat.le_of_not_lt fun hlt => ?_
          have := S.mono hi (Nat.le_of_lt hlt)
          have := h0 i hi; omega
        have := h i s hi hss (by omega)
        omega

/-- While nobody decides, there are arbitrarily late rounds with an honest leader in which everyone
is together for as long as asked. -/
theorem Stable.good_round (S : Stable G X H T R start) (hopen : ∀ t, start ≤ t → R.Open H X t) (n : Nat) :
    ∃ r lo hi, H (T.leader r) = true ∧ T.serves r ∧ start < lo ∧ lo ≤ hi ∧
      (∀ i, H i = true → R.round i start < r) ∧
      (∀ i t, H i = true → start ≤ t → r ≤ R.round i t → lo ≤ t) ∧
      (∀ i, H i = true → r ≤ R.round i hi) ∧
      (∀ i t, H i = true → start ≤ t → r + 1 ≤ R.round i t → lo + T.length r ≤ t) ∧
      4 * (hi - lo + n) ≤ T.length r := by
  obtain ⟨B, hB⟩ := bounded G.N fun i => R.round i start
  have hB : ∀ i, H i = true → R.round i start ≤ B := fun i hi => hB i (S.members i hi).2
  obtain ⟨r0, hr0⟩ := S.grows (max T.delay 1)
  -- Everyone gets to every round.
  have reach : ∀ r, ∃ t, start ≤ t ∧ ∀ i, H i = true → r ≤ R.round i t := by
    intro r
    induction r with
    | zero => exact ⟨start, Nat.le_refl _, fun _ _ => Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨t, ht, h⟩ := ih
      exact ⟨t + max (T.length r) T.delay, by omega, fun i hi =>
        S.ends i hi t ht r h (hopen _ (by omega))⟩
  let r1 := max (B + 1) r0
  obtain ⟨t1, ht1, h1⟩ := reach r1
  -- From round `r1` on, everyone enters within the same time span.
  have span : ∀ k, ∃ lo, start ≤ lo ∧
      (∀ i t, H i = true → start ≤ t → r1 + k ≤ R.round i t → lo ≤ t) ∧
      (∀ i, H i = true → r1 + k ≤ R.round i (lo + (t1 - start))) ∧ (0 < k → start < lo) := by
    intro k
    induction k with
    | zero =>
      refine ⟨start, Nat.le_refl _, fun _ _ _ h _ => h, fun i hi => ?_, by omega⟩
      have : start + (t1 - start) = t1 := by omega
      rw [this]; exact h1 i hi
    | succ k ih =>
      obtain ⟨lo, hlo, h2, h3, _⟩ := ih
      have hlen := hr0 (r1 + k) (by omega)
      refine ⟨lo + T.length (r1 + k), by omega, ?_, ?_, by omega⟩
      · exact S.lower (r := r1 + k) (fun i hi => by have := hB i hi; omega) h2
      · intro i hi
        have := S.ends i hi _ (by omega) _ h3 (hopen _ (by omega))
        have e : lo + (t1 - start) + max (T.length (r1 + k)) T.delay
            = lo + T.length (r1 + k) + (t1 - start) := by omega
        rw [e] at this; exact this
  obtain ⟨r2, hr2⟩ := S.grows (4 * (t1 - start + n))
  obtain ⟨r, hr, hl, hs⟩ := S.rotates (max (r1 + 1) r2)
  obtain ⟨lo, hlo, h2, h3, h4⟩ := span (r - r1)
  have e : r1 + (r - r1) = r := by omega
  rw [e] at h2 h3
  have h0 : ∀ i, H i = true → R.round i start < r := fun i hi => by have := hB i hi; omega
  refine ⟨r, lo, lo + (t1 - start), hl, hs, h4 (by omega), by omega, h0, h2, h3, S.lower h0 h2, ?_⟩
  have := hr2 r (by omega)
  have e : lo + (t1 - start) - lo = t1 - start := by omega
  rw [e]; exact this

end Progress
