import Merge.Model

/-! # Sums, programs and histories -/

namespace Merge
open HPaxos (Chain)
variable {n : Nat}

theorem sum_exchange (l : List (Fin n)) (f g f' g' : Fin n → Nat)
    (h : ∀ i, f i + g' i = g i + f' i) :
    (l.map f).sum + (l.map g').sum = (l.map g).sum + (l.map f').sum := by
  induction l with
  | nil => rfl
  | cons a l ih => have := h a; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_update {l : List (Fin n)} (hl : l.Nodup) (f : Fin n → Nat) {a : Fin n} (x : Nat)
    (ha : a ∈ l) : (l.map (update f a x)).sum + f a = (l.map f).sum + x := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hb : a = b
    · subst hb
      have : l.map (update f a x) = l.map f := List.map_congr_left fun i hi => by
        have : i ≠ a := fun e => hl.1 (e ▸ hi)
        simp [update, this]
      rw [this]; simp only [update, ite_true]; omega
    · have := ih hl.2 (by simpa [hb] using ha)
      have hb' : b ≠ a := Ne.symm hb
      simp only [update, ite_eq_right hb'] at this ⊢; omega

theorem total_update (f : Fin n → Nat) (a : Fin n) (x : Nat) :
    total (update f a x) + f a = total f + x :=
  sum_update (List.nodup_finRange n) f x (List.mem_finRange a)

theorem mem_footprint {ops : List (Op n)} {c : Chain} {a : Fin n} :
    a ∈ footprint ops c ↔ touches ops c a = true := by
  simp [footprint]

/-! ## Programs move balances but never create them -/

def amounts (v : View n) (c : Chain) : Fin n → Nat := fun a => (v c a).getD 0

theorem set_amounts (v : View n) (c c' : Chain) (a : Fin n) (x : Nat) :
    amounts (v.set c a x) c' = if c' = c then update (amounts v c') a x else amounts v c' := by
  funext i
  by_cases hc : c' = c <;> by_cases hi : i = a <;> simp [amounts, View.set, update, hc, hi]

theorem set_isSome {v : View n} {c c' : Chain} {a a' : Fin n} {x : Nat} (h : (v c a).isSome) :
    ((v.set c a x) c' a').isSome = (v c' a').isSome := by
  unfold View.set; split
  · rename_i e; rw [e.1, e.2, h]; rfl
  · rfl

theorem Op.run_spec {op : Op n} {v w : View n} (h : op.run v = some w) (c : Chain) :
    total (amounts w c) = total (amounts v c) ∧ ∀ a, (w c a).isSome = (v c a).isSome := by
  cases op with
  | require x a k =>
    simp only [Op.run] at h
    split at h
    · simp at h
    · split at h <;> simp at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | move x s d m =>
    simp only [Op.run] at h
    split at h
    · simp at h
    rename_i p hp
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i q hq
    split at h <;> simp at h
    subst h
    constructor
    · by_cases hc : c = x
      · subst hc
        have h1 := total_update (amounts v c) s (p - m)
        have h2 := total_update (update (amounts v c) s (p - m)) d (q + m)
        have ep : amounts v c s = p := by simp [amounts, hp]
        have eq : update (amounts v c) s (p - m) d = q := by
          have := congrFun (set_amounts v c c s (p - m)) d
          simp only [ite_true] at this; rw [← this]; simp [amounts, hq]
        rw [set_amounts, ite_eq_left rfl, set_amounts, ite_eq_left rfl]
        rw [ep] at h1; rw [eq] at h2; omega
      · rw [set_amounts, ite_eq_right hc, set_amounts, ite_eq_right hc]
    · intro a
      rw [set_isSome (by rw [hq]; rfl), set_isSome (by rw [hp]; rfl)]

theorem execute_spec {ops : List (Op n)} {v w : View n} (h : execute ops v = some w) (c : Chain) :
    total (amounts w c) = total (amounts v c) ∧ ∀ a, (w c a).isSome = (v c a).isSome := by
  induction ops generalizing v with
  | nil => simp [execute] at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | cons op ops ih =>
    simp only [execute] at h
    split at h
    · simp at h
    rename_i u hu
    have h1 := Op.run_spec hu c
    have h2 := ih h
    exact ⟨h2.1.trans h1.1, fun a => (h2.2 a).trans (h1.2 a)⟩

/-! ## Histories -/

/-- What holds of every history built from a lane. -/
structure Wf (h : History n) : Prop where
  settled : h.settled = h.resolutions.map fun p => (p.2.request, p.1)
  below : ∀ p ∈ h.resolutions, p.1 ≤ h.height
  unique : ∀ p ∈ h.resolutions, ∀ q ∈ h.resolutions, p.2.request = q.2.request → p = q

theorem Wf.isSettled {h : History n} (w : Wf h) {id : Id n} {k : Nat} :
    h.isSettled id k = true ↔ ∃ p ∈ h.resolutions, p.2.request = id ∧ p.1 ≤ k := by
  simp [History.isSettled, w.settled]

theorem Wf.decided {h : History n} (w : Wf h) (m : Merged n) : Wf (h.decided m) := by
  unfold History.decided
  simp only
  split
  · exact ⟨w.settled, fun p hp => Nat.le_succ_of_le (w.below p hp), w.unique⟩
  · rename_i hn
    have hn : ∀ p ∈ h.resolutions, p.2.request ≠ (resolve m).request := by
      intro p hp e
      apply hn
      rw [w.settled]
      simp only [List.any_map, List.any_eq_true]
      exact ⟨p, hp, by simp [e]⟩
    refine ⟨by simp [w.settled], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact Nat.le_succ_of_le (w.below p hp)
      · exact Nat.le_refl _
    · intro p hp q hq e
      simp only [List.mem_append, List.mem_singleton] at hp hq
      rcases hp with hp | rfl <;> rcases hq with hq | rfl
      · exact w.unique p hp q hq e
      · exact absurd e (hn p hp)
      · exact absurd e.symm (hn q hq)
      · rfl

theorem Wf.foldl {h : History n} (w : Wf h) (lane : List (Merged n)) :
    Wf (lane.foldl History.decided h) := by
  induction lane generalizing h with
  | nil => exact w
  | cons m lane ih => exact ih (w.decided m)

theorem ofLane_wf (lane : List (Merged n)) : Wf (ofLane lane) :=
  Wf.foldl ⟨rfl, by simp [History.empty], by simp [History.empty]⟩ lane

/-- Later merged blocks only add resolutions at later heights. -/
theorem foldl_extends (h : History n) (lane : List (Merged n)) :
    (lane.foldl History.decided h).height = h.height + lane.length ∧
    ∃ more, (lane.foldl History.decided h).resolutions = h.resolutions ++ more ∧
      ∀ p ∈ more, h.height < p.1 := by
  induction lane generalizing h with
  | nil => exact ⟨rfl, [], by simp, by simp⟩
  | cons m lane ih =>
    obtain ⟨e, more, hm, hp⟩ := ih (h.decided m)
    have eh : (h.decided m).height = h.height + 1 := by
      unfold History.decided; simp only; split <;> rfl
    refine ⟨by simp only [List.foldl_cons, List.length_cons, e, eh]; omega, ?_⟩
    simp only [List.foldl_cons, hm]
    by_cases hs : h.settled.any (·.1 == (resolve m).request)
    · exact ⟨more, by simp [History.decided, hs], fun p h' => by have := hp p h'; omega⟩
    · refine ⟨(h.height + 1, resolve m) :: more, by simp [History.decided, hs], ?_⟩
      intro p h'
      simp only [List.mem_cons] at h'
      rcases h' with rfl | h'
      · exact Nat.lt_succ_self _
      · have := hp p h'; omega

theorem ofLane_height (lane : List (Merged n)) : (ofLane lane).height = lane.length := by
  have := (foldl_extends .empty lane).1
  simpa [ofLane, History.empty] using this

theorem ofLane_append (l m : List (Merged n)) :
    ∃ more, (ofLane (l ++ m)).resolutions = (ofLane l).resolutions ++ more ∧
      ∀ p ∈ more, l.length < p.1 := by
  have h := (foldl_extends (ofLane l) m).2
  rw [ofLane_height] at h
  simpa [ofLane, List.foldl_append] using h

/-- Every resolution comes from the merged block at its height. -/
theorem ofLane_source (lane : List (Merged n)) :
    ∀ p ∈ (ofLane lane).resolutions, ∃ m, lane[p.1 - 1]? = some m ∧ p.2 = resolve m ∧ 0 < p.1 := by
  suffices ∀ (h : History n) (pre : List (Merged n)), h.height = pre.length →
      (∀ p ∈ h.resolutions, ∃ m, pre[p.1 - 1]? = some m ∧ p.2 = resolve m ∧ 0 < p.1) →
      ∀ p ∈ (lane.foldl History.decided h).resolutions,
        ∃ m, (pre ++ lane)[p.1 - 1]? = some m ∧ p.2 = resolve m ∧ 0 < p.1 by
    simpa [ofLane] using this .empty [] rfl (by simp [History.empty])
  induction lane with
  | nil => intro h pre _ hp; simpa using hp
  | cons m lane ih =>
    intro h pre hh hp
    have := ih (h.decided m) (pre ++ [m])
      (by unfold History.decided; simp only; split <;> simp [hh]) (by
        have old : ∀ p ∈ h.resolutions,
            ∃ x, (pre ++ [m])[p.1 - 1]? = some x ∧ p.2 = resolve x ∧ 0 < p.1 := by
          intro p h'
          obtain ⟨x, hx, r⟩ := hp p h'
          have hlt := (List.getElem?_eq_some_iff.mp hx).1
          exact ⟨x, by rw [List.getElem?_append_left hlt]; exact hx, r⟩
        intro p h'
        unfold History.decided at h'
        simp only at h'
        split at h'
        · exact old p h'
        · simp only [List.mem_append, List.mem_singleton] at h'
          rcases h' with h' | rfl
          · exact old p h'
          · exact ⟨m, by simp [hh], rfl, Nat.succ_pos _⟩)
    simpa using this

end Merge
