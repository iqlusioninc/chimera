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

theorem runAll_spec (rs : List (Request n)) (v : View n) (c : Chain) :
    total (amounts (runAll rs v) c) = total (amounts v c) ∧
      ∀ a, (runAll rs v c a).isSome = (v c a).isSome := by
  induction rs generalizing v with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons r rs ih =>
    simp only [runAll]
    have h := ih ((execute r.ops v).getD v)
    cases e : execute r.ops v with
    | none => simpa [e] using h
    | some w =>
      have g := execute_spec e c
      simp only [e, Option.getD_some] at h ⊢
      exact ⟨h.1.trans g.1, fun a => (h.2 a).trans (g.2 a)⟩

theorem results_ids (rs : List (Request n)) (v : View n) :
    (results rs v).map (·.1) = rs.map (·.id) := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => simp [results, ih]

/-! ## Histories -/

/-- How many joins of a chain these merged blocks closed. -/
def closedBy (c : Chain) (l : List (Option (Resolution n))) : Nat :=
  l.countP fun e => match e with | some r => r.closes c | none => false

theorem closedBy_take_le (c : Chain) (l : List (Option (Resolution n))) {i k : Nat} (h : i ≤ k) :
    closedBy c (l.take i) ≤ closedBy c (l.take k) :=
  ((List.take_prefix_take_left (l := l) h).sublist).countP_le

theorem closedBy_take_succ (c : Chain) (l : List (Option (Resolution n))) (i : Nat) :
    closedBy c (l.take (i + 1)) = closedBy c (l.take i) +
      (match l[i]? with | some (some r) => if r.closes c then 1 else 0 | _ => 0) := by
  rw [List.take_add_one]
  unfold closedBy
  rw [List.countP_append]
  cases l[i]? with
  | none => simp
  | some e => cases e <;> simp [List.countP_cons]

theorem ofLane_snoc (l : List (Merged n)) (m : Merged n) :
    ofLane (l ++ [m]) = (ofLane l).decided m := by simp [ofLane]

theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  suffices ∀ k (l : List α), l.length = k → P l from this _ l rfl
  intro k
  induction k with
  | zero => intro l h; rw [List.length_eq_zero_iff.mp h]; exact nil
  | succ k ih =>
    intro l h
    have ne : l ≠ [] := by intro e; simp [e] at h
    rw [← List.dropLast_concat_getLast ne]
    exact snoc _ _ (ih _ (by simp [h]))

theorem ofLane_length (l : List (Merged n)) : (ofLane l).effects.length = l.length := by
  induction l using snoc_induction with
  | nil => rfl
  | snoc l m ih => rw [ofLane_snoc]; unfold History.decided; split <;> simp [ih]

theorem ofLane_closed (l : List (Merged n)) (c : Chain) :
    (ofLane l).closed c = closedBy c (ofLane l).effects := by
  induction l using snoc_induction with
  | nil => rfl
  | snoc l m ih =>
    rw [ofLane_snoc]; unfold History.decided
    split
    · simp only [closedBy, List.countP_append] at ih ⊢
      rw [ih]; simp [List.countP_cons]
    · simp only [closedBy, List.countP_append] at ih ⊢
      rw [ih]; simp

/-- Later merged blocks do not change what earlier ones did. -/
theorem ofLane_append (l m : List (Merged n)) :
    ∃ more, (ofLane (l ++ m)).effects = (ofLane l).effects ++ more := by
  induction m using snoc_induction with
  | nil => exact ⟨[], by simp⟩
  | snoc m x ih =>
    obtain ⟨more, h⟩ := ih
    rw [← List.append_assoc, ofLane_snoc]; unfold History.decided
    split <;> simp only [h, List.append_assoc] <;> exact ⟨_, rfl⟩

theorem ofLane_take (l : List (Merged n)) (k : Nat) :
    (ofLane l).effects.take k = (ofLane (l.take k)).effects := by
  obtain ⟨more, h⟩ := ofLane_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at h
  by_cases hk : k ≤ l.length
  · have : (ofLane (l.take k)).effects.length = k := by rw [ofLane_length]; simp [hk]
    rw [h, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [List.take_of_length_le (by rw [ofLane_length]; omega),
      List.take_of_length_le (by omega : l.length ≤ k)]

theorem resolve_closes (m : Merged n) (c : Chain) :
    (resolve m).closes c = ((m.claim c).isSome || (resolve m).skips) := by
  cases m with
  | execute a b => rfl
  | abort c' j => cases c <;> cases c' <;> rfl
  | skip => rfl

/-- An effect comes from the merged block at its height, which closes the next join of each chain that
it closes one of. -/
theorem ofLane_source (l : List (Merged n)) {i : Nat} {r : Resolution n}
    (h : (ofLane l).effects[i]? = some (some r)) :
    ∃ m, l[i]? = some m ∧ r = resolve m ∧ ∀ c j, m.claim c = some j →
      j.seq = closedBy c ((ofLane l).effects.take i) + 1 := by
  induction l using snoc_induction with
  | nil => simp [ofLane, History.empty] at h
  | snoc l m ih =>
    have len := ofLane_length l
    by_cases hi : i < l.length
    · obtain ⟨more, e⟩ := ofLane_append l [m]
      rw [e, List.getElem?_append_left (by omega)] at h
      obtain ⟨x, hx, hr, hs⟩ := ih h
      refine ⟨x, by rw [List.getElem?_append_left hi]; exact hx, hr, ?_⟩
      rw [e, List.take_append_of_le_length (by omega)]; exact hs
    · have hlt := (List.getElem?_eq_some_iff.mp h).1
      rw [ofLane_length] at hlt
      have hi : i = l.length := by simp at hlt; omega
      subst hi
      refine ⟨m, by simp, ?_⟩
      rw [ofLane_snoc] at h ⊢
      unfold History.decided at h ⊢
      split at h
      · rename_i hf
        rw [ite_eq_left hf]
        rw [List.getElem?_append_right (by omega)] at h
        simp only [len, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
        refine ⟨h.symm, fun c j hj => ?_⟩
        simp only
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
          ← ofLane_closed]
        simp only [History.fits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
        cases c
        · have := hf.1; rw [hj] at this; simpa using this
        · have := hf.2; rw [hj] at this; simpa using this
      · rw [List.getElem?_append_right (by omega)] at h
        simp [len] at h

end Merge
