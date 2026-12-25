import Merge.Lemmas

/-!
# What holds of a chain's accounts after every valid block

`Inv` says that a lock belongs to exactly one unsettled join, and that the balances recorded by the
join are still the real ones.
-/

namespace Merge
open HPaxos (Chain)
variable {n : Nat}

/-- `done` tells which requests have been settled so far. -/
structure Inv (c : Chain) (done : Id n → Prop) (s : State n) : Prop where
  once : ∀ j ∈ s.joined, ∀ j' ∈ s.joined, j.id = j'.id → j = j'
  verified : ∀ j ∈ s.joined, verifyJoin c j = true
  held : ∀ j ∈ s.joined, ¬ done j.id → ∀ p ∈ j.locked, s.lock p.1 = some j.id ∧ s.balance p.1 = p.2
  locked : ∀ a id, s.lock a = some id →
    ¬ done id ∧ ∃ j ∈ s.joined, j.id = id ∧ a ∈ j.locked.map (·.1)

theorem Inv.congr {c : Chain} {d d' : Id n → Prop} {s : State n} (h : Inv c d s)
    (e : ∀ id, d id ↔ d' id) : Inv c d' s := by
  have : d = d' := funext fun id => propext (e id)
  exact this ▸ h

theorem locked_eq {c : Chain} {j : Join n} (h : verifyJoin c j = true) :
    j.locked.map (·.1) = footprint j.request.ops c := by
  simp only [verifyJoin, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem Inv.apply {c : Chain} {done : Id n → Prop} {s : State n} (h : Inv c done s)
    (r : Resolution n) : Inv c (fun id => done id ∨ id = r.request) (s.apply c r) where
  once := h.once
  verified := h.verified
  held j hj hd p hp := by
    simp only [not_or] at hd
    have := h.held j hj hd.1 p hp
    have ne : ¬ s.lock p.1 = some r.request := by rw [this.1]; simpa using hd.2
    simpa [State.apply, ne] using this
  locked a id hl := by
    simp only [State.apply] at hl
    split at hl
    · simp at hl
    · rename_i ne
      have := h.locked a id hl
      refine ⟨?_, this.2⟩
      rintro (hd | rfl)
      · exact this.1 hd
      · exact ne hl

theorem Inv.transfer {c : Chain} {done : Id n → Prop} {s s' : State n} (h : Inv c done s)
    {t : Transfer n} (ht : s.transfer c t = some s') :
    Inv c done s' ∧ total s'.balance = total s.balance ∧ s'.joined = s.joined
      ∧ s'.laneHeight = s.laneHeight := by
  simp only [State.transfer] at ht
  split at ht
  · simp at ht
  rename_i hc
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Nat.not_lt, Bool.not_eq_true] at hc
  obtain ⟨⟨⟨⟨_, hs⟩, hd⟩, hb⟩, _⟩ := hc
  split at ht
  · simp at ht
  split at ht
  · simp at ht; subst ht; exact ⟨⟨h.once, h.verified, h.held, h.locked⟩, rfl, rfl, rfl⟩
  rename_i ne
  simp at ht; subst ht
  refine ⟨⟨h.once, h.verified, ?_, h.locked⟩, ?_, rfl, rfl⟩
  · intro j hj hn p hp
    have := h.held j hj hn p hp
    have e1 : p.1 ≠ t.src := fun e => by rw [e] at this; simp [this.1] at hs
    have e2 : p.1 ≠ t.dst := fun e => by rw [e] at this; simp [this.1] at hd
    simpa [update, e1, e2] using this
  · have h1 := total_update s.balance t.src (s.balance t.src - t.amount)
    have h2 := total_update (update s.balance t.src (s.balance t.src - t.amount)) t.dst
      (s.balance t.dst + t.amount)
    have : update s.balance t.src (s.balance t.src - t.amount) t.dst = s.balance t.dst := by
      simp [update, Ne.symm ne]
    rw [this] at h2
    simp only; omega

theorem Inv.join {c : Chain} {done : Id n → Prop} {s s' : State n} (h : Inv c done s)
    {r : Request n} {j : Join n} (hn : ¬ done r.id) (hj : s.join c r = some (s', j)) :
    Inv c done s' ∧ s'.balance = s.balance ∧ s'.joined = j :: s.joined
      ∧ s'.laneHeight = s.laneHeight ∧ j.id = r.id := by
  simp only [State.join] at hj
  split at hj
  · simp at hj
  rename_i hc
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false, beq_iff_eq,
    Bool.not_eq_false'] at hc
  obtain ⟨⟨hid, hfree⟩, hv⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hj
  obtain ⟨rfl, rfl⟩ := hj
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro x hx y hy e
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd e.symm (hid y hy)
    · exact absurd e (hid x hx)
    · exact h.once x hx y hy e
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [verifyJoin, hv, Function.comp_def]
    · exact h.verified x hx
  · intro x hx hd p hp
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.mem_map] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      simp [ha, Join.id]
    · have := h.held x hx hd p hp
      have : p.1 ∉ footprint r.ops c := fun hm => by
        have := hfree _ hm; simp [(h.held x hx hd p hp).1] at this
      simpa [this] using h.held x hx hd p hp
  · intro a id hl
    simp only at hl
    split at hl
    · rename_i ha
      simp only [Option.some.injEq] at hl; subst hl
      exact ⟨hn, _, List.mem_cons_self, rfl, by simpa [Function.comp_def] using ha⟩
    · obtain ⟨hd, x, hx, e⟩ := h.locked a id hl
      exact ⟨hd, x, by simp [hx], e⟩

/-! ## Settling -/

/-- A resolution that writes comes from a merge of a join this chain made. -/
def Backed (c : Chain) (s : State n) (r : Resolution n) : Prop :=
  ∀ w, r.writes = some w → ∃ a b : Join n,
    r = resolve (.execute a b) ∧ (Merged.execute a b).verify = true ∧ own c a b ∈ s.joined

theorem own_verified {a b : Join n} (h : (Merged.execute a b).verify = true) (c : Chain) :
    (own c a b).id = a.id ∧ verifyJoin c (own c a b) = true
      ∧ (own c a b).request.ops = a.request.ops := by
  simp only [Merged.verify, Bool.and_eq_true, beq_iff_eq] at h
  cases c
  · exact ⟨rfl, h.1.2, rfl⟩
  · exact ⟨h.1.1.symm, h.2, congrArg Prod.fst h.1.1.symm⟩

theorem lookup_none {c : Chain} {j : Join n} (h : verifyJoin c j = true) {a : Fin n}
    (ha : touches j.request.ops c a = false) : j.lookup a = none := by
  simp only [Join.lookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro p hp e
  have : p.1 ∈ j.locked.map (·.1) := List.mem_map_of_mem hp
  rw [locked_eq h, mem_footprint, e, ha] at this
  cases this

/-- While a join is unsettled, the balances it recorded are the real ones. -/
theorem Inv.lookup {c : Chain} {done : Id n → Prop} {s : State n} (h : Inv c done s) {j : Join n}
    (hj : j ∈ s.joined) (hd : ¬ done j.id) (a : Fin n) :
    j.lookup a = if touches j.request.ops c a then some (s.balance a) else none := by
  have hv := h.verified j hj
  split
  · rename_i ht
    have hm : a ∈ j.locked.map (·.1) := by rw [locked_eq hv, mem_footprint]; exact ht
    unfold Join.lookup
    cases hf : j.locked.find? (·.1 == a) with
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact absurd (by simpa using e) (hf p hp)
    | some p =>
      have e : p.1 = a := by simpa using List.find?_some hf
      have := (h.held j hj hd p (List.mem_of_find?_eq_some hf)).2
      rw [e] at this; simp [this]
  · rename_i ht; exact lookup_none hv (by simpa using ht)

theorem Inv.lock_iff {c : Chain} {done : Id n → Prop} {s : State n} (h : Inv c done s) {j : Join n}
    (hj : j ∈ s.joined) (hd : ¬ done j.id) (a : Fin n) :
    s.lock a = some j.id ↔ touches j.request.ops c a = true := by
  rw [← mem_footprint, ← locked_eq (h.verified j hj)]
  constructor
  · intro hl
    obtain ⟨_, x, hx, e, hm⟩ := h.locked a _ hl
    exact h.once x hx j hj e ▸ hm
  · intro hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact (h.held j hj hd p hp).1

theorem joinedView_own (a b : Join n) (c : Chain) : joinedView a b c = (own c a b).lookup := by
  cases c <;> rfl

/-- Applying a resolution neither creates nor destroys units of the chain's asset. -/
theorem Inv.apply_total {c : Chain} {done : Id n → Prop} {s : State n} (h : Inv c done s)
    {r : Resolution n} (hb : Backed c s r) : total (s.apply c r).balance = total s.balance := by
  cases hw : r.writes with
  | none =>
    congr 1; funext a; simp only [State.apply, hw]; split <;> rfl
  | some w =>
    obtain ⟨a, b, rfl, hv, hj⟩ := hb w hw
    obtain ⟨eid, hvo, eops⟩ := own_verified hv c
    by_cases hd : done (own c a b).id
    · congr 1; funext i
      have : ¬ s.lock i = some a.id := fun hl => (h.locked i _ hl).1 (eid ▸ hd)
      simp [State.apply, resolve, this]
    · have hs := execute_spec (by simpa [resolve] using hw) c
      have key := sum_exchange (List.finRange n) (State.apply c s (resolve (.execute a b))).balance
        s.balance (amounts w c) (amounts (joinedView a b) c) (by
          intro i
          have hl := h.lookup hj hd i
          have hk := h.lock_iff hj hd i
          have hsome := hs.2 i
          rw [joinedView_own, hl] at hsome
          rw [eid] at hk
          have hw' : execute a.request.ops (joinedView a b) = some w := by simpa [resolve] using hw
          simp only [State.apply, resolve, hk, amounts, joinedView_own, hl, hw']
          by_cases ht : touches (own c a b).request.ops c i = true
          · simp only [ht, ite_true, Option.getD_some]; omega
          · simp only [ht, Bool.false_eq_true, ite_false, Option.isSome_none,
              Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hsome ⊢
            simp [hsome])
      have := hs.1
      simp only [total] at this ⊢
      omega

/-- What the loop in `settle` does. -/
theorem Inv.applyAll {c : Chain} {done : Id n → Prop} {s : State n} (h : Inv c done s)
    (l : List (Nat × Resolution n)) (hb : ∀ p ∈ l, Backed c s p.2) :
    let s' := l.foldl (fun s p => s.apply c p.2) s
    Inv c (fun id => done id ∨ ∃ p ∈ l, p.2.request = id) s' ∧ total s'.balance = total s.balance
      ∧ s'.joined = s.joined := by
  induction l generalizing done s with
  | nil => exact ⟨h.congr (by simp), rfl, rfl⟩
  | cons p l ih =>
    have := ih (h.apply p.2) (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    refine ⟨this.1.congr ?_, this.2.1.trans (h.apply_total (hb p (by simp))), this.2.2⟩
    intro id; simp only [List.mem_cons, exists_eq_or_imp, or_assoc, eq_comm (a := id)]

/-- The effect of the loop on one account that request `id` has locked. -/
theorem applyAll_locked {c : Chain} (l : List (Nat × Resolution n)) (s : State n) {i : Fin n}
    {r : Resolution n} (hl : s.lock i = some r.request) (hr : ∃ p ∈ l, p.2 = r)
    (hu : ∀ p ∈ l, p.2.request = r.request → p.2 = r) :
    let s' := l.foldl (fun s p => s.apply c p.2) s
    s'.lock i = none ∧ s'.balance i = (match r.writes with
      | some w => (w c i).getD 0
      | none => s.balance i) := by
  have free : ∀ (l : List (Nat × Resolution n)) (s : State n), s.lock i = none →
      (l.foldl (fun s p => s.apply c p.2) s).lock i = none ∧
      (l.foldl (fun s p => s.apply c p.2) s).balance i = s.balance i := by
    intro l
    induction l with
    | nil => intro s h; exact ⟨h, rfl⟩
    | cons p l ih =>
      intro s h
      have := ih (s.apply c p.2) (by simp [State.apply, h])
      refine ⟨this.1, this.2.trans (by simp [State.apply, h])⟩
  induction l generalizing s with
  | nil => simp at hr
  | cons p l ih =>
    by_cases he : p.2.request = r.request
    · have := hu p (by simp) he
      have f := free l (s.apply c p.2) (by simp [State.apply, hl, he])
      refine ⟨f.1, f.2.trans ?_⟩
      simp only [State.apply, this, hl, ite_true]
      cases r.writes <;> rfl
    · have ne : ¬ s.lock i = some p.2.request := by rw [hl]; simpa using Ne.symm he
      have := ih (s.apply c p.2) (by simp [State.apply, hl, Ne.symm he]) (by
        obtain ⟨q, hq, e⟩ := hr
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact absurd (by rw [e]) he
        · exact ⟨q, hq, e⟩) (fun q hq => hu q (List.mem_cons_of_mem _ hq))
      simpa [State.apply, ne] using this

end Merge
