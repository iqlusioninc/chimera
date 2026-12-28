import Merge.Lemmas

/-!
# What holds of a chain's accounts after every valid block

`Inv` says that a chain has at most one open join, and that the balances it recorded are still the
real ones.
-/

namespace Merge
open HPaxos (Chain)
variable {n : Nat}

/-- Units of the chain's asset that users have or paid as fees. -/
def State.supply (s : State n) : Nat := total s.balance + s.fees

structure Held (c : Chain) (s : State n) (j : Join n) : Prop where
  joined : s.joined = s.closed c + 1
  verified : verifyJoin c j = true
  seq : j.seq = s.closed c + 1
  real : ∀ p ∈ j.locked, s.balance p.1 = p.2

structure Inv (c : Chain) (s : State n) : Prop where
  idle : s.openJoin = none → s.joined = s.closed c
  held : ∀ j, s.openJoin = some j → Held c s j

theorem Inv.joined_le {c : Chain} {s : State n} (h : Inv c s) : s.joined ≤ s.closed c + 1 := by
  cases e : s.openJoin with
  | none => have := h.idle e; omega
  | some j => have := (h.held j e).joined; omega

theorem locked_eq {c : Chain} {j : Join n} (h : verifyJoin c j = true) :
    j.locked.map (·.1) = (List.finRange n).filter (used j.programs c) := by
  simp only [verifyJoin, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem mem_locked {c : Chain} {j : Join n} (h : verifyJoin c j = true) {a : Fin n} :
    a ∈ j.locked.map (·.1) ↔ used j.programs c a = true := by simp [locked_eq h]

/-- While a join is open, the balances it recorded are the real ones. -/
theorem Held.lookup {c : Chain} {s : State n} {j : Join n} (h : Held c s j) (a : Fin n) :
    j.lookup a = if used j.programs c a then some (s.balance a) else none := by
  split
  · rename_i hu
    have hm := (mem_locked h.verified).mpr hu
    unfold Join.lookup
    cases hf : j.locked.find? (·.1 == a) with
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact absurd (by simpa using e) (hf p hp)
    | some p =>
      have e : p.1 = a := by simpa using List.find?_some hf
      have := h.real p (List.mem_of_find?_eq_some hf)
      rw [e] at this; simp [this]
  · rename_i hu
    simp only [Join.lookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
    intro p hp e
    exact hu ((mem_locked h.verified).mp (e ▸ List.mem_map_of_mem hp))

/-! ## Payments and fees -/

/-- How many users' keys a chain keeps. -/
def State.keys (s : State n) : Nat := (List.finRange n).countP s.known

theorem countP_learn {α : Type} (known who : α → Bool) (l : List α) :
    l.countP (fun a => known a || who a) =
      l.countP known + l.countP (fun a => who a && !known a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    cases known a <;> cases who a <;> simp <;> omega

/-- New keys cost what the chain charges for them. -/
theorem keyFees_eq (s : State n) (who : Fin n → Bool) :
    s.keyFee * (s.learn who).keys = s.keyFee * s.keys + s.keyFees who := by
  simp only [State.keys, State.learn, State.keyFees, countP_learn, Nat.mul_add]

theorem transfer_spec {c : Chain} {s s' : State n} {t : Transfer n}
    (ht : s.transfer c t = some s') :
    s'.openJoin = s.openJoin ∧ s'.laneHeight = s.laneHeight ∧ s'.joined = s.joined ∧
      s'.closed = s.closed ∧ s'.spent = s.spent ∧ s'.supply = s.supply ∧
      (∀ a, s.locks c a = true → s'.balance a = s.balance a) ∧
      s'.minFee = s.minFee ∧ s'.keyFee = s.keyFee ∧
      s'.fees + s.keyFee * s.keys = s.fees + t.fee + s.keyFee * s'.keys ∧ s.minFee ≤ t.fee := by
  simp only [State.transfer] at ht
  split at ht
  · simp at ht
  rename_i hc
  simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Nat.not_lt, Bool.not_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, hs⟩, hd⟩, hf⟩, hb⟩, _⟩ := hc
  split at ht
  · simp at ht
  simp only [Option.some.injEq] at ht; subst ht
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, hf⟩
  · have h1 := total_update s.balance t.src
      (s.balance t.src - (t.amount + (t.fee + s.keyFees (· == t.src))))
    have h2 := total_update (update s.balance t.src
      (s.balance t.src - (t.amount + (t.fee + s.keyFees (· == t.src))))) t.dst
      (update s.balance t.src
        (s.balance t.src - (t.amount + (t.fee + s.keyFees (· == t.src)))) t.dst + t.amount)
    simp only [State.supply]; omega
  · intro a ha
    have e1 : a ≠ t.src := fun e => by rw [e, hs] at ha; cases ha
    have e2 : a ≠ t.dst := fun e => by rw [e, hd] at ha; cases ha
    simp [update, e1, e2]
  · have := keyFees_eq s (· == t.src)
    simp only [State.keys, State.learn] at this ⊢; omega

theorem Inv.keep {c : Chain} {s s' : State n} (h : Inv c s) (ho : s'.openJoin = s.openJoin)
    (hj : s'.joined = s.joined) (hc : s'.closed = s.closed)
    (hb : ∀ a, s.locks c a = true → s'.balance a = s.balance a) : Inv c s' where
  idle e := by rw [hj, hc]; exact h.idle (ho ▸ e)
  held j e := by
    have e := ho ▸ e
    have g := h.held j e
    refine ⟨by rw [hj, hc]; exact g.joined, g.verified, by rw [hc]; exact g.seq, fun p hp => ?_⟩
    rw [hb p.1 (by
      simp only [State.locks, e]; exact (mem_locked g.verified).mp (List.mem_map_of_mem hp))]
    exact g.real p hp

theorem transfers_spec {c : Chain} (l : List (Transfer n)) {s s' : State n}
    (h : l.foldlM (State.transfer c) s = some s') :
    s'.laneHeight = s.laneHeight ∧ s'.joined = s.joined ∧ s'.closed = s.closed ∧
      s'.openJoin = s.openJoin ∧ s'.spent = s.spent ∧ s'.supply = s.supply ∧
      (Inv c s → Inv c s') ∧ s'.keyFee = s.keyFee ∧
      s'.fees + s.keyFee * s.keys = s.fees + (l.map (·.fee)).sum + s.keyFee * s'.keys ∧
      ∀ t ∈ l, s.minFee ≤ t.fee := by
  induction l generalizing s with
  | nil => simp at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, by simp, by simp⟩
  | cons t l ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, k, a8, a9⟩ := ih h
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, k', b9, b10⟩ := transfer_spec hu
    refine ⟨a1.trans b2, a2.trans b3, a3.trans b4, a4.trans b1, a5.trans b5, a6.trans b6,
      fun i => a7 (i.keep b1 b3 b4 b7), k.trans k',
      by rw [k'] at a8; simp only [List.map_cons, List.sum_cons]; omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact b10
    · exact b8 ▸ a9 x hx

/-- What paying for a program changes. -/
theorem pay_spec {c : Chain} {s s' : State n} {r : Request n} (h : s.pay c r = some s') :
    s'.openJoin = s.openJoin ∧ s'.laneHeight = s.laneHeight ∧ s'.joined = s.joined ∧
      s'.closed = s.closed ∧ s'.spent = s.spent ∧ s'.supply = s.supply ∧ s'.tries = s.tries ∧
      s'.acceptedBid = s.acceptedBid ∧ s'.keyFee = s.keyFee ∧
      s'.fees + s.keyFee * s.keys = s.fees + r.cost c + s.keyFee * s'.keys ∧
      s.acceptedBid ≤ r.bid c := by
  have keys := keyFees_eq s r.owns
  simp only [State.pay] at h
  split at h
  · simp at h
  rename_i hm
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hm
  split at h
  · rename_i h0
    simp only [Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hm.1⟩
    simp only [State.price] at h0
    have : (s.learn r.owns).fees = s.fees := rfl
    omega
  split at h
  · simp at h
  rename_i p hp
  split at h
  · simp at h
  rename_i hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hb
  simp only [Option.some.injEq] at h; subst h
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, hm.1⟩
  · have := total_update s.balance p (s.balance p - s.price c r)
    simp only [State.supply]; omega
  · simp only [State.keys, State.learn, State.price] at keys ⊢; omega

/-- What the programs pay that a chain has not joined before. -/
def newCost (c : Chain) (tries : List (Id n)) (rs : List (Request n)) : Nat :=
  (rs.map fun r => if tries.contains r.id then 0 else r.cost c).sum

theorem admitAll_spec {c : Chain} (rs : List (Request n)) {s s' : State n} {ps : List (Program n)}
    (h : s.admitAll c rs = some (s', ps)) :
    s'.openJoin = s.openJoin ∧ s'.laneHeight = s.laneHeight ∧ s'.joined = s.joined ∧
      s'.closed = s.closed ∧ s'.spent = s.spent ∧ s'.supply = s.supply ∧
      s'.keyFee = s.keyFee ∧ ps.map (·.request) = rs ∧ (∀ r ∈ rs, r.verify = true ∧ r.id ∉ s.spent) ∧
      ((rs.map (·.id)).Nodup → 
        s'.fees + s.keyFee * s.keys = s.fees + newCost c s.tries rs + s.keyFee * s'.keys ∧
        ∀ r ∈ rs, r.id ∈ s.tries ∨ s.acceptedBid ≤ r.bid c) := by
  induction rs generalizing s ps with
  | nil =>
    simp only [State.admitAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [newCost]⟩
  | cons r rs ih =>
    simp only [State.admitAll] at h
    split at h
    · simp at h
    rename_i u p hu
    split at h
    · simp at h
    rename_i v qs hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [State.admit] at hu
    split at hu
    · simp at hu
    rename_i hc
    simp only [Bool.or_eq_true, not_or, List.contains_iff_mem, Bool.not_eq_true,
      Bool.not_eq_false'] at hc
    split at hu
    · simp at hu
    rename_i w hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨a1, a2, a3, a4, a5, a6, k, a7, a8, a9⟩ := ih hv
    have hpay : w.openJoin = s.openJoin ∧ w.laneHeight = s.laneHeight ∧ w.joined = s.joined ∧
        w.closed = s.closed ∧ w.spent = s.spent ∧ w.supply = s.supply ∧ w.tries = s.tries ∧
        w.acceptedBid = s.acceptedBid ∧ w.keyFee = s.keyFee ∧
        w.fees + s.keyFee * s.keys =
          s.fees + (if s.tries.contains r.id then 0 else r.cost c) + s.keyFee * w.keys ∧
        (r.id ∈ s.tries ∨ s.acceptedBid ≤ r.bid c) := by
      split at hw
      · rename_i h0
        have h0 := List.count_eq_zero.mp h0
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, k', b9, b10⟩ := pay_spec hw
        exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, k', by simpa [h0] using b9, .inr b10⟩
      · rename_i h0
        have h0 : r.id ∈ s.tries := List.count_pos_iff.mp (by omega)
        simp at hw; subst hw
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [h0], .inl h0⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, k', b9, b10⟩ := hpay
    refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
      k.trans k', by simp [a7], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hc.1.1.2, hc.1.1.1⟩
      · have := a8 x hx; simp only at this; rw [b5] at this; exact this
    · intro hn
      simp only [List.map_cons, List.nodup_cons] at hn
      obtain ⟨f, g⟩ := a9 hn.2
      have ne : ∀ x ∈ rs, x.id ≠ r.id := fun x hx e => hn.1 (e ▸ List.mem_map_of_mem hx)
      have same : newCost c (r.id :: w.tries) rs = newCost c s.tries rs := by
        simp only [newCost]; congr 1
        apply List.map_congr_left
        intro x hx
        simp [ne x hx, b7]
      constructor
      · simp only at f
        rw [same, k'] at f
        have e : newCost c s.tries (r :: rs) =
            (if s.tries.contains r.id then 0 else r.cost c) + newCost c s.tries rs := by
          simp [newCost]
        rw [e]; simp only [State.keys] at f b9 ⊢; omega
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact b10
        · have := g x hx
          simp only [List.mem_cons, ne x hx, false_or] at this
          rcases this with t | t
          · exact .inl (b7 ▸ t)
          · exact .inr (b8 ▸ (show w.acceptedBid ≤ _ from t))

theorem pay_time {c : Chain} {s s' : State n} {r : Request n} (h : s.pay c r = some s') :
    s'.time = s.time := by
  simp only [State.pay] at h
  split at h
  · simp at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [Option.some.injEq] at h; subst h; rfl

/-- A chain only joins programs in time. -/
theorem admitAll_time {c : Chain} (rs : List (Request n)) {s s' : State n} {ps : List (Program n)}
    (h : s.admitAll c rs = some (s', ps)) :
    s'.time = s.time ∧ ∀ r ∈ rs, r.id.expired s.time = false ∧ r.id.early s.time = false := by
  induction rs generalizing s ps with
  | nil =>
    simp only [State.admitAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp⟩
  | cons r rs ih =>
    simp only [State.admitAll] at h
    split at h
    · simp at h
    rename_i u p hu
    split at h
    · simp at h
    rename_i v qs hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [State.admit] at hu
    split at hu
    · simp at hu
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    split at hu
    · simp at hu
    rename_i w hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have e : w.time = s.time := by
      split at hw
      · exact pay_time hw
      · simp only [Option.some.injEq] at hw; rw [hw]
    obtain ⟨a, b⟩ := ih hv
    refine ⟨a.trans e, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hc.1.2, hc.2⟩
    · have := b x hx; simp only [e] at this; exact this

theorem transfers_time {c : Chain} (l : List (Transfer n)) {s s' : State n}
    (h : l.foldlM (State.transfer c) s = some s') : s'.time = s.time := by
  induction l generalizing s with
  | nil => simp at h; rw [h]
  | cons t l ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    refine (ih h).trans ?_
    simp only [State.transfer] at hu
    split at hu
    · simp at hu
    split at hu
    · simp at hu
    simp only [Option.some.injEq] at hu; subst hu; rfl

/-! ## Joining -/

theorem joinStep_time {c : Chain} {s s' : State n} {o : Option (Join n)}
    (h : joinStep c s o = some s') :
    s'.time = s.time ∧ ∀ j, o = some j → ∀ id ∈ ids j.programs,
      id.expired s.time = false ∧ id.early s.time = false := by
  cases o with
  | none => simp only [joinStep, Option.some.injEq] at h; subst h; exact ⟨rfl, by simp⟩
  | some j =>
    simp only [joinStep] at h
    split at h
    · simp at h
    rename_i u j' hu
    split at h <;> simp at h
    subst h
    simp only [State.join] at hu
    split at hu
    · simp at hu
    split at hu
    · simp at hu
    rename_i v ps hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, -⟩ := hu
    obtain ⟨a, b⟩ := admitAll_time _ hv
    refine ⟨a, fun x hx id hid => ?_⟩
    cases hx
    simp only [ids, List.mem_map] at hid
    obtain ⟨p, hp, rfl⟩ := hid
    exact b p.request (List.mem_map_of_mem hp)

theorem join_spec {c : Chain} {s s' : State n} {rs : List (Request n)} {j : Join n}
    (h : s.join c rs = some (s', j)) :
    s.joined = s.closed c ∧ j.seq = s.joined + 1 ∧ s'.openJoin = some j ∧
      s'.joined = s.joined + 1 ∧ s'.closed = s.closed ∧ s'.laneHeight = s.laneHeight ∧
      s'.spent = s.spent ∧ s'.supply = s.supply ∧ verifyJoin c j = true ∧
      (∀ p ∈ j.locked, s'.balance p.1 = p.2) ∧ (∀ id ∈ ids j.programs, id ∉ s.spent) ∧
      s'.keyFee = s.keyFee ∧
      s'.fees + s.keyFee * s.keys = s.fees + newCost c s.tries rs + s.keyFee * s'.keys ∧
      ∀ r ∈ rs, r.id ∈ s.tries ∨ s.acceptedBid ≤ r.bid c := by
  simp only [State.join] at h
  split at h
  · simp at h
  rename_i hc
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true,
    Bool.not_eq_false', decide_eq_true_eq, List.isEmpty_eq_false_iff] at hc
  obtain ⟨⟨hj, he⟩, hn⟩ := hc
  split at h
  · simp at h
  rename_i u ps hu
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨_, a2, a3, a4, a5, a6, k, a7, a8, a9⟩ := admitAll_spec rs hu
  have hids : ids ps = rs.map (·.id) := by rw [← a7]; simp [ids]
  refine ⟨hj, by simp [a3], rfl, by simp [a3], a4, a2, a5, a6, ?_, ?_, ?_, k, (a9 hn).1, (a9 hn).2⟩
  · have ne : ps ≠ [] := fun e => he (by rw [← a7, e]; rfl)
    have hv : ∀ p ∈ ps, p.request.verify = true := fun p hp =>
      (a8 p.request (by rw [← a7]; exact List.mem_map_of_mem hp)).1
    simp only [verifyJoin, hids, hn, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨by simpa using ne, by simp⟩, hv⟩, by simp [Function.comp_def]⟩
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp; rfl
  · intro id hid
    simp only [hids, List.mem_map] at hid
    obtain ⟨r, hr, rfl⟩ := hid
    exact (a8 r hr).2

theorem joinStep_spec {c : Chain} {s s' : State n} {o : Option (Join n)}
    (h : joinStep c s o = some s') :
    s'.laneHeight = s.laneHeight ∧ s'.closed = s.closed ∧ s'.spent = s.spent ∧
      s'.supply = s.supply ∧ s.joined ≤ s'.joined ∧ (Inv c s → Inv c s') ∧
      (o = none → s'.openJoin = s.openJoin) ∧
      ∀ j, o = some j → j.seq = s.closed c + 1 ∧ j.seq = s'.joined ∧ s'.openJoin = some j ∧
        ∀ id ∈ ids j.programs, id ∉ s.spent := by
  cases o with
  | none =>
    simp only [joinStep, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => rfl, by simp⟩
  | some j =>
    simp only [joinStep] at h
    split at h
    · simp at h
    rename_i u j' hu
    split at h <;> simp at h
    subst h
    rename_i e
    subst e
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ := join_spec hu
    refine ⟨a6, a5, a7, a8, by omega, fun _ => ⟨by simp [a3], ?_⟩, by simp, ?_⟩
    · intro x hx
      rw [a3] at hx; cases hx
      exact ⟨by rw [a4, a5, a1], a9, by rw [a2, a5, a1], a10⟩
    · intro x hx; cases hx
      exact ⟨by omega, by omega, a3, a11⟩

/-! ## Settling -/

theorem joinedView_own {a b : Join n} {c : Chain} {j : Join n}
    (h : (Merged.execute a b).claim c = some j) : joinedView a b c = j.lookup := by
  cases c <;> simp [Merged.claim] at h <;> subst h <;> rfl

theorem claim_verified {m : Merged n} (h : m.verify = true) {c : Chain} {j : Join n}
    (hc : m.claim c = some j) : verifyJoin c j = true := by
  cases m with
  | execute a b =>
    simp only [Merged.verify, Bool.and_eq_true] at h
    cases c <;> simp [Merged.claim] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | abort c' x =>
    simp only [Merged.claim] at hc
    split at hc <;> simp at hc
    subst hc; rename_i e; exact e ▸ h
  | skip => simp [Merged.claim] at hc

/-- Closing a join neither creates nor destroys units of the chain's asset. -/
theorem Inv.apply_supply {c : Chain} {s : State n} (h : Inv c s) {m : Merged n}
    (own : ∀ j, m.claim c = some j → s.openJoin = some j) :
    (s.apply c (resolve m)).supply = s.supply := by
  simp only [State.supply]
  suffices total (s.apply c (resolve m)).balance = total s.balance by rw [this]; rfl
  cases m with
  | abort c' x => congr 1; funext i; simp [State.apply, resolve]
  | skip => congr 1; funext i; simp [State.apply, resolve]
  | execute a b =>
    obtain ⟨j, hc⟩ : ∃ j, (Merged.execute a b).claim c = some j := ⟨_, rfl⟩
    have ho := own j hc
    have hl := (h.held j ho).lookup
    have hs := runAll_spec (shared a b) (joinedView a b) c
    have hv := joinedView_own hc
    have key := sum_exchange (List.finRange n) (s.apply c (resolve (.execute a b))).balance
      s.balance (amounts (runAll (shared a b) (joinedView a b)) c) (amounts (joinedView a b) c) (by
        intro i
        have hsome := hs.2 i
        rw [hv, hl] at hsome
        simp only [State.apply, resolve, State.locks, ho, amounts, hv, hl, Bool.true_and]
        by_cases hu : used j.programs c i = true
        · simp only [hu, ite_true, Option.isSome_some, Option.isSome_iff_exists] at hsome ⊢
          obtain ⟨x, hx⟩ := hsome
          simp [hx]; omega
        · simp only [hu, Bool.false_eq_true, ite_false, Option.isSome_none,
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hsome ⊢
          simp [hsome])
    have := hs.1
    simp only [total] at this ⊢
    omega

theorem advance_closed {c c' : Chain} {h : History n} {s : State n} {k : Nat}
    (hs : s.closed c' = closedBy c' (h.effects.take k)) (d : Nat) :
    (s.advance c h k d).closed c' = closedBy c' (h.effects.take (k + d)) := by
  induction d with
  | zero => exact hs
  | succ d ih =>
    rw [← Nat.add_assoc, closedBy_take_succ]
    simp only [State.advance]
    split
    · rename_i r e; simp [State.apply, ih, e]
    · rename_i ne
      rw [ih]
      cases e : h.effects[k + d]? with
      | none => rfl
      | some o => cases o with
        | none => rfl
        | some r => exact absurd e (ne r)

theorem advance_keeps (c : Chain) (h : History n) (s : State n) (k d : Nat) :
    s.joined ≤ (s.advance c h k d).joined ∧ (s.advance c h k d).fees = s.fees ∧
      (s.advance c h k d).laneHeight = s.laneHeight ∧
      ∀ id ∈ s.spent, id ∈ (s.advance c h k d).spent := by
  induction d with
  | zero => exact ⟨Nat.le_refl _, rfl, rfl, fun _ h => h⟩
  | succ d ih =>
    simp only [State.advance]
    split
    · exact ⟨by have := ih.1; simp only [State.apply]; split <;> omega, ih.2.1, ih.2.2.1, fun id hi => by
        simp only [State.apply, List.mem_append]; exact .inr (ih.2.2.2 id hi)⟩
    · exact ih

/-- Merged blocks change neither fees nor keys. -/
theorem advance_fees (c : Chain) (h : History n) (s : State n) (k d : Nat) :
    (s.advance c h k d).keyFee = s.keyFee ∧ (s.advance c h k d).known = s.known ∧
      (s.advance c h k d).fees = s.fees := by
  induction d with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ d ih =>
    simp only [State.advance]
    split
    · exact ih
    · exact ih

/-- Requests that a merged block settles are spent once a chain applied it. -/
theorem advance_spends (c : Chain) (h : History n) (s : State n) (k d : Nat) {e : Nat}
    {r : Resolution n} (h1 : k ≤ e) (h2 : e < k + d) (he : h.effects[e]? = some (some r)) :
    ∀ p ∈ r.outcomes, p.1 ∈ (s.advance c h k d).spent := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro p hp
    simp only [State.advance]
    by_cases hd : e = k + d
    · subst hd; rw [he]
      simp only [State.apply, List.mem_append]; exact .inl (.inl (List.mem_map_of_mem hp))
    · have := ih (by omega) p hp
      split
      · simp only [State.apply, List.mem_append]; exact .inr this
      · exact this

/-- What the chain knows of the merged block at index `e`: it is valid, it closes the next join, and
that join is one of those the chain made by now. -/
structure Backed (c : Chain) (h : History n) (s : State n) (e : Nat) (r : Resolution n)
    (m : Merged n) : Prop where
  same : r = resolve m
  verified : m.verify = true
  seq : ∀ j, m.claim c = some j → j.seq = closedBy c (h.effects.take e) + 1
  made : ∀ j, m.claim c = some j → j.seq ≤ s.joined ∧ (s.closed c < j.seq → s.openJoin = some j)

theorem closes_claim {m : Merged n} {c : Chain} (h : (resolve m).closes c = true)
    (hs : (resolve m).skips = false) : ∃ j, m.claim c = some j := by
  rw [resolve_closes, hs, Bool.or_false] at h; exact Option.isSome_iff_exists.mp h

/-- The first of the merged blocks that a chain applies at once and that closes its next join, if any,
closes its open one. The later ones are skipped merges, for which it had nothing locked. -/
theorem Inv.advance {c : Chain} {h : History n} {s : State n} (hi : Inv c s) {k : Nat}
    (hs : s.closed c = closedBy c (h.effects.take k)) (d : Nat)
    (hb : ∀ e, k ≤ e → e < k + d → ∀ r, h.effects[e]? = some (some r) →
      ∃ m, Backed c h s e r m) :
    let t := s.advance c h k d
    (t.openJoin = s.openJoin ∧ t.balance = s.balance ∧ t.closed c = s.closed c ∧
      t.joined = s.joined ∧
      ∀ e r, k ≤ e → e < k + d → h.effects[e]? = some (some r) → r.closes c = false) ∨
    (∃ e m, k ≤ e ∧ e < k + d ∧ h.effects[e]? = some (some (resolve m)) ∧
      (∀ j, m.claim c = some j → s.openJoin = some j) ∧ t.openJoin = none ∧
      t.joined = t.closed c ∧ s.closed c < t.closed c ∧
      t.balance = (s.apply c (resolve m)).balance ∧
      ∀ e' r, k ≤ e' → e' < k + d → h.effects[e']? = some (some r) → r.closes c = true →
        r.skips = false → e' = e) := by
  induction d with
  | zero => exact .inl ⟨rfl, rfl, rfl, rfl, fun e r h1 h2 => by omega⟩
  | succ d ih =>
    have ih := ih fun e h1 h2 => hb e h1 (by omega)
    have hcl := advance_closed (c := c) (c' := c) hs d
    have hle := (advance_keeps c h s k d).1
    -- Nothing closes at this step.
    have quiet : ∀ (u : State n), u.openJoin = (s.advance c h k d).openJoin →
        u.balance = (s.advance c h k d).balance → u.closed c = (s.advance c h k d).closed c →
        u.joined = (s.advance c h k d).joined →
        (∀ r, h.effects[k + d]? = some (some r) → r.closes c = false) →
        ((u.openJoin = s.openJoin ∧ u.balance = s.balance ∧ u.closed c = s.closed c ∧
          u.joined = s.joined ∧
          ∀ e r, k ≤ e → e < k + (d + 1) → h.effects[e]? = some (some r) → r.closes c = false) ∨
        (∃ e m, k ≤ e ∧ e < k + (d + 1) ∧ h.effects[e]? = some (some (resolve m)) ∧
          (∀ j, m.claim c = some j → s.openJoin = some j) ∧ u.openJoin = none ∧
          u.joined = u.closed c ∧ s.closed c < u.closed c ∧
          u.balance = (s.apply c (resolve m)).balance ∧
          ∀ e' r, k ≤ e' → e' < k + (d + 1) → h.effects[e']? = some (some r) →
            r.closes c = true → r.skips = false → e' = e)) := by
      intro u h1 h2 h3 h4 hq
      rcases ih with ⟨a, b, f, f', g⟩ | ⟨e, m, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      · refine .inl ⟨h1.trans a, h2.trans b, h3.trans f, h4.trans f', fun e r e1 e2 he => ?_⟩
        by_cases hd : e = k + d
        · exact hq r (hd ▸ he)
        · exact g e r e1 (by omega) he
      · refine .inr ⟨e, m, a1, by omega, a3, a4, h1.trans a5, by rw [h4, h3]; exact a6,
          by rw [h3]; exact a7, h2.trans a8, ?_⟩
        intro e' r e1 e2 he hcr hsk
        by_cases hd : e' = k + d
        · rw [hq r (hd ▸ he)] at hcr; cases hcr
        · exact a9 e' r e1 (by omega) he hcr hsk
    simp only [State.advance]
    split
    · rename_i r he
      obtain ⟨m, hm⟩ := hb (k + d) (by omega) (by omega) r he
      have hsm := hm.same; subst hsm
      by_cases hr : (resolve m).closes c = true
      · have h3 := hi.joined_le
        rcases ih with ⟨a, b, f, f', g⟩ | ⟨e, x, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
        · have own : ∀ j, m.claim c = some j → s.openJoin = some j := fun j hj => by
            have h1 := hm.seq j hj
            exact (hm.made j hj).2 (by omega)
          refine .inr ⟨k + d, m, by omega, by omega, he, own, by simp [State.apply, hr], ?_, ?_, ?_,
            ?_⟩
          · simp only [State.apply, hr, ite_true, f, f']
            cases ho : s.openJoin with
            | none =>
              have hk : (resolve m).skips = true := by
                cases hk : (resolve m).skips with
                | true => rfl
                | false =>
                  obtain ⟨j, hj⟩ := closes_claim hr hk
                  rw [own j hj] at ho; cases ho
              simp [hk, hi.idle ho]
            | some j => simp [(hi.held j ho).joined]
          · simp [State.apply, hr, f]
          · funext i; simp [State.apply, State.locks, a, b]
          · intro e' r e1 e2 he' hcr _
            by_cases hd : e' = k + d
            · exact hd
            · rw [g e' r e1 (by omega) he'] at hcr; cases hcr
        · -- Only a skipped merge can come after that.
          have hk : (resolve m).skips = true := by
            cases hk : (resolve m).skips with
            | true => rfl
            | false =>
              obtain ⟨j, hj⟩ := closes_claim hr hk
              have h1 := hm.seq j hj
              have h2 := (hm.made j hj).1
              omega
          refine .inr ⟨e, x, a1, by omega, a3, a4, by simp [State.apply, hr], ?_, ?_, ?_, ?_⟩
          · simp [State.apply, hr, hk, a6]
          · simp only [State.apply, hr, ite_true]; omega
          · rw [← a8]; funext i; simp [State.apply, State.locks, a5]
          · intro e' r e1 e2 he' hcr hsk
            by_cases hd : e' = k + d
            · subst hd; rw [he] at he'; cases he'; rw [hk] at hsk; cases hsk
            · exact a9 e' r e1 (by omega) he' hcr hsk
      · have hr : (resolve m).closes c = false := by simpa using hr
        have hk : (resolve m).skips = false := by
          rw [resolve_closes, Bool.or_eq_false_iff] at hr; exact hr.2
        exact quiet _ (by simp [State.apply, hr]) (by funext i; simp [State.apply, hr])
          (by simp [State.apply, hr]) (by simp [State.apply, hk])
          (fun r' e' => by rw [he] at e'; cases e'; exact hr)
    · rename_i ne
      exact quiet _ rfl rfl rfl rfl (fun r e' => absurd e' (ne r))

theorem Inv.advance_inv {c : Chain} {h : History n} {s : State n} (hi : Inv c s) {k : Nat}
    (hs : s.closed c = closedBy c (h.effects.take k)) (d : Nat)
    (hb : ∀ e, k ≤ e → e < k + d → ∀ r, h.effects[e]? = some (some r) →
      ∃ m, Backed c h s e r m) :
    Inv c (s.advance c h k d) ∧ (s.advance c h k d).supply = s.supply := by
  obtain ⟨_, kf, _, _⟩ := advance_keeps c h s k d
  rcases hi.advance hs d hb with ⟨a, b, f, f', _⟩ | ⟨e, m, _, _, _, a4, a5, a6, _, a8, _⟩
  · refine ⟨⟨fun ho => ?_, fun j ho => ?_⟩, by simp only [State.supply, b, kf]⟩
    · rw [f', f]; exact hi.idle (a ▸ ho)
    · have g := hi.held j (a ▸ ho)
      exact ⟨by rw [f', f]; exact g.joined, g.verified, by rw [f]; exact g.seq,
        fun p hp => by rw [b]; exact g.real p hp⟩
  · refine ⟨⟨fun _ => a6, fun j ho => by rw [a5] at ho; cases ho⟩, ?_⟩
    have := hi.apply_supply a4
    simp only [State.supply] at this ⊢
    rw [a8, kf]; exact this

end Merge
