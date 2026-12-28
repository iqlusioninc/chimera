/-!
# Trust assumptions of two chains

Models `crates/hpaxos/src/graph.rs`. A set of validators is a predicate `Nat → Bool`, like the
bitset `Bits`. Sizes are counted below a bound `N` that covers every validator.
-/

namespace HPaxos

/-- `Chain` in `graph.rs`. -/
inductive Chain where
  | A
  | B
deriving DecidableEq, Repr

/-- `Chain::other`. -/
def Chain.other : Chain → Chain
  | .A => .B
  | .B => .A

abbrev Validators := Nat → Bool

/-- Which validators belong to which chain, and what decides. `Graph.plain` is the rule in Rust. -/
structure Graph where
  N : Nat
  mem : Chain → Validators
  /-- A quorum for this value also needs so many shared validators. -/
  need : Nat → Nat
  /-- Faulty shared validators that may not separate the chains. -/
  crossFaults : Nat

namespace Graph
variable (G : Graph)

/-- Number of validators in a set. -/
def cnt (s : Validators) : Nat := (List.range G.N).countP s

/-- `Bits::common`. -/
def common (s t : Validators) : Nat := G.cnt fun i => s i && t i

def size (c : Chain) : Nat := G.cnt (G.mem c)
/-- `f = (n - 1) / 3`. -/
def faults (c : Chain) : Nat := (G.size c - 1) / 3
def quorum (c : Chain) : Nat := G.size c - G.faults c
def shared : Validators := fun i => G.mem .A i && G.mem .B i

/-- Shared validators that a quorum of `c` for this value can miss. -/
def missed (c : Chain) (value : Nat) : Nat := min (G.faults c) (G.cnt G.shared - G.need value)

/-- Quorums of the two chains **for different values** share more than `crossFaults` validators. -/
structure Valid : Prop where
  nonempty : ∀ c, 0 < G.size c
  overlap : ∀ v w, v ≠ w → G.missed .A v + G.missed .B w + G.crossFaults + 1 ≤ G.cnt G.shared

/-- `Graph::is_quorum`, for a value. -/
def isQuorum (c : Chain) (value : Nat) (signers : Validators) : Bool :=
  decide (G.quorum c ≤ G.common (G.mem c) signers)
    && decide (G.need value ≤ G.common G.shared signers)

def within (c : Chain) (caught : Validators) : Bool :=
  decide (G.common (G.mem c) caught ≤ G.faults c)

/-- `Graph::connected`. -/
def connected (x y : Chain) (caught : Validators) : Bool :=
  G.within x caught && G.within y caught
    && (decide (x = y) || decide (G.common G.shared caught ≤ G.crossFaults))

/-- `Graph::compute_max_depth`. -/
def maxDepth (c : Chain) : Nat :=
  let partnerOnly := G.size c.other - G.cnt G.shared
  let splits := (List.range (min (G.cnt G.shared) (G.faults c) + 1)).any fun s =>
    decide (s > G.crossFaults) || decide (s + partnerOnly > G.faults c.other)
  if splits then 2 else 1

/-! ## Counting -/

theorem countP_add_le (l : List Nat) (p q r t : Validators)
    (h : ∀ i, (p i).toNat + (q i).toNat ≤ (r i).toNat + (t i).toNat) :
    l.countP p + l.countP q ≤ l.countP r + l.countP t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> cases ht : t a <;>
      simp_all <;> omega

theorem cnt_le {p r : Validators} (h : ∀ i, p i = true → r i = true) : G.cnt p ≤ G.cnt r :=
  List.countP_mono_left fun i _ => h i

theorem exists_of_cnt_lt {p q : Validators} (h : G.cnt q < G.cnt p) :
    ∃ i, p i = true ∧ q i = false := by
  apply Classical.byContradiction
  intro hn
  have : G.cnt p ≤ G.cnt q := G.cnt_le fun i hp => by
    cases hq : q i
    · exact absurd ⟨i, hp, hq⟩ hn
    · rfl
  omega

theorem common_mono {s t u : Validators} (h : ∀ i, t i = true → u i = true) :
    G.common s t ≤ G.common s u :=
  G.cnt_le fun i hi => by simp only [Bool.and_eq_true] at hi ⊢; exact ⟨hi.1, h i hi.2⟩

theorem three_faults (h : G.Valid) (c : Chain) : 3 * G.faults c < G.size c := by
  have := h.nonempty c
  simp only [faults]; omega

/-- Two quorums of one chain share more validators than the chain tolerates as faulty. -/
theorem quorums_intersect (h : G.Valid) {c : Chain} {v w : Nat} {s t C : Validators}
    (hs : G.isQuorum c v s) (ht : G.isQuorum c w t) (hC : G.within c C) :
    ∃ i, s i = true ∧ t i = true ∧ C i = false := by
  simp only [isQuorum, within, Bool.and_eq_true, decide_eq_true_eq] at hs ht hC
  replace hs := hs.1
  replace ht := ht.1
  have h3 := G.three_faults h c
  have key := countP_add_le (List.range G.N) (fun i => G.mem c i && s i) (fun i => G.mem c i && t i)
    (fun i => G.mem c i && (s i && t i)) (G.mem c)
    (fun i => by cases G.mem c i <;> cases s i <;> cases t i <;> simp)
  have hlt : G.cnt (fun i => G.mem c i && C i) < G.cnt (fun i => G.mem c i && (s i && t i)) := by
    simp only [common, quorum, size, cnt] at *; omega
  obtain ⟨i, hp, hq⟩ := G.exists_of_cnt_lt hlt
  simp only [Bool.and_eq_true] at hp
  exact ⟨i, hp.2.1, hp.2.2, by simpa [hp.1] using hq⟩

/-- A quorum of each chain, for different values, share more shared validators than the cross fault
limit. -/
theorem cross_quorums_intersect (h : G.Valid) {v w : Nat} (hvw : v ≠ w) {s t C : Validators}
    (hs : G.isQuorum .A v s) (ht : G.isQuorum .B w t)
    (hC : G.common G.shared C ≤ G.crossFaults) :
    ∃ i, s i = true ∧ t i = true ∧ C i = false := by
  simp only [isQuorum, Bool.and_eq_true, decide_eq_true_eq] at hs ht
  obtain ⟨hs, hv⟩ := hs
  obtain ⟨ht, hw⟩ := ht
  have h3a := G.three_faults h .A
  have h3b := G.three_faults h .B
  have ho := h.overlap v w hvw
  -- Shared validators in `s`: at most `f_a` are missing, and at least `need v` are there.
  have ka := countP_add_le (List.range G.N) (fun i => G.mem .A i && s i) G.shared
    (fun i => G.shared i && s i) (G.mem .A)
    (fun i => by simp only [shared]; cases G.mem .A i <;> cases G.mem .B i <;> cases s i <;> simp)
  have kb := countP_add_le (List.range G.N) (fun i => G.mem .B i && t i) G.shared
    (fun i => G.shared i && t i) (G.mem .B)
    (fun i => by simp only [shared]; cases G.mem .A i <;> cases G.mem .B i <;> cases t i <;> simp)
  have kc := countP_add_le (List.range G.N) (fun i => G.shared i && s i) (fun i => G.shared i && t i)
    (fun i => G.shared i && (s i && t i)) G.shared
    (fun i => by cases G.shared i <;> cases s i <;> cases t i <;> simp)
  have hlt : G.cnt (fun i => G.shared i && C i) < G.cnt (fun i => G.shared i && (s i && t i)) := by
    simp only [common, quorum, size, cnt, missed] at *; omega
  obtain ⟨i, hp, hq⟩ := G.exists_of_cnt_lt hlt
  simp only [Bool.and_eq_true] at hp
  exact ⟨i, hp.2.1, hp.2.2, by simpa [hp.1] using hq⟩

theorem connected_intersect (h : G.Valid) {x y : Chain} {v w : Nat} (hvw : v ≠ w)
    {s t C : Validators} (hs : G.isQuorum x v s) (ht : G.isQuorum y w t) (hC : G.connected x y C) :
    ∃ i, s i = true ∧ t i = true ∧ C i = false := by
  simp only [connected, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hx, _⟩, hxy | hc⟩ := hC
  · subst hxy; exact G.quorums_intersect h hs ht hx
  · cases x <;> cases y
    · exact G.quorums_intersect h hs ht hx
    · exact G.cross_quorums_intersect h hvw hs ht hc
    · obtain ⟨i, a, b, c⟩ := G.cross_quorums_intersect h hvw.symm ht hs hc
      exact ⟨i, b, a, c⟩
    · exact G.quorums_intersect h hs ht hx

theorem quorum_nonempty (h : G.Valid) {c : Chain} {v : Nat} {s : Validators}
    (hs : G.isQuorum c v s) :
    ∃ i, s i = true := by
  have h3 := G.three_faults h c
  obtain ⟨i, hi, _⟩ := G.quorums_intersect h hs hs (C := fun _ => false)
    (by simp [within, common, cnt])
  exact ⟨i, hi⟩

/-! ## Connection -/

theorem within_anti {c : Chain} {C D : Validators} (h : ∀ i, C i = true → D i = true)
    (hD : G.within c D) : G.within c C := by
  simp only [within, decide_eq_true_eq] at *
  exact Nat.le_trans (G.common_mono h) hD

theorem connected_anti {x y : Chain} {C D : Validators} (h : ∀ i, C i = true → D i = true)
    (hD : G.connected x y D) : G.connected x y C := by
  simp only [connected, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨G.within_anti h hD.1.1, G.within_anti h hD.1.2⟩,
    hD.2.imp id fun hc => Nat.le_trans (G.common_mono h) hc⟩

theorem connected_symm {x y : Chain} {C : Validators} (h : G.connected x y C) :
    G.connected y x C := by
  simp only [connected, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨h.1.2, h.1.1⟩, h.2.imp Eq.symm id⟩

theorem connected_self {c : Chain} {C : Validators} (h : G.within c C) : G.connected c c C := by
  simp [connected, h]

theorem connected_within {x y : Chain} {C : Validators} (h : G.connected x y C) :
    G.within x C := by
  simp only [connected, Bool.and_eq_true] at h; exact h.1.1

theorem maxDepth_pos (c : Chain) : 1 ≤ G.maxDepth c := by
  simp only [maxDepth]; split <;> omega

theorem maxDepth_le (c : Chain) : G.maxDepth c ≤ 2 := by
  simp only [maxDepth]; split <;> omega

/-- When a chain decides at depth 1, no faults it tolerates can separate it from its partner. -/
theorem connected_of_maxDepth_one {c : Chain} (h1 : G.maxDepth c = 1) {C : Validators}
    (hC : G.within c C) : G.connected c c.other C := by
  have hw := hC
  simp only [within, decide_eq_true_eq] at hC
  have hsplit : ∀ s, s < min (G.cnt G.shared) (G.faults c) + 1 → s ≤ G.crossFaults ∧
      s + (G.size c.other - G.cnt G.shared) ≤ G.faults c.other := by
    simp only [maxDepth] at h1
    split at h1
    · omega
    · rename_i hn
      intro s hs
      simp only [Bool.not_eq_true, List.any_eq_false, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq] at hn
      have := hn s hs
      omega
  have hs1 : G.common G.shared C ≤ G.common (G.mem c) C := G.cnt_le fun i => by
    simp only [shared]; cases c <;> cases G.mem .A i <;> cases G.mem .B i <;> simp
  have hs2 : G.common G.shared C ≤ G.cnt G.shared := G.cnt_le fun i => by simp; exact fun a _ => a
  have hp := countP_add_le (List.range G.N) (fun i => G.mem c.other i && C i) G.shared
    (fun i => G.shared i && C i) (G.mem c.other)
    (fun i => by
      simp only [shared]
      cases c <;> simp only [Chain.other] <;>
        cases G.mem .A i <;> cases G.mem .B i <;> cases C i <;> simp)
  have := hsplit (G.common G.shared C) (by omega)
  simp only [connected, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hw, ?_⟩, .inr this.1⟩
  simp only [within, decide_eq_true_eq]
  simp only [common, size, cnt] at *; omega

theorem exists_subset (p : Validators) (N s : Nat) (h : s ≤ (List.range N).countP p) :
    ∃ q : Validators, (∀ i, q i = true → p i = true ∧ i < N) ∧ (List.range N).countP q = s := by
  induction N with
  | zero => exact ⟨fun _ => false, by simp, by simp at *; omega⟩
  | succ N ih =>
    simp only [List.range_succ, List.countP_append, List.countP_singleton] at h ⊢
    by_cases hs : s ≤ (List.range N).countP p
    · obtain ⟨q, hq, hc⟩ := ih hs
      refine ⟨q, fun i hi => ⟨(hq i hi).1, by have := (hq i hi).2; omega⟩, ?_⟩
      have : q N = false := by
        cases hN : q N
        · rfl
        · have := (hq N hN).2; omega
      simp [hc, this]
    · refine ⟨fun i => p i && decide (i < N + 1), fun i hi => by simpa using hi, ?_⟩
      have : (List.range N).countP (fun i => p i && decide (i < N + 1)) = (List.range N).countP p :=
        List.countP_congr fun i hi => by simp at hi ⊢; omega
      rw [this]
      cases hN : p N <;> simp [hN] at h ⊢ <;> omega

/-- When a chain needs depth 2, some faults it tolerates do separate it from its partner. With
`connected_of_maxDepth_one`, this shows that `max_depth` distinguishes the two cases exactly. -/
theorem separable_of_maxDepth_two {c : Chain} (h2 : G.maxDepth c = 2) :
    ∃ C, G.within c C = true ∧ G.connected c c.other C = false := by
  have hs : ∃ s, s < min (G.cnt G.shared) (G.faults c) + 1 ∧ (G.crossFaults < s ∨
      G.faults c.other < s + (G.size c.other - G.cnt G.shared)) := by
    simp only [maxDepth] at h2
    split at h2
    · rename_i h
      simpa only [List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] using h
    · omega
  obtain ⟨s, hs, hsplit⟩ := hs
  obtain ⟨q, hq, hqs⟩ := exists_subset G.shared G.N s (by simp only [cnt] at hs; omega)
  have hq' : ∀ i, q i = true → G.mem c i = true ∧ G.mem c.other i = true := fun i hi => by
    have := (hq i hi).1
    simp only [shared, Bool.and_eq_true] at this
    cases c
    · exact this
    · exact this.symm
  have hsh : ∀ i, G.shared i = (G.mem c i && G.mem c.other i) := fun i => by
    cases c <;> simp [shared, Chain.other, Bool.and_comm]
  -- Some shared validators, and everyone who is only on the partner chain.
  let C : Validators := fun i => q i || (G.mem c.other i && !G.mem c i)
  have own : G.common (G.mem c) C = s := by
    rw [← hqs]
    refine List.countP_congr fun i _ => ?_
    have := hq' i
    cases hi : q i <;> cases hc : G.mem c i <;> simp_all [C]
  have sh : G.common G.shared C = s := by
    rw [← hqs]
    refine List.countP_congr fun i _ => ?_
    have := hq' i
    cases hi : q i <;> cases hc : G.mem c i <;> cases ho : G.mem c.other i <;> simp_all [C]
  have partner := countP_add_le (List.range G.N) q (G.mem c.other)
    (fun i => G.mem c.other i && C i) G.shared (fun i => by
      have := hq' i
      cases hi : q i <;> cases hc : G.mem c i <;> cases ho : G.mem c.other i <;> simp_all [C])
  have hle : G.cnt G.shared ≤ G.size c.other := G.cnt_le fun i hi => by
    rw [hsh] at hi; simp only [Bool.and_eq_true] at hi; exact hi.2
  refine ⟨C, by simp only [within, own, decide_eq_true_eq]; omega, ?_⟩
  have hne : c ≠ c.other := by cases c <;> simp [Chain.other]
  cases hconn : G.connected c c.other C
  · rfl
  · simp only [connected, within, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, own, sh,
      hne, false_or] at hconn
    simp only [common, size, cnt] at *
    omega

/-! ## Rules -/

/-- `Graph::new`: any quorum decides any value. -/
def plain (N : Nat) (mem : Chain → Validators) : Graph :=
  let G : Graph := ⟨N, mem, fun _ => 0, 0⟩
  { G with crossFaults := G.cnt G.shared - (G.faults .A + G.faults .B + 1) }

/-- `Graph::new` succeeds under these conditions. -/
theorem plain_valid {N : Nat} {mem : Chain → Validators}
    (nonempty : ∀ c, 0 < (plain N mem).size c)
    (overlap : (plain N mem).faults .A + (plain N mem).faults .B + 1
      ≤ (plain N mem).cnt (plain N mem).shared) : (plain N mem).Valid := by
  refine ⟨nonempty, fun v w _ => ?_⟩
  have h : (plain N mem).crossFaults = (plain N mem).cnt (plain N mem).shared
    - ((plain N mem).faults .A + (plain N mem).faults .B + 1) := rfl
  simp only [missed]; omega

/-- `docs/low-overlap.md`: every value except `abort` also needs `r` shared validators. -/
def lowOverlap (N : Nat) (mem : Chain → Validators) (abort r : Nat) : Graph :=
  let G : Graph := ⟨N, mem, fun v => if v = abort then 0 else r, 0⟩
  { G with crossFaults := r - max (G.faults .A) (G.faults .B) - 1 }

/-- This is enough, however few validators the chains share. There is **one** value for aborts. -/
theorem lowOverlap_valid {N : Nat} {mem : Chain → Validators} {abort r : Nat}
    (nonempty : ∀ c, 0 < (lowOverlap N mem abort r).size c)
    (more : ∀ c, (lowOverlap N mem abort r).faults c < r)
    (enough : r ≤ (lowOverlap N mem abort r).cnt (lowOverlap N mem abort r).shared) :
    (lowOverlap N mem abort r).Valid := by
  refine ⟨nonempty, fun v w hvw => ?_⟩
  have h : (lowOverlap N mem abort r).crossFaults = r
    - max ((lowOverlap N mem abort r).faults .A) ((lowOverlap N mem abort r).faults .B) - 1 := rfl
  have hn : ∀ u, (lowOverlap N mem abort r).need u = if u = abort then 0 else r := fun _ => rfl
  have ha := more .A
  have hb := more .B
  simp only [missed, hn]
  split <;> split <;> omega

end Graph
end HPaxos
