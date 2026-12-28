import Merge.State
import HPaxos.Main

/-! # Merges are atomic, conserve both assets, release their locks, and charge for them -/

namespace Merge
open HPaxos (Chain)
variable {n : Nat}

theorem settle_spec {c : Chain} {h : History n} {s s' : State n} {k : Nat}
    (hs : s.settle c h k = some s') : s.laneHeight ≤ k ∧ k ≤ h.effects.length ∧
      s' = { s.advance c h s.laneHeight (k - s.laneHeight) with laneHeight := k } := by
  simp only [State.settle] at hs
  split at hs
  · simp at hs
  rename_i hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hc
  simp only [Option.some.injEq] at hs
  exact ⟨hc.1, hc.2, hs.symm⟩

theorem execute_inv {c : Chain} {h : History n} {s s' : State n} {b : Block n}
    (he : s.execute c h b = some s') : ∃ m t,
      s.settle c h b.laneHeight = some m ∧
      b.transfers.foldlM (State.transfer c) (m.begin c b.time) = some t ∧
      joinStep c t b.join = some s' ∧ m.time ≤ b.time := by
  simp only [State.execute] at he
  split at he
  · simp at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨m, hm, he⟩ := he
  split at he
  · simp at he
  rename_i hl
  simp only [Option.bind_eq_some_iff] at he
  obtain ⟨t, ht, hj⟩ := he
  exact ⟨m, t, hm, ht, hj, Nat.not_lt.mp hl⟩

theorem advance_time (c : Chain) (h : History n) (s : State n) (k d : Nat) :
    (s.advance c h k d).time = s.time := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [State.advance]
    split
    · exact ih
    · exact ih

theorem execute_time {c : Chain} {h : History n} {s s' : State n} {b : Block n}
    (he : s.execute c h b = some s') : s.time ≤ b.time ∧ s'.time = b.time ∧
      ∀ j, b.join = some j → ∀ id ∈ ids j.programs,
        id.expired b.time = false ∧ id.early b.time = false := by
  obtain ⟨m, t, hm, ht, hj, hl⟩ := execute_inv he
  obtain ⟨_, _, rfl⟩ := settle_spec hm
  have a : t.time = b.time := transfers_time _ ht
  obtain ⟨d, e⟩ := joinStep_time hj
  simp only [advance_time] at hl
  exact ⟨hl, d.trans a, a ▸ e⟩

theorem expired_later {id : Id n} {t t' : Nat} (h : id.expired t = true) (ht : t ≤ t') :
    id.expired t' = true := by
  simp only [Id.expired, decide_eq_true_eq] at h ⊢
  omega

theorem run_cons {c : Chain} {h : History n} {s s' : State n} {b : Block n} {l : List (Block n)} :
    run c h s (b :: l) = some s' ↔ ∃ u, s.execute c h b = some u ∧ run c h u l = some s' := by
  simp [run, Option.bind_eq_some_iff]

/-- A chain never joins a program that expired before its last block. -/
theorem expired_not_joined {c : Chain} {h : History n} {l : List (Block n)} {s s' : State n}
    (hr : run c h s l = some s') {id : Id n} (hi : id.expired s.time = true) :
    ∀ x ∈ l, ∀ j, x.join = some j → id ∉ ids j.programs := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    obtain ⟨u, hu, hr⟩ := run_cons.mp hr
    obtain ⟨a, e, f⟩ := execute_time hu
    have hb := expired_later hi a
    intro x hx j hj hm
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := (f j hj id hm).1
      rw [hb] at this; cases this
    · exact ih hr (e ▸ hb) x hx j hj hm

/-- **Expired programs do not run.** Once a block of a chain is later than a program allows, neither
that block nor a later one joins it. So a merged block only runs it if both chains joined it in
time. -/
theorem expired_never_joins {c : Chain} {h : History n} {s last : State n} {b : Block n}
    {rest : List (Block n)} (hr : run c h s (b :: rest) = some last) {id : Id n}
    (hi : id.expired b.time = true) :
    ∀ x ∈ b :: rest, ∀ j, x.join = some j → id ∉ ids j.programs := by
  obtain ⟨u, hu, hr⟩ := run_cons.mp hr
  obtain ⟨_, e, f⟩ := execute_time hu
  intro x hx j hj hm
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · have := (f j hj id hm).1
    rw [hi] at this; cases this
  · exact expired_not_joined hr (e ▸ hi) x hx j hj hm

/-- **No program lasts long.** Every program that a chain joins expires at most `maxExpiry` after the
block. So the chain has to remember it for a limited time only. -/
theorem joins_expire_soon {c : Chain} {h : History n} {s last : State n} {blocks : List (Block n)}
    (hr : run c h s blocks = some last) : ∀ x ∈ blocks, ∀ j, x.join = some j →
      ∀ p ∈ j.programs, x.time ≤ p.request.expires ∧ p.request.expires ≤ x.time + maxExpiry := by
  induction blocks generalizing s with
  | nil => simp
  | cons b l ih =>
    obtain ⟨u, hu, hr⟩ := run_cons.mp hr
    intro x hx j hj p hp
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := (execute_time hu).2.2 j hj p.request.id (List.mem_map_of_mem hp)
      exact ⟨Nat.not_lt.mp (of_decide_eq_false this.1), Nat.not_lt.mp (of_decide_eq_false this.2)⟩
    · exact ih hr x hx j hj p hp

/-- A chain counts the joins that the merged blocks it applied have closed. -/
def Counts (h : History n) (s : State n) : Prop :=
  ∀ c, s.closed c = closedBy c (h.effects.take s.laneHeight)

/-- What every valid block does, whether or not the chain is within its fault limit. -/
theorem execute_spec' {c : Chain} {h : History n} {s s' : State n} {b : Block n}
    (hc : Counts h s) (he : s.execute c h b = some s') :
    s.laneHeight ≤ b.laneHeight ∧ s'.laneHeight = b.laneHeight ∧ Counts h s' ∧
      (∀ id ∈ s.spent, id ∈ s'.spent ∨ id.expired s'.time = true) ∧
      ∀ j, b.join = some j → j.seq = closedBy c (h.effects.take b.laneHeight) + 1 ∧
        ∀ id ∈ ids j.programs, id ∉ s.spent := by
  obtain ⟨_, e2, e3⟩ := execute_time he
  obtain ⟨m, t, hm, ht, hj, _⟩ := execute_inv he
  obtain ⟨l1, _, rfl⟩ := settle_spec hm
  obtain ⟨t1, t2, t3, t4, t5, t6, _, _⟩ := transfers_spec _ ht
  obtain ⟨j1, j2, j3, _, _, _, _, j8⟩ := joinStep_spec hj
  simp only [State.begin] at t1 t3 t5
  obtain ⟨_, _, _, sp⟩ := advance_keeps c h s s.laneHeight (b.laneHeight - s.laneHeight)
  have cl : ∀ c', t.closed c' = closedBy c' (h.effects.take b.laneHeight) := fun c' => by
    rw [t3, advance_closed (hc c')]; congr 2; omega
  have kept : ∀ id ∈ s.spent, id ∈ t.spent ∨ id.expired b.time = true := fun id hi => by
    rw [t5]
    cases hx : id.expired (b.time - keepSpent) with
    | true => exact .inr (expired_later hx (Nat.sub_le _ _))
    | false => exact .inl (List.mem_filter.mpr ⟨sp id hi, by simp [hx]⟩)
  refine ⟨l1, j1.trans t1, fun c' => by rw [j2, j1, t1]; exact cl c', fun id hi => ?_, ?_⟩
  · rw [j3, e2]; exact kept id hi
  · intro j hjb
    obtain ⟨a, _, _, d⟩ := j8 j hjb
    refine ⟨a.trans (by rw [cl]), fun id hi hs => ?_⟩
    rcases kept id hs with k | k
    · exact d id hi k
    · have := (e3 j hjb id hi).1
      rw [k] at this; cases this

theorem run_append {c : Chain} {h : History n} {s s' : State n} {l l' : List (Block n)} :
    run c h s (l ++ l') = some s' ↔ ∃ u, run c h s l = some u ∧ run c h u l' = some s' := by
  simp [run, List.foldlM_append, Option.bind_eq_some_iff]

theorem run_spec {c : Chain} {h : History n} {l : List (Block n)} {s s' : State n}
    (hc : Counts h s) (hr : run c h s l = some s') :
    Counts h s' ∧ ∀ x ∈ l, s.laneHeight ≤ x.laneHeight ∧
      ∀ j, x.join = some j → j.seq = closedBy c (h.effects.take x.laneHeight) + 1 ∧
        ∀ id ∈ ids j.programs, id ∉ s.spent := by
  induction l generalizing s with
  | nil => simp [run] at hr; subst hr; exact ⟨hc, by simp⟩
  | cons b l ih =>
    obtain ⟨u, hu, hr⟩ := run_cons.mp hr
    obtain ⟨a1, a2, a3, a4, a5⟩ := execute_spec' hc hu
    obtain ⟨b1, b2⟩ := ih a3 hr
    refine ⟨b1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a1, a5⟩
    · obtain ⟨d1, d2⟩ := b2 x hx
      refine ⟨by omega, fun j hj => ⟨(d2 j hj).1, fun id hi hs => ?_⟩⟩
      rcases a4 id hs with k | k
      · exact (d2 j hj).2 id hi k
      · exact expired_not_joined hr k x hx j hj hi

/-- Every finalized block of a chain within its fault limit, and what the lane decided. -/
structure Finalized (c : Chain) (start : State n) (lane : List (Merged n))
    (blocks : List (Block n)) : Prop where
  /-- Validators only vote for blocks that execute. -/
  valid : (run c (ofLane lane) start blocks).isSome
  /-- Validators only vote for merges that verify. -/
  verified : ∀ m ∈ lane, m.verify = true
  /-- Certificates only exist for finalized blocks. -/
  genuine : Genuine c blocks lane

theorem counts_new (h : History n) (balance : Fin n → Nat) (bid fee key : Nat) :
    Counts h (State.new balance bid fee key) := fun c => by simp [State.new, closedBy]

structure Good (c : Chain) (supply : Nat) (h : History n) (past : List (Block n)) (s : State n) :
    Prop where
  inv : Inv c s
  counts : Counts h s
  supply : s.supply = supply
  made : ∀ x ∈ past, ∀ j, x.join = some j →
    j.seq ≤ s.joined ∧ (s.closed c < j.seq → s.openJoin = some j)

/-- When a chain applies a merged block, it made the join that the block closes, and made it
before. -/
theorem backed_claim {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {b : Block n} {s : State n} {supply : Nat}
    (hf : Finalized c (.new balance bid fee key) lane (past ++ b :: rest))
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s)
    (g : Good c supply (ofLane lane) past s) (e : Nat) (h2 : e < b.laneHeight) {m : Merged n}
    (hm : lane[e]? = some m) (he : (ofLane lane).effects[e]? = some (some (resolve m)))
    {j : Join n} (hj : m.claim c = some j) :
    j.seq ≤ s.joined ∧ (s.closed c < j.seq → s.openJoin = some j) := by
  obtain ⟨m', hm', _, hs⟩ := ofLane_source lane he
  rw [hm] at hm'; cases hm'
  obtain ⟨z, hz, hjz⟩ := hf.genuine m (List.mem_of_getElem? hm) j hj
  obtain ⟨last, hl⟩ := Option.isSome_iff_exists.mp hf.valid
  obtain ⟨u, hu, hl⟩ := run_append.mp hl
  rw [hr] at hu; cases hu
  simp only [List.mem_append] at hz
  rcases hz with hz | hz
  · exact g.made z hz j hjz
  · -- A join made later has a higher number.
    exfalso
    have a := (run_spec g.counts hl).2 z hz
    have a1 := (a.2 j hjz).1
    have le : b.laneHeight ≤ z.laneHeight := by
      obtain ⟨v, hv, hl⟩ := run_cons.mp hl
      obtain ⟨_, x2, x3, _, _⟩ := execute_spec' g.counts hv
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Nat.le_refl _
      · have := ((run_spec x3 hl).2 z hz).1; omega
    have b1 := closedBy_take_succ c (ofLane lane).effects e
    rw [he] at b1
    simp only [resolve_closes, hj, Option.isSome_some, Bool.true_or, ite_true] at b1
    have b2 := closedBy_take_le c (ofLane lane).effects (show e + 1 ≤ z.laneHeight by omega)
    have b3 := hs c j hj
    omega

theorem backed {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {b : Block n} {s : State n} {supply : Nat}
    (hf : Finalized c (.new balance bid fee key) lane (past ++ b :: rest))
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s)
    (g : Good c supply (ofLane lane) past s) (e : Nat) (h2 : e < b.laneHeight)
    (r : Resolution n) (he : (ofLane lane).effects[e]? = some (some r)) :
    ∃ m, Backed c (ofLane lane) s e r m := by
  obtain ⟨m, hm, rfl, hs⟩ := ofLane_source lane he
  exact ⟨m, rfl, hf.verified m (List.mem_of_getElem? hm), hs c, fun j hj =>
    backed_claim hf hr g e h2 hm he hj⟩

theorem good_of_prefix {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n}
    (hf : Finalized c (.new balance bid fee key) lane (past ++ rest))
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s) :
    Good c (total balance) (ofLane lane) past s := by
  suffices ∀ (l done : List (Block n)) (u : State n), done ++ l = past →
      run c (ofLane lane) (.new balance bid fee key) done = some u →
      Good c (total balance) (ofLane lane) done u →
      run c (ofLane lane) u l = some s → Good c (total balance) (ofLane lane) past s by
    refine this past [] _ rfl rfl ⟨⟨fun _ => rfl, ?_⟩, counts_new _ _ _ _ _, rfl, ?_⟩ hr <;>
      simp [State.new]
  intro l
  induction l with
  | nil => intro done u e _ g h; simp [run] at e h; subst e h; exact g
  | cons b l ih =>
    intro done u e hu g h
    obtain ⟨v, hv, h⟩ := run_cons.mp h
    refine ih (done ++ [b]) v (by simpa using e) (run_append.mpr ⟨u, hu, by simp [run, hv]⟩) ?_ h
    have hf' : Finalized c (.new balance bid fee key) lane (done ++ b :: (l ++ rest)) := by
      have : done ++ b :: (l ++ rest) = past ++ rest := by rw [← e]; simp
      rw [this]; exact hf
    have ec := (execute_spec' g.counts hv).2.2.1
    obtain ⟨m, t, hm, ht, hj, _⟩ := execute_inv hv
    obtain ⟨l1, _, rfl⟩ := settle_spec hm
    have hb : ∀ e, u.laneHeight ≤ e → e < u.laneHeight + (b.laneHeight - u.laneHeight) →
        ∀ r, (ofLane lane).effects[e]? = some (some r) → ∃ m, Backed c (ofLane lane) u e r m :=
      fun e _ h2 r he => backed hf' hu g e (by omega) r he
    obtain ⟨i1, s1⟩ := g.inv.advance_inv (g.counts c) _ hb
    have shape := g.inv.advance (g.counts c) _ hb
    obtain ⟨k1, _, _, _⟩ := advance_keeps c (ofLane lane) u u.laneHeight
      (b.laneHeight - u.laneHeight)
    obtain ⟨_, t2, t3, t4, _, t6, t7, _⟩ := transfers_spec _ ht
    obtain ⟨_, j2, _, j4, j5, j6, j7, j8⟩ := joinStep_spec hj
    simp only [State.begin] at t2 t3 t4
    refine ⟨j6 (t7 ⟨i1.idle, fun j ho => ⟨(i1.held j ho).joined, (i1.held j ho).verified,
      (i1.held j ho).seq, (i1.held j ho).real⟩⟩), ec, ?_, ?_⟩
    · rw [j4, t6]; exact s1.trans g.supply
    · intro x hx j hjx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨a1, a2⟩ := g.made x hx j hjx
        have jl := g.inv.joined_le
        refine ⟨by rw [t2] at j5; omega, fun lt => ?_⟩
        rw [j2, t3] at lt
        have hjo : u.openJoin = some j := a2 (by
          rcases shape with ⟨_, _, f, _⟩ | ⟨_, _, _, _, _, _, _, _, f, _⟩ <;> omega)
        have hq := (g.inv.held j hjo).seq
        cases hbj : b.join with
        | none =>
          rw [j7 hbj, t4]
          rcases shape with ⟨a, _⟩ | ⟨_, _, _, _, _, _, _, _, f, _⟩
          · exact a.trans hjo
          · omega
        | some y =>
          -- Nothing can be joined while `j` is open.
          have := j8 y hbj
          rcases shape with ⟨_, _, f, f', _⟩ | ⟨_, _, _, _, _, _, _, _, f, _⟩
          · obtain ⟨_, w2, _⟩ := j8 y hbj
            have e1 := (g.inv.held j hjo).joined
            obtain ⟨w1, _⟩ := this
            rw [hbj] at hj
            simp only [joinStep] at hj
            split at hj
            · simp at hj
            rename_i u' y' hu'
            have := (join_spec hu').1
            rw [t2, t3] at this; omega
          · omega
      · obtain ⟨_, a2, a3, _⟩ := j8 j hjx
        exact ⟨by omega, fun _ => a3⟩

/-! ## Results -/

/-- **A chain's asset is never created or destroyed**, whatever the partner chain claims about its
own accounts. Fees only move it. -/
theorem supply_conserved {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n}
    (hf : Finalized c (.new balance bid fee key) lane (past ++ rest))
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s) :
    total s.balance + s.fees = total balance := (good_of_prefix hf hr).supply

/-- **Locks are live, and need a signature.** An account is only locked by the one join that no
merged block applied so far has closed, for a program that the account's owner signed. -/
theorem locks_are_live {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n}
    (hf : Finalized c (.new balance bid fee key) lane (past ++ rest))
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s) {i : Fin n}
    (hl : s.locks c i = true) :
    ∃ j, s.openJoin = some j ∧ j.seq = closedBy c ((ofLane lane).effects.take s.laneHeight) + 1 ∧
      ∃ p ∈ j.programs, touches p.request.ops c i = true ∧ i ∈ p.request.signers := by
  have g := good_of_prefix hf hr
  simp only [State.locks] at hl
  split at hl
  · rename_i j hj
    have h := g.inv.held j hj
    refine ⟨j, hj, by rw [h.seq, g.counts c], ?_⟩
    simp only [used, List.any_eq_true] at hl
    obtain ⟨p, hp, ht⟩ := hl
    refine ⟨p, hp, ht, ?_⟩
    have hv := h.verified
    simp only [verifyJoin, Bool.and_eq_true, List.all_eq_true] at hv
    have hv := hv.1.2 p hp
    simp only [Request.verify, Request.owns, Bool.and_eq_true, List.all_eq_true] at hv
    have := hv.2 i (List.mem_finRange i)
    cases c <;> simpa [ht] using this
  · cases hl

/-- **A chain can always abort alone.** Its open join is all it needs for a valid merged block that
closes it. -/
theorem can_abort_alone {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n}
    (hf : Finalized c (.new balance bid fee key) lane (past ++ rest))
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s) {j : Join n}
    (hj : s.openJoin = some j) (hs : s.laneHeight = lane.length) :
    (Merged.abort c j).verify = true ∧ (ofLane lane).fits (.abort c j) = true := by
  have g := good_of_prefix hf hr
  have h := g.inv.held j hj
  refine ⟨h.verified, ?_⟩
  have e : j.seq = (ofLane lane).closed c + 1 := by
    rw [h.seq, g.counts c, ofLane_closed, hs, List.take_of_length_le (by rw [ofLane_length]; omega)]
  cases c <;> simp [History.fits, Merged.claim, e]

/-- **Locking is not free.** Every program in a join has paid for all that it locks, at no less than
the lowest bid that the chain accepts now, unless the chain joined it before. This does not depend on
what the program does later. -/
theorem locks_are_paid {c : Chain} {s s' : State n} {rs : List (Request n)} {j : Join n}
    (h : s.join c rs = some (s', j)) :
    s'.fees + s.keyFee * s.keys = s.fees + newCost c s.tries rs + s.keyFee * s'.keys ∧
      ∀ r ∈ rs, r.id ∈ s.tries ∨ s.acceptedBid * (footprint r.ops c).length ≤ r.cost c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, a, b⟩ := join_spec h
  exact ⟨a, fun r hr => (b r hr).imp id fun h => Nat.mul_le_mul_right _ h⟩

/-- A chain never accepts less than its fixed minimum, nor more than the current one. -/
theorem accepted_bid_bounds (s : State n) :
    s.minBid ≤ s.acceptedBid ∧ s.acceptedBid ≤ s.currentBid := by
  simp only [State.acceptedBid, State.currentBid]; omega

/-- **A join says what is enough.** Until a chain joins again, it accepts every bid that is at least what
its last join asked for. So a chain that joins first can tell what its partner will accept. -/
theorem asked_is_enough {c : Chain} {s s' : State n} {rs : List (Request n)} {j : Join n}
    (h : s.join c rs = some (s', j)) (k : Nat) :
    { s' with demand := s'.demand.advance s'.minBid k }.acceptedBid ≤ j.asks := by
  have idle : ∀ (least top k : Nat) (d : Demand), d.joins = 0 → d.bytes = 0 → least ≤ top →
      min (max d.bid least) d.before ≤ top →
      max d.bid least ≤ top + (max d.bid least + 7) / 8 →
      max (min (max (d.advance least k).bid least) (d.advance least k).before) least ≤ top := by
    intro least top k
    induction k with
    | zero => intro d _ _ _ _ _; rw [Demand.advance]; omega
    | succ k ih =>
      intro d hj hb hl _ h
      have e : d.step least = ⟨max least (max d.bid least - (max d.bid least + 7) / 8),
          max d.bid least, d.period + 1, 0, 0⟩ := by
        simp only [Demand.step, hj, hb, Nat.zero_mul, Nat.lt_irrefl, ite_false]
      rw [Demand.advance, e]
      exact ih _ rfl rfl hl (by dsimp only; omega) (by dsimp only; omega)
  simp only [State.join] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i u ps _
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [State.acceptedBid, State.currentBid]
  cases k with
  | zero => rw [Demand.advance]; dsimp only; omega
  | succ k =>
    rw [Demand.advance]
    apply idle
    · rw [Demand.step]
    · rw [Demand.step]
    · omega
    all_goals
      simp only [Demand.step]
      generalize maxU64 = top
      split <;> omega

/-- **The minimum bid follows demand.** From one period to the next it changes by an eighth at most,
rounded up, and never falls below the fixed minimum. If joins were more than half full on average, it
rises, unless it is zero or cannot get any higher. Otherwise it falls, unless it is as low as it gets. -/
theorem bid_follows_demand (least : Nat) (d : Demand) (h : max d.bid least ≤ maxU64) :
    let bid := max d.bid least
    let next := (d.step least).bid
    least ≤ next ∧ next ≤ bid + (bid + 7) / 8 ∧ bid ≤ next + (bid + 7) / 8 ∧
      (d.joins * busy < d.bytes → bid ≤ next ∧ (0 < bid → bid < maxU64 → bid < next)) ∧
      (d.bytes ≤ d.joins * busy → next ≤ bid ∧ (least < bid → next < bid)) := by
  simp only [Demand.step]
  generalize maxU64 = top at h ⊢
  split <;> omega

/-- **It comes down again.** Without joins, the minimum bid returns to the fixed one. -/
theorem bid_returns (least : Nat) (d : Demand) (h : d.joins = 0) (hb : d.bytes = 0) :
    ∀ k, d.bid ≤ least + k → (d.advance least (k + 1)).bid = least := by
  have fall : ∀ d : Demand, d.joins = 0 → d.bytes = 0 →
      (d.step least).bid = max least (max d.bid least - (max d.bid least + 7) / 8) := by
    intro d h hb
    simp only [Demand.step, h, hb, Nat.zero_mul, Nat.lt_irrefl, ite_false]
  intro k
  induction k generalizing d with
  | zero =>
    intro hk
    rw [Demand.advance, Demand.advance, fall d h hb]; omega
  | succ k ih =>
    intro hk
    rw [Demand.advance]
    have hs := fall d h hb
    have hj : (d.step least).joins = 0 := by rw [Demand.step]
    have hy : (d.step least).bytes = 0 := by rw [Demand.step]
    generalize d.step least = e at hs hj hy ⊢
    exact ih e hj hy (by omega)

/-- **Payments are not free.** The chain collects the fees of all payments in a block, and none is
below its minimum. -/
theorem payments_are_paid {c : Chain} {s s' : State n} {l : List (Transfer n)}
    (h : l.foldlM (State.transfer c) s = some s') :
    s'.fees + s.keyFee * s.keys = s.fees + (l.map (·.fee)).sum + s.keyFee * s'.keys ∧
      ∀ t ∈ l, s.minFee ≤ t.fee := by
  obtain ⟨_, _, _, _, _, _, _, _, a, b⟩ := transfers_spec l h
  exact ⟨a, b⟩

/-- What a chain charges for a key never changes, and it got that much for each key it keeps. -/
def Paid (key : Nat) (s : State n) : Prop := s.keyFee = key ∧ key * s.keys ≤ s.fees

theorem execute_paid {c : Chain} {h : History n} {key : Nat} {s s' : State n} {b : Block n}
    (he : s.execute c h b = some s') (hp : Paid key s) : Paid key s' := by
  obtain ⟨m, t, hm, ht, hj, _⟩ := execute_inv he
  obtain ⟨_, _, rfl⟩ := settle_spec hm
  obtain ⟨k1, k2, k3⟩ := advance_fees c h s s.laneHeight (b.laneHeight - s.laneHeight)
  obtain ⟨_, _, _, _, _, _, _, t1, t2, _⟩ := transfers_spec _ ht
  obtain ⟨rfl, hp⟩ := hp
  have t1 : t.keyFee = s.keyFee := t1.trans k1
  have hu : Paid s.keyFee t := by
    refine ⟨t1, ?_⟩
    simp only [State.keys, State.begin, k1, k2, k3] at t2 hp ⊢; omega
  cases e : b.join with
  | none => rw [e] at hj; simp only [joinStep, Option.some.injEq] at hj; exact hj ▸ hu
  | some j =>
    rw [e] at hj
    simp only [joinStep] at hj
    split at hj
    · simp at hj
    rename_i u j' hu'
    split at hj <;> simp at hj
    subst hj
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, j1, j2, _⟩ := join_spec hu'
    refine ⟨j1.trans t1, ?_⟩
    have := hu.2
    rw [t1] at j2; omega

/-- **Keys are not free.** In every state that a chain can reach, it has collected the price of every
key it keeps. This holds whatever the partner or faulty validators do. -/
theorem keys_are_paid {c : Chain} {h : History n} {balance : Fin n → Nat} {bid fee key : Nat}
    {blocks : List (Block n)} {s : State n}
    (hr : run c h (.new balance bid fee key) blocks = some s) : key * s.keys ≤ s.fees := by
  suffices ∀ (l : List (Block n)) (u : State n), Paid key u → run c h u l = some s → Paid key s by
    refine (this blocks _ ⟨rfl, ?_⟩ hr).2
    simp [State.keys, State.new]
  intro l
  induction l with
  | nil => intro u hp h; simp [run] at h; exact h ▸ hp
  | cons b l ih =>
    intro u hp h
    obtain ⟨v, hv, h⟩ := run_cons.mp h
    exact ih v (execute_paid hv hp) h

/-- **Nothing runs twice.** Once a chain applied a merged block that settles a request, no later
block of the chain joins it again. This holds although the chain forgets it some time after it
expired. -/
theorem never_again {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s last : State n}
    (hr : run c (ofLane lane) (.new balance bid fee key) past = some s)
    (hl : run c (ofLane lane) s rest = some last) {id : Id n} (hs : id ∈ s.spent) :
    ∀ x ∈ rest, ∀ j, x.join = some j → id ∉ ids j.programs := fun x hx j hj hi =>
  (((run_spec (run_spec (counts_new _ _ _ _ _) hr).1 hl).2 x hx).2 j hj).2 id hi hs

/-- **Finished requests are forgotten.** In every state that a chain can reach, it only remembers
those that expired at most `keepSpent` before its last block, or did not yet. -/
theorem only_recent_kept {c : Chain} {h : History n} {balance : Fin n → Nat} {bid fee key : Nat}
    {blocks : List (Block n)} {s : State n}
    (hr : run c h (.new balance bid fee key) blocks = some s) :
    ∀ id ∈ s.spent, id.expired (s.time - keepSpent) = false := by
  suffices ∀ (l : List (Block n)) (u : State n),
      (∀ id ∈ u.spent, id.expired (u.time - keepSpent) = false) → run c h u l = some s →
      ∀ id ∈ s.spent, id.expired (s.time - keepSpent) = false from
    this blocks _ (by simp [State.new]) hr
  intro l
  induction l with
  | nil => intro u hu h; simp [run] at h; exact h ▸ hu
  | cons b l ih =>
    intro u _ h
    obtain ⟨v, hv, h⟩ := run_cons.mp h
    refine ih v (fun id hi => ?_) h
    obtain ⟨_, e, _⟩ := execute_time hv
    obtain ⟨m, t, _, ht, hj, _⟩ := execute_inv hv
    obtain ⟨_, _, _, _, t5, _⟩ := transfers_spec _ ht
    rw [(joinStep_spec hj).2.2.1, t5] at hi
    rw [e]
    simpa using (List.mem_filter.mp hi).2

/-- `m` is the merged block at height `k`, and it fits the open joins. -/
def Settles (lane : List (Merged n)) (k : Nat) (m : Merged n) : Prop :=
  0 < k ∧ lane[k - 1]? = some m ∧ (ofLane lane).effects[k - 1]? = some (some (resolve m))

/-- One of a chain's finalized blocks makes it apply the merged block at height `k`. `before` holds
its accounts after the previous block, `after` those before the block's own transactions. -/
def Applies (c : Chain) (balance : Fin n → Nat) (bid fee key : Nat) (lane : List (Merged n)) (k : Nat)
    (before after : State n) : Prop :=
  ∃ (past rest : List (Block n)) (next : Block n),
    Finalized c (.new balance bid fee key) lane (past ++ next :: rest) ∧
    run c (ofLane lane) (.new balance bid fee key) past = some before ∧
    before.settle c (ofLane lane) next.laneHeight = some after ∧
    before.laneHeight < k ∧ k ≤ next.laneHeight

/-- A merged block that closes a chain's join closes the open one, and nothing else changes the
balances meanwhile. -/
theorem Applies.effect {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat} {lane : List (Merged n)}
    {k : Nat} {before after : State n} (h : Applies c balance bid fee key lane k before after)
    {m : Merged n} (hk : Settles lane k m) {j : Join n} (hj : m.claim c = some j) :
    before.openJoin = some j ∧ Held c before j ∧ after.openJoin = none ∧
      after.balance = (before.apply c (resolve m)).balance ∧
      ∀ p ∈ (resolve m).outcomes, p.1 ∈ after.spent := by
  obtain ⟨past, rest, next, hf, hr, hs, h1, h2⟩ := h
  have g := good_of_prefix hf hr
  obtain ⟨l1, _, rfl⟩ := settle_spec hs
  have hc : (resolve m).closes c = true := by rw [resolve_closes, hj]; rfl
  have sp := advance_spends c (ofLane lane) before before.laneHeight
    (next.laneHeight - before.laneHeight) (by omega) (by omega) hk.2.2
  rcases g.inv.advance (g.counts c) (next.laneHeight - before.laneHeight)
    (fun e _ h2 r he => backed hf hr g e (by omega) r he) with
    ⟨_, _, _, _, q⟩ | ⟨e, x, _, _, a3, _, a6, _, _, a8, a9⟩
  · rw [q (k - 1) _ (by omega) (by omega) hk.2.2] at hc; cases hc
  · have hsk : (resolve m).skips = false := by
      cases m with
      | skip => simp [Merged.claim] at hj
      | execute | abort => rfl
    have hke := a9 (k - 1) _ (by omega) (by omega) hk.2.2 hc hsk
    subst hke
    have e := a3.symm.trans hk.2.2
    simp only [Option.some.injEq] at e
    have ho : before.openJoin = some j := by
      obtain ⟨w, hw, _, hseq⟩ := ofLane_source lane hk.2.2
      rw [hk.2.1] at hw; cases hw
      have q := hseq c j hj
      have le := closedBy_take_le c (ofLane lane).effects
        (show before.laneHeight ≤ k - 1 by omega)
      rw [← g.counts c] at le
      exact (backed_claim hf hr g (k - 1) (by omega) hk.2.1 hk.2.2 hj).2 (by omega)
    exact ⟨ho, g.inv.held j ho, a6, by rw [← e]; exact a8, sp⟩

/-- **Aborts change no balance.** They only release what the join locked, and give up programs that were
on their last try. -/
theorem abort_only_unlocks {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat}
    {lane : List (Merged n)} {k : Nat} {before after : State n}
    (h : Applies c balance bid fee key lane k before after) {j : Join n}
    (hk : Settles lane k (.abort c j)) :
    before.openJoin = some j ∧ after.openJoin = none ∧ after.balance = before.balance ∧
      ∀ o ∈ (resolve (.abort c j)).outcomes,
        o.2 = false ∧ ∃ p ∈ j.programs, p.last = true ∧ p.request.id = o.1 := by
  obtain ⟨a, _, b, d, _⟩ := h.effect hk (j := j) (by simp [Merged.claim])
  refine ⟨a, b, by rw [d]; funext i; simp [State.apply, resolve], ?_⟩
  intro o ho
  simp only [resolve, ids, List.map_map, List.mem_map, List.mem_filter, Function.comp] at ho
  obtain ⟨p, ⟨hp, hl⟩, rfl⟩ := ho
  exact ⟨rfl, p, hp, hl, rfl⟩

/-- **Skipped merges change no balance.** One closes the open join, whatever that is, and releases what
it locked. Then the chain can join again. It gives up programs that it has tried `maxTries` times. -/
theorem skip_only_unlocks {c : Chain} {balance : Fin n → Nat} {bid fee key : Nat}
    {lane : List (Merged n)} {k : Nat} {before after : State n}
    (h : Applies c balance bid fee key lane k before after) (hk : Settles lane k .skip)
    (first : before.laneHeight + 1 = k) (last : after.laneHeight = k) :
    after.openJoin = none ∧ (∀ i, after.locks c i = false) ∧ after.joined = after.closed c ∧
      after.balance = before.balance ∧
      ∀ id ∈ after.spent, id ∈ before.spent ∨ maxTries ≤ before.tries.count id := by
  obtain ⟨past, rest, next, hf, hr, hs, _, _⟩ := h
  have g := good_of_prefix hf hr
  obtain ⟨_, _, rfl⟩ := settle_spec hs
  simp only at last
  have e1 : next.laneHeight - before.laneHeight = 1 := by omega
  have he : (ofLane lane).effects[before.laneHeight + 0]? = some (some (resolve .skip)) := by
    have := hk.2.2
    rwa [show k - 1 = before.laneHeight + 0 by omega] at this
  have e : before.advance c (ofLane lane) before.laneHeight 1 = before.apply c (resolve .skip) := by
    simp only [State.advance, he]
  simp only [e1, e]
  refine ⟨by simp [State.apply, resolve], by simp [State.locks, State.apply, resolve], ?_,
    by funext i; simp [State.apply, resolve], ?_⟩
  · simp only [State.apply, resolve, Bool.true_and, ite_true, beq_iff_eq]
    cases ho : before.openJoin with
    | none => simp [g.inv.idle ho]
    | some j => simp [(g.inv.held j ho).joined]
  · intro id hi
    simp only [State.apply, resolve, List.map_nil, List.nil_append, List.mem_append, List.mem_filter,
      State.givesUp, Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | hi
    · exact .inr hi.2.2
    · exact .inl hi

/-- Two chains that agree on every height they both decided settle requests alike. -/
theorem same_effect {l l' : List (Merged n)}
    (h : ∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → x = y) {i : Nat}
    (hi : i < l.length) (hi' : i < l'.length) :
    (ofLane l).effects[i]? = (ofLane l').effects[i]? := by
  have e : l.take (i + 1) = l'.take (i + 1) := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take]
    split
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some (h j _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _))
    · rfl
  have a := congrArg (fun x => x[i]?) (ofLane_take l (i + 1))
  have b := congrArg (fun x => x[i]?) (ofLane_take l' (i + 1))
  simp only [List.getElem?_take, Nat.lt_succ_self, ite_true] at a b
  rw [a, b, e]

/-- **Merges are atomic.** Suppose the chains agree on the merged blocks they decided, and the one at
height `k` closes the joins `a` and `b`. Then on both chains it has exactly the effect of running the
programs that both joins contain, one after the other, over the real balances of both chains just
before each applied it. A program with a step that fails changes neither chain. Afterwards both joins
are closed, and none of these programs can be joined again. -/
theorem merge_is_atomic {balance : Chain → Fin n → Nat} {bid fee key : Chain → Nat}
    {lane : Chain → List (Merged n)} {k : Nat} {a b : Join n} {before after : Chain → State n}
    (agree : ∀ (i : Nat) x y, (lane .A)[i]? = some x → (lane .B)[i]? = some y → x = y)
    (hk : Settles (lane .A) k (.execute a b))
    (h : ∀ c, Applies c (balance c) (bid c) (fee c) (key c) (lane c) k (before c) (after c)) :
    let real : View n := fun c i =>
      if (before c).locks c i then some ((before c).balance i) else none
    ∀ c, (before c).openJoin = (Merged.execute a b).claim c ∧ (after c).openJoin = none ∧
      (∀ i, (after c).balance i =
        (runAll (shared a b) real c i).getD ((before c).balance i)) ∧
      ∀ r ∈ shared a b, r.id ∈ (after c).spent := by
  intro real
  have hk : ∀ c, Settles (lane c) k (.execute a b)
    | .A => hk
    | .B => by
      obtain ⟨_, _, next, _, _, hs, h1, h2⟩ := h .B
      have hl := (settle_spec hs).2.1
      rw [ofLane_length] at hl
      have hlt : k - 1 < (lane .B).length := by have := hk.1; omega
      have hlt' := (List.getElem?_eq_some_iff.mp hk.2.1).1
      have e := List.getElem?_eq_getElem hlt
      exact ⟨hk.1, by rw [e, ← agree _ _ _ hk.2.1 e],
        by rw [← same_effect agree hlt' hlt]; exact hk.2.2⟩
  have eff : ∀ c, ∃ j, (Merged.execute a b).claim c = some j ∧ (before c).openJoin = some j ∧
      Held c (before c) j ∧ (after c).openJoin = none ∧
      (after c).balance = ((before c).apply c (resolve (.execute a b))).balance ∧
      ∀ p ∈ (resolve (.execute a b)).outcomes, p.1 ∈ (after c).spent := fun c =>
    ⟨_, rfl, (h c).effect (hk c) rfl⟩
  have hview : joinedView a b = real := by
    funext c i
    obtain ⟨j, hj, ho, hh, _⟩ := eff c
    rw [joinedView_own hj, hh.lookup i]
    simp only [real, State.locks, ho]
  intro c
  obtain ⟨j, hj, ho, _, hn, hb, hs⟩ := eff c
  refine ⟨ho.trans hj.symm, hn, fun i => ?_, fun r hr => ?_⟩
  · rw [hb]
    simp only [State.apply, resolve, hview, Bool.true_and]
    split
    · rfl
    · rename_i hl
      have hs := (runAll_spec (shared a b) real c).2 i
      simp only [real, hl, Bool.false_eq_true, ite_false, Option.isSome_none,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
      simp only [real] at hs ⊢
      rw [hs]; rfl
  · have : r.id ∈ (results (shared a b) (joinedView a b)).map (·.1) := by
      rw [results_ids]; exact List.mem_map_of_mem hr
    obtain ⟨p, hp, e⟩ := List.mem_map.mp this
    exact e ▸ hs p (by simp [resolve, hp])

/-- **A validator that lags behind is not wrong.** Whatever it computed from the merged blocks it has
seen stays the same when it learns more of them. -/
theorem lagging_agrees {c : Chain} {seen later : List (Merged n)} {s s' : State n}
    {blocks : List (Block n)} (h : run c (ofLane seen) s blocks = some s') :
    run c (ofLane (seen ++ later)) s blocks = some s' := by
  obtain ⟨more, hm⟩ := ofLane_append seen later
  have adv : ∀ (s : State n) k d, k + d ≤ seen.length →
      s.advance c (ofLane (seen ++ later)) k d = s.advance c (ofLane seen) k d := by
    intro s k d hd
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [State.advance]
      rw [ih (by omega), hm, List.getElem?_append_left (by rw [ofLane_length]; omega)]
  induction blocks generalizing s with
  | nil => exact h
  | cons b l ih =>
    obtain ⟨u, hu, h⟩ := run_cons.mp h
    refine run_cons.mpr ⟨u, ?_, ih h⟩
    obtain ⟨m, t, hs, _⟩ := execute_inv hu
    obtain ⟨h1, h2, _⟩ := settle_spec hs
    rw [ofLane_length] at h2
    have es : s.settle c (ofLane (seen ++ later)) b.laneHeight
        = s.settle c (ofLane seen) b.laneHeight := by
      have g : ¬ (seen ++ later).length < b.laneHeight := by simp; omega
      have g' : ¬ seen.length < b.laneHeight := by omega
      simp only [State.settle, ofLane_length, g, g', adv _ _ _
        (show s.laneHeight + (b.laneHeight - s.laneHeight) ≤ seen.length by omega)]
    simpa only [State.execute, es] using hu

/-- **The voting rules give the agreement that `merge_is_atomic` needs.** At every height `i`, two
nodes run the consensus rules, one for each chain, within the cross-chain fault limits. `payload`
finds a merged block by its digest. -/
theorem lanes_agree {G : HPaxos.Graph} (hG : G.Valid) {F : HPaxos.Validators}
    (hfa : G.common (G.mem .A) F ≤ G.faults .A) (hfb : G.common (G.mem .B) F ≤ G.faults .B)
    (hfs : G.common G.shared F ≤ G.crossFaults)
    {payload : Nat → Merged n} {lane : Chain → List (Merged n)}
    {messages : Chain → Nat → List HPaxos.Msg}
    (hids : ∀ i, HPaxos.CollisionFree (messages .A i) (messages .B i))
    (hF : ∀ i, HPaxos.Honest F (HPaxos.run G G.maxDepth (messages .A i)).dag
      (HPaxos.run G G.maxDepth (messages .B i)).dag)
    (decided : ∀ (c : Chain) (i : Nat) x, (lane c)[i]? = some x → ∃ b,
      (HPaxos.run G G.maxDepth (messages c i)).decided.get c = some b ∧ payload b.value = x) :
    ∀ (i : Nat) x y, (lane .A)[i]? = some x → (lane .B)[i]? = some y → x = y := by
  intro i x y hx hy
  obtain ⟨b, h, rfl⟩ := decided .A i x hx
  obtain ⟨b', h', rfl⟩ := decided .B i y hy
  rw [HPaxos.cross_agreement hG (hids i) (hF i) hfa hfb hfs h h']

end Merge
