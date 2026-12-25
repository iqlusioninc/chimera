import Merge.State
import HPaxos.Main

/-! # Merges are atomic, conserve both assets, and release their locks -/

namespace Merge
open HPaxos (Chain)
variable {n : Nat}

abbrev Done (h : History n) (k : Nat) : Id n → Prop := fun id => h.isSettled id k = true

theorem Wf.done_step {h : History n} (w : Wf h) {k k' : Nat} (hk : k ≤ k') (id : Id n) :
    (Done h k id ∨ ∃ p ∈ h.between k k', p.2.request = id) ↔ Done h k' id := by
  simp only [Done, w.isSettled, History.between, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (⟨p, a, b, c⟩ | ⟨p, ⟨a, b⟩, c⟩)
    · exact ⟨p, a, b, by omega⟩
    · exact ⟨p, a, c, b.2⟩
  · rintro ⟨p, a, b, c⟩
    by_cases e : p.1 ≤ k
    · exact .inl ⟨p, a, b, e⟩
    · exact .inr ⟨p, ⟨a, by omega, c⟩, b⟩

theorem settle_spec {c : Chain} {h : History n} (w : Wf h) {s s' : State n} {k : Nat}
    (hi : Inv c (Done h s.laneHeight) s) (hb : ∀ p ∈ h.between s.laneHeight k, Backed c s p.2)
    (hs : s.settle c h k = some s') :
    Inv c (Done h k) s' ∧ total s'.balance = total s.balance ∧ s'.joined = s.joined := by
  simp only [State.settle] at hs
  split at hs
  · simp at hs
  rename_i hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hc
  simp only [Option.some.injEq] at hs; subst hs
  obtain ⟨a, b, e⟩ := hi.applyAll _ hb
  have a := a.congr (w.done_step hc.1)
  exact ⟨⟨a.once, a.verified, a.held, a.locked⟩, b, e⟩

theorem settle_lane {c : Chain} {h : History n} {s s' : State n} {k : Nat}
    (hs : s.settle c h k = some s') : s'.laneHeight = k ∧ s.laneHeight ≤ k ∧ k ≤ h.height := by
  simp only [State.settle] at hs
  split at hs
  · simp at hs
  rename_i hc
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hc
  simp only [Option.some.injEq] at hs; subst hs; exact ⟨rfl, hc⟩

theorem transfers_spec {c : Chain} {done : Id n → Prop} (l : List (Transfer n)) {s s' : State n}
    (h : l.foldlM (State.transfer c) s = some s') :
    s'.laneHeight = s.laneHeight ∧ s'.joined = s.joined ∧
      (Inv c done s → Inv c done s' ∧ total s'.balance = total s.balance) := by
  induction l generalizing s with
  | nil => simp at h; subst h; exact ⟨rfl, rfl, fun i => ⟨i, rfl⟩⟩
  | cons t l ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    have keep : u.laneHeight = s.laneHeight ∧ u.joined = s.joined := by
      simp only [State.transfer] at hu
      split at hu
      · simp at hu
      split at hu
      · simp at hu
      split at hu <;> (simp at hu; subst hu; exact ⟨rfl, rfl⟩)
    obtain ⟨a, b, i⟩ := ih h
    refine ⟨a.trans keep.1, b.trans keep.2, fun hi => ?_⟩
    obtain ⟨x, y, _⟩ := hi.transfer hu
    exact ⟨(i x).1, (i x).2.trans y⟩

theorem joins_spec {c : Chain} {h : History n} {k : Nat} (l : List (Join n)) {s s' : State n}
    (hl : l.foldlM (joinStep c h k) s = some s') :
    s'.laneHeight = s.laneHeight ∧ (∀ j ∈ l, h.isSettled j.id k = false) ∧
      (∀ j ∈ l, j ∈ s'.joined) ∧ (∀ j ∈ s.joined, j ∈ s'.joined) ∧
      (Inv c (Done h k) s → Inv c (Done h k) s' ∧ total s'.balance = total s.balance) := by
  induction l generalizing s with
  | nil => simp at hl; subst hl; exact ⟨rfl, by simp, by simp, fun _ h => h, fun i => ⟨i, rfl⟩⟩
  | cons j l ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨u, hu, hl⟩ := hl
    simp only [joinStep] at hu
    split at hu
    · simp at hu
    rename_i hn
    split at hu
    · simp at hu
    rename_i v j' hj
    split at hu <;> simp at hu
    subst hu
    rename_i e
    subst e
    have keep : v.laneHeight = s.laneHeight ∧ v.joined = j' :: s.joined := by
      simp only [State.join] at hj
      split at hj
      · simp at hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, e⟩ := hj; exact ⟨rfl, congrArg (· :: s.joined) e⟩
    obtain ⟨a, b, d, m, i⟩ := ih hl
    refine ⟨a.trans keep.1, ?_, ?_, fun x hx => m x (by simp [keep.2, hx]), fun hi => ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hn
      · exact b x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact m _ (by simp [keep.2])
      · exact d x hx
    · obtain ⟨x, y, _⟩ := hi.join hn hj
      exact ⟨(i x).1, (i x).2.trans (by rw [y])⟩

theorem execute_inv {c : Chain} {h : History n} {s s' : State n} {b : Block n}
    (he : s.execute c h b = some s') : ∃ m t,
      s.settle c h b.laneHeight = some m ∧
      b.transfers.foldlM (State.transfer c) { m with height := m.height + 1 } = some t ∧
      b.joins.foldlM (joinStep c h b.laneHeight) t = some s' := by
  simp only [State.execute] at he
  split at he
  · simp at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨m, hm, t, ht, hj⟩ := he
  exact ⟨m, t, hm, ht, hj⟩

theorem execute_lane {c : Chain} {h : History n} {s s' : State n} {b : Block n}
    (he : s.execute c h b = some s') :
    s'.laneHeight = b.laneHeight ∧ s.laneHeight ≤ b.laneHeight ∧
      ∀ j ∈ b.joins, h.isSettled j.id b.laneHeight = false := by
  obtain ⟨m, t, hm, ht, hj⟩ := execute_inv he
  have a := settle_lane hm
  have b' := (transfers_spec (done := fun _ => False) _ ht).1
  have d := joins_spec _ hj
  exact ⟨d.1.trans (b'.trans a.1), a.2.1, d.2.1⟩

theorem run_cons {c : Chain} {h : History n} {s s' : State n} {b : Block n} {l : List (Block n)} :
    run c h s (b :: l) = some s' ↔ ∃ u, s.execute c h b = some u ∧ run c h u l = some s' := by
  simp [run, Option.bind_eq_some_iff]

theorem run_append {c : Chain} {h : History n} {s s' : State n} {l l' : List (Block n)} :
    run c h s (l ++ l') = some s' ↔ ∃ u, run c h s l = some u ∧ run c h u l' = some s' := by
  simp [run, List.foldlM_append, Option.bind_eq_some_iff]

/-- Lane heights never go back, and no block joins a request that is already settled. -/
theorem run_late {c : Chain} {h : History n} {l : List (Block n)} {s s' : State n}
    (hr : run c h s l = some s') : ∀ x ∈ l, s.laneHeight ≤ x.laneHeight ∧
      ∀ j ∈ x.joins, h.isSettled j.id x.laneHeight = false := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    obtain ⟨u, hu, hr⟩ := run_cons.mp hr
    have e := execute_lane hu
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact e.2
    · have := ih hr x hx
      exact ⟨by omega, this.2⟩

/-- Every finalized block of a chain within its fault limit, and what the lane decided. -/
structure Finalized (c : Chain) (start : Fin n → Nat) (lane : List (Merged n))
    (blocks : List (Block n)) : Prop where
  /-- Validators only vote for blocks that execute. -/
  valid : (run c (ofLane lane) (State.new start) blocks).isSome
  /-- Validators only vote for merges that verify. -/
  verified : ∀ m ∈ lane, m.verify = true
  /-- Certificates only exist for finalized blocks. -/
  genuine : Genuine c blocks lane

structure Good (c : Chain) (start : Fin n → Nat) (h : History n) (past : List (Block n))
    (s : State n) : Prop where
  inv : Inv c (Done h s.laneHeight) s
  supply : total s.balance = total start
  joined : ∀ x ∈ past, ∀ j ∈ x.joins, j ∈ s.joined

/-- When a chain applies a merge, it made the join that the merge relies on, and made it before. -/
theorem joined_before {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {b : Block n} {s : State n}
    (hf : Finalized c start lane (past ++ b :: rest))
    (hr : run c (ofLane lane) (State.new start) past = some s)
    (hj : ∀ x ∈ past, ∀ j ∈ x.joins, j ∈ s.joined) {x y : Join n} {k : Nat}
    (hm : .execute x y ∈ lane) (hp : (k, resolve (.execute x y)) ∈ (ofLane lane).resolutions)
    (hk : k ≤ b.laneHeight) : own c x y ∈ s.joined := by
  have hv := hf.verified _ hm
  obtain ⟨z, hz, hjz⟩ := hf.genuine x y hm
  have settled : ∀ k, b.laneHeight ≤ k → (ofLane lane).isSettled (own c x y).id k = true :=
    fun k hk => (ofLane_wf lane).isSettled.mpr
      ⟨_, hp, by rw [(own_verified hv c).1]; rfl, by simp only; omega⟩
  obtain ⟨end', he⟩ := Option.isSome_iff_exists.mp hf.valid
  obtain ⟨u, hu, he⟩ := run_append.mp he
  rw [hr] at hu; cases hu
  obtain ⟨u, hu, he⟩ := run_cons.mp he
  have l := execute_lane hu
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with hz | rfl | hz
  · exact hj z hz _ hjz
  · have := l.2.2 _ hjz
    rw [settled _ (Nat.le_refl _)] at this; cases this
  · have t := run_late he z hz
    have := t.2 _ hjz
    rw [settled _ (by omega)] at this; cases this

theorem backed {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {b : Block n} {s : State n}
    (hf : Finalized c start lane (past ++ b :: rest))
    (hr : run c (ofLane lane) (State.new start) past = some s)
    (hj : ∀ x ∈ past, ∀ j ∈ x.joins, j ∈ s.joined) :
    ∀ p ∈ (ofLane lane).between s.laneHeight b.laneHeight, Backed c s p.2 := by
  intro p hp w hw
  simp only [History.between, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨m, hm, e, _⟩ := ofLane_source lane p hp.1
  have hm := List.mem_of_getElem? hm
  cases m with
  | abort c' j => rw [e] at hw; simp [resolve] at hw
  | execute x y =>
    exact ⟨x, y, e, hf.verified _ hm, joined_before hf hr hj hm (e ▸ hp.1) hp.2.2⟩

theorem good_of_prefix {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n} (hf : Finalized c start lane (past ++ rest))
    (hr : run c (ofLane lane) (State.new start) past = some s) :
    Good c start (ofLane lane) past s := by
  suffices ∀ (l done : List (Block n)) (u : State n), done ++ l = past →
      run c (ofLane lane) (State.new start) done = some u → Good c start (ofLane lane) done u →
      run c (ofLane lane) u l = some s → Good c start (ofLane lane) past s by
    refine this past [] _ rfl rfl ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_⟩ hr <;> simp [State.new]
  intro l
  induction l with
  | nil => intro done u e _ g h; simp [run] at e h; subst e h; exact g
  | cons b l ih =>
    intro done u e hu g h
    obtain ⟨v, hv, h⟩ := run_cons.mp h
    refine ih (done ++ [b]) v (by simpa using e) (run_append.mpr ⟨u, hu, by simp [run, hv]⟩) ?_ h
    have hf' : Finalized c start lane (done ++ b :: (l ++ rest)) := by
      have : done ++ b :: (l ++ rest) = past ++ rest := by rw [← e]; simp
      rw [this]; exact hf
    obtain ⟨m, t, hm, ht, hj⟩ := execute_inv hv
    obtain ⟨i1, b1, j1⟩ := settle_spec (ofLane_wf lane) g.inv (backed hf' hu g.joined) hm
    have i1 : Inv c (Done (ofLane lane) b.laneHeight) { m with height := m.height + 1 } :=
      ⟨i1.once, i1.verified, i1.held, i1.locked⟩
    obtain ⟨_, j2, f2⟩ := transfers_spec _ ht
    obtain ⟨i2, b2⟩ := f2 i1
    obtain ⟨_, _, n3, m3, f3⟩ := joins_spec _ hj
    obtain ⟨i3, b3⟩ := f3 i2
    refine ⟨by rw [(execute_lane hv).1]; exact i3, ?_, ?_⟩
    · rw [b3, b2]; exact b1.trans g.supply
    · intro x hx j hjx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact m3 j (by rw [j2]; simp only; rw [j1]; exact g.joined x hx j hjx)
      · exact n3 j hjx

/-! ## Results -/

/-- **A chain's asset is never created or destroyed**, whatever the partner chain claims about its
own accounts. -/
theorem supply_conserved {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n} (hf : Finalized c start lane (past ++ rest))
    (hr : run c (ofLane lane) (State.new start) past = some s) :
    total s.balance = total start := (good_of_prefix hf hr).supply

/-- **Settling always unlocks.** An account is locked only by a request that no merged block applied
so far has settled, and only if the account's owner signed that request. -/
theorem locks_are_live {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n} (hf : Finalized c start lane (past ++ rest))
    (hr : run c (ofLane lane) (State.new start) past = some s) {i : Fin n} {id : Id n}
    (hl : s.lock i = some id) :
    (ofLane lane).isSettled id s.laneHeight = false ∧
      ∃ j ∈ s.joined, j.id = id ∧ i ∈ j.request.signers := by
  have g := (good_of_prefix hf hr).inv
  obtain ⟨hd, j, hj, e, hm⟩ := g.locked i id hl
  refine ⟨by simpa [Done] using hd, j, hj, e, ?_⟩
  have hv := g.verified j hj
  rw [locked_eq hv, mem_footprint] at hm
  simp only [verifyJoin, Request.verify, Bool.and_eq_true, List.all_eq_true] at hv
  have := hv.1.2 i (List.mem_finRange i)
  cases c <;> simpa [hm] using this

/-- **A chain can always abort alone.** Any join it made is enough for a valid abort. -/
theorem can_abort_alone {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)}
    {past rest : List (Block n)} {s : State n} (hf : Finalized c start lane (past ++ rest))
    (hr : run c (ofLane lane) (State.new start) past = some s) {j : Join n} (hj : j ∈ s.joined) :
    (Merged.abort c j).verify = true := (good_of_prefix hf hr).inv.verified j hj

/-- `m` is the merged block at height `k`, and the first to settle its request. -/
def Settles (lane : List (Merged n)) (k : Nat) (m : Merged n) : Prop :=
  lane[k - 1]? = some m ∧ (k, resolve m) ∈ (ofLane lane).resolutions

/-- One of a chain's finalized blocks makes it apply the merged block at height `k`. `before` holds
its accounts after the previous block, `after` those before the block's own transactions. -/
def Applies (c : Chain) (start : Fin n → Nat) (lane : List (Merged n)) (k : Nat)
    (before after : State n) : Prop :=
  ∃ (past rest : List (Block n)) (next : Block n),
    Finalized c start lane (past ++ next :: rest) ∧
    run c (ofLane lane) (State.new start) past = some before ∧
    before.settle c (ofLane lane) next.laneHeight = some after ∧
    before.laneHeight < k ∧ k ≤ next.laneHeight

theorem Applies.effect {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)} {k : Nat}
    {before after : State n} (h : Applies c start lane k before after) {m : Merged n}
    (hk : Settles lane k m) {i : Fin n} (hl : before.lock i = some (resolve m).request) :
    after.lock i = none ∧ after.balance i = (match (resolve m).writes with
      | some w => (w c i).getD 0
      | none => before.balance i) := by
  obtain ⟨past, rest, next, hf, hr, hs, h1, h2⟩ := h
  have w := ofLane_wf lane
  have hm : (k, resolve m) ∈ (ofLane lane).between before.laneHeight next.laneHeight := by
    simp [History.between, hk.2, h1, h2]
  simp only [State.settle] at hs
  split at hs
  · simp at hs
  simp only [Option.some.injEq] at hs; subst hs
  exact applyAll_locked _ before hl ⟨_, hm, rfl⟩ fun p hp e => by
    have := w.unique p (List.mem_filter.mp hp).1 _ hk.2 e
    rw [this]

/-- **Aborts change no balance.** They only release what the request locked. -/
theorem abort_only_unlocks {c c' : Chain} {start : Fin n → Nat} {lane : List (Merged n)} {k : Nat}
    {before after : State n} (h : Applies c start lane k before after) {j : Join n}
    (hk : Settles lane k (.abort c' j)) {i : Fin n} (hl : before.lock i = some j.id) :
    after.lock i = none ∧ after.balance i = before.balance i := h.effect hk hl

/-- Before a chain applies a merge, the balances in its join are the real ones, and locked. -/
theorem Applies.real {c : Chain} {start : Fin n → Nat} {lane : List (Merged n)} {k : Nat}
    {before after : State n} (h : Applies c start lane k before after) {a b : Join n}
    (hk : Settles lane k (.execute a b)) (i : Fin n) :
    (own c a b).lookup i =
        (if touches a.request.ops c i then some (before.balance i) else none) ∧
      (touches a.request.ops c i = true → before.lock i = some a.id) := by
  obtain ⟨past, rest, next, hf, hr, hs, h1, h2⟩ := h
  have hm := List.mem_of_getElem? hk.1
  have g := good_of_prefix hf hr
  have hj := joined_before hf hr g.joined hm hk.2 h2
  obtain ⟨e, _, ops⟩ := own_verified (hf.verified _ hm) c
  have hd : ¬ Done (ofLane lane) before.laneHeight (own c a b).id := by
    intro hd
    obtain ⟨p, hp, ep, hle⟩ := (ofLane_wf lane).isSettled.mp hd
    have := (ofLane_wf lane).unique p hp _ hk.2 (ep.trans e)
    rw [this] at hle; simp only at hle; omega
  exact ⟨ops ▸ g.inv.lookup hj hd i, fun ht => e ▸ (g.inv.lock_iff hj hd i).mpr (ops ▸ ht)⟩

/-- Two chains that agree on every height they both decided settle requests alike. -/
theorem same_resolution {l l' : List (Merged n)}
    (h : ∀ (i : Nat) x y, l[i]? = some x → l'[i]? = some y → x = y) {p : Nat × Resolution n}
    (hp : p ∈ (ofLane l).resolutions) (hk : p.1 ≤ l'.length) : p ∈ (ofLane l').resolutions := by
  have hk' : p.1 ≤ l.length := by rw [← ofLane_height]; exact (ofLane_wf l).below p hp
  have e : l.take p.1 = l'.take p.1 := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      exact congrArg some (h i _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _))
    · rfl
  have a := ofLane_append (l.take p.1) (l.drop p.1)
  have b := ofLane_append (l'.take p.1) (l'.drop p.1)
  rw [List.take_append_drop] at a b
  obtain ⟨m, ha, hm⟩ := a
  obtain ⟨m', hb, _⟩ := b
  rw [ha, List.mem_append] at hp
  rw [hb, List.mem_append, ← e]
  rcases hp with hp | hp
  · exact .inl hp
  · have := hm p hp
    rw [List.length_take] at this; omega

/-- **Merges are atomic.** Suppose the chains agree on the merged blocks they decided, and the one at
height `k` settles a request by executing it. Then on both chains it has exactly the effect of
running the program once over the real balances of both chains, just before each applied it. If a
step fails, neither chain changes. Either way every account the program names is unlocked. -/
theorem merge_is_atomic {start : Chain → Fin n → Nat} {lane : Chain → List (Merged n)} {k : Nat}
    {a b : Join n} {before after : Chain → State n}
    (agree : ∀ (i : Nat) x y, (lane .A)[i]? = some x → (lane .B)[i]? = some y → x = y)
    (hk : Settles (lane .A) k (.execute a b))
    (h : ∀ c, Applies c (start c) (lane c) k (before c) (after c)) :
    let ops := a.request.ops
    let real : View n := fun c i => if touches ops c i then some ((before c).balance i) else none
    ∀ c i, touches ops c i = true → (after c).lock i = none ∧
      (after c).balance i = match execute ops real with
        | some w => (w c i).getD 0
        | none => (before c).balance i := by
  intro ops real
  have hk : ∀ c, Settles (lane c) k (.execute a b)
    | .A => hk
    | .B => by
      obtain ⟨_, _, next, _, _, hs, h1, h2⟩ := h .B
      have hl := (settle_lane hs).2.2
      rw [ofLane_height] at hl
      have hlt : k - 1 < (lane .B).length := by omega
      have e := List.getElem?_eq_getElem hlt
      exact ⟨by rw [e, ← agree _ _ _ hk.1 e], same_resolution agree hk.2 (by simp only; omega)⟩
  have hview : joinedView a b = real := by
    funext c i; rw [joinedView_own]; exact ((h c).real (hk c) i).1
  intro c i ht
  have := (h c).effect (hk c) (((h c).real (hk c) i).2 ht)
  simpa only [resolve, hview] using this

/-- **A validator that lags behind is not wrong.** Whatever it computed from the merged blocks it has
seen stays the same when it learns more of them. -/
theorem lagging_agrees {c : Chain} {seen later : List (Merged n)} {s s' : State n}
    {blocks : List (Block n)} (h : run c (ofLane seen) s blocks = some s') :
    run c (ofLane (seen ++ later)) s blocks = some s' := by
  obtain ⟨more, hm, hlt⟩ := ofLane_append seen later
  have settled : ∀ id k, k ≤ seen.length →
      (ofLane (seen ++ later)).isSettled id k = (ofLane seen).isSettled id k := by
    intro id k hk
    have : ∀ p ∈ more, ¬ p.1 ≤ k := fun p hp => by have := hlt p hp; omega
    simp only [History.isSettled, (ofLane_wf _).settled, hm, List.map_append, List.any_append]
    rw [Bool.or_eq_left_iff_imp]
    intro hx
    simp only [List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true,
      decide_eq_true_eq] at hx
    obtain ⟨p, hp, _, hle⟩ := hx
    exact absurd hle (this p hp)
  have between : ∀ x k, k ≤ seen.length →
      (ofLane (seen ++ later)).between x k = (ofLane seen).between x k := by
    intro x k hk
    have : (more.filter fun p => decide (x < p.1) && decide (p.1 ≤ k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have := hlt p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [History.between, hm, List.filter_append, this, List.append_nil]
  induction blocks generalizing s with
  | nil => exact h
  | cons b l ih =>
    obtain ⟨u, hu, h⟩ := run_cons.mp h
    refine run_cons.mpr ⟨u, ?_, ih h⟩
    obtain ⟨m, t, hs, _⟩ := execute_inv hu
    have hl := (settle_lane hs).2.2
    rw [ofLane_height] at hl
    have es : s.settle c (ofLane (seen ++ later)) b.laneHeight
        = s.settle c (ofLane seen) b.laneHeight := by
      have g : ¬ (seen ++ later).length < b.laneHeight := by simp; omega
      have g' : ¬ seen.length < b.laneHeight := by omega
      simp only [State.settle, between _ _ hl, ofLane_height, g, g']
    have ej : joinStep c (ofLane (seen ++ later)) b.laneHeight
        = joinStep c (ofLane seen) b.laneHeight := by
      funext s j; simp only [joinStep, settled _ _ hl]
    simpa only [State.execute, es, ej] using hu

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
