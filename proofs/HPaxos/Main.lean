import HPaxos.Rules

/-!
# Agreement between nodes

Two nodes run the algorithm on any messages, in any valid order. The main theorems say when their
decisions have the same value.
-/

namespace HPaxos

/-! ## Views agree about each message -/

/-- Two entries that carry the same information, up to the order of lists. -/
structure Sim (x y : Entry) : Prop where
  msg : x.msg = y.msg
  history : ∀ z, z ∈ x.info.history ↔ z ∈ y.info.history
  ballot : x.info.ballot = y.info.ballot
  caught : ∀ i, i ∈ x.info.caught ↔ i ∈ y.info.caught
  fresh : ∀ c, x.info.fresh.get c = y.info.fresh.get c
  depth : ∀ c, x.info.depth.get c = y.info.depth.get c

namespace Sim

theorem refl (x : Entry) : Sim x x :=
  ⟨rfl, fun _ => .rfl, rfl, fun _ => .rfl, fun _ => rfl, fun _ => rfl⟩

theorem symm {x y : Entry} (h : Sim x y) : Sim y x :=
  ⟨h.msg.symm, fun z => (h.history z).symm, h.ballot.symm, fun i => (h.caught i).symm,
    fun c => (h.fresh c).symm, fun c => (h.depth c).symm⟩

theorem isVote {x y : Entry} (h : Sim x y) : x.isVote = y.isVote := by
  simp [Entry.isVote, h.msg]

theorem counts {x y : Entry} (h : Sim x y) (c : Chain) (j : Nat) :
    counts c j x = counts c j y := by
  simp [HPaxos.counts, h.fresh, h.depth]

end Sim

theorem contains_congr {l l' : List Nat} (h : ∀ i, i ∈ l ↔ i ∈ l') : l.contains = l'.contains := by
  funext i; rw [Bool.eq_iff_iff]; simpa using h i

theorem Conflict.map {P P' : Entry → Prop} (h : ∀ x, P x → ∃ x', P' x' ∧ Sim x x') {i : Nat}
    (hc : Conflict P i) : Conflict P' i := by
  obtain ⟨x, y, hx, hy, vx, vy, sx, sy, hne, h1, h2⟩ := hc
  obtain ⟨x', hx', ex⟩ := h x hx
  obtain ⟨y', hy', ey⟩ := h y hy
  refine ⟨x', y', hx', hy', ex.isVote ▸ vx, ey.isVote ▸ vy, ex.msg ▸ sx, ey.msg ▸ sy,
    ex.msg ▸ ey.msg ▸ hne, ?_, ?_⟩
  · rw [← ey.history, ← ex.msg]; exact h1
  · rw [← ex.history, ← ey.msg]; exact h2

/-- Entries with the same message and equivalent pasts carry the same information. -/
theorem Spec.sim {G : Graph} {D : Chain → Nat} {P P' : Entry → Prop} {e e' : Entry}
    (h : Spec G D P e) (h' : Spec G D P' e') (hm : e.msg = e'.msg)
    (hh : ∀ z, z ∈ e.info.history ↔ z ∈ e'.info.history)
    (f : ∀ x, P x → ∃ x', P' x' ∧ Sim x x') (b : ∀ x, P' x → ∃ x', P x' ∧ Sim x x') :
    Sim e e' := by
  have hv : e.isVote = e'.isVote := by simp [Entry.isVote, hm]
  have hbal : e.info.ballot = e'.info.ballot := by
    cases hbody : e.msg.body with
    | some k => rw [h.proposal k hbody, h'.proposal k (hm ▸ hbody)]
    | none =>
      have v : e.isVote = true := by simp [Entry.isVote, hbody]
      obtain ⟨x, hx, hxb⟩ := h.vote_ballot v
      obtain ⟨y, hy, hyb⟩ := h'.vote_ballot (hv ▸ v)
      obtain ⟨x', hx', ex⟩ := f x hx
      obtain ⟨y', hy', ey⟩ := b y hy
      refine Ballot.le_antisymm ?_ ?_
      · rw [← hxb, ex.ballot]; exact h'.ballot_max x' hx'
      · rw [← hyb, ey.ballot]; exact h.ballot_max y' hy'
  have hc : ∀ i, i ∈ e.info.caught ↔ i ∈ e'.info.caught := fun i =>
    (h.caught i).trans (Iff.trans ⟨Conflict.map f, Conflict.map b⟩ (h'.caught i).symm)
  have hcc := contains_congr hc
  have binds : ∀ {c x x'}, Sim x x' →
      (Binds G c e.info.caught x ↔ Binds G c e'.info.caught x') := by
    intro c x x' s; simp only [Binds, s.depth, hcc]
  refine ⟨hm, hh, hbal, hc, fun c => ?_, fun c => ?_⟩
  · rw [Bool.eq_iff_iff, h.fresh, h'.fresh, hv, hbal]
    refine and_congr Iff.rfl (and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · rintro ⟨u, hu, hub, huu⟩
      obtain ⟨u', hu', eu⟩ := f u hu
      refine ⟨u', hu', eu.ballot ▸ hub, fun w hw hwb => ?_⟩
      obtain ⟨w', hw', ew⟩ := b w hw
      rw [ew.msg, ← eu.msg]; exact huu w' hw' (ew.ballot ▸ hwb)
    · rintro ⟨u, hu, hub, huu⟩
      obtain ⟨u', hu', eu⟩ := b u hu
      refine ⟨u', hu', eu.ballot ▸ hub, fun w hw hwb => ?_⟩
      obtain ⟨w', hw', ew⟩ := f w hw
      rw [ew.msg, ← eu.msg]; exact huu w' hw' (ew.ballot ▸ hwb)
    · rintro k ⟨z, hz, hzb⟩
      obtain ⟨z', hz', ez⟩ := b z hz
      obtain ⟨y, hy, hyb, hmax, hval⟩ := k ⟨z', hz', (binds ez.symm).mpr hzb⟩
      obtain ⟨y', hy', ey⟩ := f y hy
      refine ⟨y', hy', (binds ey).mp hyb, fun w hw hwb => ?_, ey.ballot ▸ hval⟩
      obtain ⟨w', hw', ew⟩ := b w hw
      rw [ew.ballot, ← ey.ballot]; exact hmax w' hw' ((binds ew.symm).mpr hwb)
    · rintro k ⟨z, hz, hzb⟩
      obtain ⟨z', hz', ez⟩ := f z hz
      obtain ⟨y, hy, hyb, hmax, hval⟩ := k ⟨z', hz', (binds ez).mp hzb⟩
      obtain ⟨y', hy', ey⟩ := b y hy
      refine ⟨y', hy', (binds ey.symm).mpr hyb, fun w hw hwb => ?_, ey.ballot ▸ hval⟩
      obtain ⟨w', hw', ew⟩ := f w hw
      rw [ew.ballot, ← ey.ballot]; exact hmax w' hw' ((binds ew).mp hwb)
  · have key : ∀ k, 1 ≤ k → (k ≤ e.info.depth.get c ↔ k ≤ e'.info.depth.get c) := by
      intro k hk
      rw [h.depth c k hk, h'.depth c k hk, hv, hbal]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j =>
        imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun s => and_congr Iff.rfl
          (forall_congr' fun i => iff_congr Iff.rfl ⟨?_, ?_⟩)))))
      · rintro ⟨x, hx, sx, bx, cx⟩
        obtain ⟨x', hx', ex⟩ := f x hx
        exact ⟨x', hx', ex.msg ▸ sx, ex.ballot ▸ bx, ex.counts c j ▸ cx⟩
      · rintro ⟨x, hx, sx, bx, cx⟩
        obtain ⟨x', hx', ex⟩ := b x hx
        exact ⟨x', hx', ex.msg ▸ sx, ex.ballot ▸ bx, ex.counts c j ▸ cx⟩
    by_cases h1 : 1 ≤ e.info.depth.get c
    · have a := (key _ h1).mp (Nat.le_refl _)
      have b := (key _ (Nat.le_trans h1 a)).mpr (Nat.le_refl _)
      omega
    · by_cases h2 : 1 ≤ e'.info.depth.get c
      · have := (key _ h2).mpr (Nat.le_refl _); omega
      · omega

/-- Equal ids mean equal messages. In practice ids are collision-resistant digests. -/
def Consistent (d d' : DagState) : Prop :=
  ∀ e ∈ d, ∀ e' ∈ d', e.msg.id = e'.msg.id → e.msg = e'.msg

/-- What a message proves does not depend on who evaluates it, or on what else they know. -/
theorem Built.sim {G : Graph} {D : Chain → Nat} {d d' : DagState} (h : Built G D d)
    (h' : Built G D d') (hc : Consistent d d') :
    ∀ e ∈ d, ∀ e' ∈ d', e.msg.id = e'.msg.id → Sim e e' := by
  induction h with
  | nil => simp
  | @snoc d m info hd hnew he ih =>
    have ih := ih fun e hed => hc e (by simp [hed])
    have hI := (Built.snoc hd hnew he).inv
    have hI' := h'.inv
    intro e hed e' he' hid
    rcases List.mem_append.mp hed with hed' | hed'
    · exact ih e hed' e' he' hid
    simp only [List.mem_singleton] at hed'
    subst hed'
    have hm := hc _ hed e' he' hid
    -- References lead to entries both nodes already agree on.
    have old : ∀ r ∈ d ++ [⟨m, info⟩], r.msg.id ≠ m.id → r ∈ d := by
      intro r hr hrm
      rcases List.mem_append.mp hr with h | h
      · exact h
      · simp only [List.mem_singleton] at h; subst h; exact absurd rfl hrm
    have refne : ∀ r ∈ m.refs, r ≠ m.id := by
      obtain ⟨hr, _, _⟩ := evaluate_spec hd.inv he
      intro r hrr hrm
      obtain ⟨y, hy, hyr⟩ := hr r hrr
      exact hnew y hy (hyr.trans hrm)
    have hh : ∀ z, z ∈ info.history ↔ z ∈ e'.info.history := by
      intro z
      rw [hI.history _ hed z, hI'.history e' he' z, ← hm]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨r, hr, hrm, hz⟩
        obtain ⟨r', hr', hrr⟩ := hI'.refs e' he' _ (hm ▸ hrm)
        have s := ih r (old r hr (refne _ hrm)) r' hr' hrr.symm
        exact ⟨r', hr', hrr ▸ hrm, (s.history z).mp hz⟩
      · rintro ⟨r', hr', hrm, hz⟩
        obtain ⟨r, hr, hrr⟩ := hI.refs _ hed _ hrm
        have s := ih r (old r hr (hrr ▸ refne _ hrm)) r' hr' hrr
        exact ⟨r, hr, hrr ▸ hrm, (s.history z).mpr hz⟩
    refine (hI.spec _ hed).sim (hI'.spec e' he') hm hh ?_ ?_
    · rintro x ⟨hx, hxh, hxm⟩
      obtain ⟨x', hx', hxx, _⟩ := hI'.known e' he' _ ((hh _).mp hxh)
      exact ⟨x', ⟨hx', hxx ▸ (hh _).mp hxh, hxx ▸ hm ▸ hxm⟩, ih x (old x hx hxm) x' hx' hxx.symm⟩
    · rintro x' ⟨hx', hxh, hxm⟩
      obtain ⟨x, hx, hxx, _⟩ := hI.known _ hed _ ((hh _).mpr hxh)
      have hne : x.msg.id ≠ m.id := by rw [hxx]; rw [← hm] at hxm; exact hxm
      exact ⟨x, ⟨hx, hxx ▸ (hh _).mpr hxh, hne⟩, (ih x (old x hx hne) x' hx' hxx).symm⟩

/-! ## The messages of two nodes form a `History` -/

section Join
variable {G : Graph} {D : Chain → Nat} {d d' : DagState}

/-- The entry for an id, from whichever node has it. -/
noncomputable def pick (d d' : DagState) (id : Nat) : Entry :=
  open Classical in
  if h : ∃ e, e ∈ d ∧ e.msg.id = id then h.choose
  else if h : ∃ e, e ∈ d' ∧ e.msg.id = id then h.choose
  else ⟨⟨0, 0, none, []⟩, ⟨[], ⟨0, 0⟩, [], ⟨false, false⟩, ⟨0, 0⟩⟩⟩

theorem pick_sim (h : Built G D d) (h' : Built G D d') (hc : Consistent d d') {e : Entry}
    (he : e ∈ d ∨ e ∈ d') : Sim (pick d d' e.msg.id) e := by
  unfold pick
  split
  · rename_i hx
    obtain ⟨h1, h2⟩ := hx.choose_spec
    rcases he with he | he
    · rw [h.inv.eq_of_id h1 he h2]; exact .refl e
    · exact h.sim h' hc _ h1 e he h2
  · rename_i hn
    have he := he.resolve_left fun he => hn ⟨e, he, rfl⟩
    split
    · rename_i hx
      obtain ⟨h1, h2⟩ := hx.choose_spec
      rw [h'.inv.eq_of_id h1 he h2]; exact .refl e
    · rename_i hn'; exact absurd ⟨e, he, rfl⟩ hn'

/-- Any known id can be examined inside one node's state. -/
theorem locate (h : Built G D d) (h' : Built G D d') (hc : Consistent d d') {m : Nat}
    (hm : ∃ e, (e ∈ d ∨ e ∈ d') ∧ e.msg.id = m) :
    ∃ (dd : DagState) (e : Entry), Inv G D dd ∧ e ∈ dd ∧ e.msg.id = m ∧ Sim (pick d d' m) e ∧
      ∀ x ∈ dd, (x ∈ d ∨ x ∈ d') ∧ Sim (pick d d' x.msg.id) x := by
  obtain ⟨e, he, rfl⟩ := hm
  rcases he with he | he
  · exact ⟨d, e, h.inv, he, rfl, pick_sim h h' hc (.inl he), fun x hx =>
      ⟨.inl hx, pick_sim h h' hc (.inl hx)⟩⟩
  · exact ⟨d', e, h'.inv, he, rfl, pick_sim h h' hc (.inr he), fun x hx =>
      ⟨.inr hx, pick_sim h h' hc (.inr hx)⟩⟩

noncomputable def history (h : Built G D d) (h' : Built G D d') (hc : Consistent d d') :
    History G where
  W m := ∃ e, (e ∈ d ∨ e ∈ d') ∧ e.msg.id = m
  past x m := x ∈ (pick d d' m).info.history ∧ x ≠ m
  signer m := (pick d d' m).msg.signer
  vote m := (pick d d' m).isVote = true
  bal m := (pick d d' m).info.ballot
  caught m := (pick d d' m).info.caught.contains
  fresh c m := (pick d d' m).info.fresh.get c = true
  depth c m := (pick d d' m).info.depth.get c
  closed := by
    rintro x m hm ⟨hx, _⟩
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    obtain ⟨y, hy, hyx, _⟩ := hI.known e he x ((hs.history x).mp hx)
    exact ⟨y, (hall y hy).1, hyx⟩
  trans := by
    rintro x y m hm ⟨hy, hym⟩ ⟨hx, hxy⟩
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    have hy := (hs.history y).mp hy
    obtain ⟨w, hw, rfl, ht⟩ := hI.known e he y hy
    have hxw := ((hall w hw).2.history x).mp hx
    refine ⟨(hs.history x).mpr (ht x hxw), ?_⟩
    rintro rfl
    -- `w` and `e` would each be in the other's history.
    have := hI.topo
    clear hs ht hx hxy hall hm
    have key : ∀ {l : List Entry}, l.Pairwise (fun a b => b.msg.id ∉ a.info.history) → w ∈ l →
        e ∈ l → w = e ∨ e.msg.id ∉ w.info.history ∨ w.msg.id ∉ e.info.history := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.pairwise_cons] at hl
        intro h1 h2
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact .inl rfl
        · exact .inr (.inl (hl.1 e h2))
        · exact .inr (.inr (hl.1 w h1))
        · exact ih hl.2 h1 h2
    rcases key this hw he with h | h | h
    · exact hym (by rw [h])
    · exact h hxw
    · exact h hy
  irrefl := fun _ hp => hp.2 rfl
  mono := by
    rintro x m hm ⟨hx, hxm⟩
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    have hx := (hs.history x).mp hx
    obtain ⟨y, hy, rfl, _⟩ := hI.known e he x hx
    rw [hs.ballot, (hall y hy).2.ballot]
    exact (hI.spec e he).ballot_max y ⟨hy, hx, hxm⟩
  vote_ballot := by
    intro m hm hv
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    obtain ⟨y, ⟨hy, hyh, hne⟩, hb⟩ := (hI.spec e he).vote_ballot (hs.isVote ▸ hv)
    exact ⟨y.msg.id, ⟨(hs.history _).mpr hyh, hne⟩, by rw [(hall y hy).2.ballot, hs.ballot, hb]⟩
  caught_iff := by
    intro m i hm
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    simp only [List.contains_iff_mem]
    rw [hs.caught, (hI.spec e he).caught]
    constructor
    · rintro ⟨x, y, ⟨hx, hxh, hxe⟩, ⟨hy, hyh, hye⟩, vx, vy, sx, sy, hne, h1, h2⟩
      have ex := (hall x hx).2
      have ey := (hall y hy).2
      refine ⟨x.msg.id, y.msg.id, ⟨(hs.history _).mpr hxh, hxe⟩, ⟨(hs.history _).mpr hyh, hye⟩,
        ex.isVote ▸ vx, ey.isVote ▸ vy, (congrArg Msg.signer ex.msg).trans sx,
        (congrArg Msg.signer ey.msg).trans sy, hne,
        fun h => h1 ((ey.history _).mp h.1), fun h => h2 ((ex.history _).mp h.1)⟩
    · rintro ⟨x, y, ⟨hx, hxe⟩, ⟨hy, hye⟩, vx, vy, sx, sy, hne, h1, h2⟩
      have hx := (hs.history _).mp hx
      have hy := (hs.history _).mp hy
      obtain ⟨x', hx', rfl, _⟩ := hI.known e he x hx
      obtain ⟨y', hy', rfl, _⟩ := hI.known e he y hy
      have ex := (hall x' hx').2
      have ey := (hall y' hy').2
      exact ⟨x', y', ⟨hx', hx, hxe⟩, ⟨hy', hy, hye⟩, ex.isVote ▸ vx, ey.isVote ▸ vy, ex.msg ▸ sx,
        ey.msg ▸ sy, hne, fun h => h1 ⟨(ey.history _).mpr h, hne⟩,
        fun h => h2 ⟨(ex.history _).mpr h, hne.symm⟩⟩
  fresh_vote := by
    intro c m hm hf
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    rw [hs.fresh] at hf
    exact hs.isVote ▸ (((hI.spec e he).fresh c).mp hf).1
  fresh_first := by
    rintro c m x y hm hf ⟨hx, hxm⟩ ⟨hy, hym⟩ hxb hyb
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    rw [hs.fresh] at hf
    obtain ⟨-, ⟨u, -, -, huniq⟩, -⟩ := ((hI.spec e he).fresh c).mp hf
    have hx := (hs.history _).mp hx
    have hy := (hs.history _).mp hy
    obtain ⟨x', hx', rfl, _⟩ := hI.known e he x hx
    obtain ⟨y', hy', rfl, _⟩ := hI.known e he y hy
    rw [(hall x' hx').2.ballot, hs.ballot] at hxb
    rw [(hall y' hy').2.ballot, hs.ballot] at hyb
    exact (huniq x' ⟨hx', hx, hxm⟩ hxb).trans (huniq y' ⟨hy', hy, hym⟩ hyb).symm
  fresh_binding := by
    rintro c m z k hm hf ⟨hz, hzm⟩ hd hcon
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    rw [hs.fresh] at hf
    obtain ⟨-, -, hbind⟩ := ((hI.spec e he).fresh c).mp hf
    have hz := (hs.history _).mp hz
    obtain ⟨z', hz', rfl, _⟩ := hI.known e he z hz
    have hcc := contains_congr hs.caught
    have ez := (hall z' hz').2
    rw [ez.depth] at hd
    rw [hcc] at hcon
    have hzP : Past dd e z' := ⟨hz', hz, hzm⟩
    obtain ⟨y, ⟨hy, hyh, hye⟩, ⟨k', hk', hcon'⟩, hmax, hval⟩ := hbind ⟨z', hzP, k, hd, hcon⟩
    have ey := (hall y hy).2
    refine ⟨y.msg.id, k', ⟨(hs.history _).mpr hyh, hye⟩, ?_, ?_, ?_, ?_⟩
    · rw [ey.depth]; exact hk'
    · rw [hcc]; exact hcon'
    · rw [ez.ballot, ey.ballot]; exact hmax z' hzP ⟨k, hd, hcon⟩
    · rw [ey.ballot, hs.ballot]; exact hval
  depth_vote := by
    intro c m hm hd
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    rw [hs.depth] at hd
    exact hs.isVote ▸ (((hI.spec e he).depth c 1 (Nat.le_refl 1)).mp hd).1
  depth_one := by
    intro c m hm hd
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    rw [hs.depth] at hd
    obtain ⟨-, -, hj⟩ := ((hI.spec e he).depth c 1 (Nat.le_refl 1)).mp hd
    obtain ⟨s, hs', hsi⟩ := hj 1 (Nat.le_refl 1) (Nat.le_refl 1)
    refine ⟨s, by rw [hs.ballot]; exact hs', fun i hi => ?_⟩
    obtain ⟨x, ⟨hx, hxh, hxe⟩, sx, bx, cx⟩ := (hsi i).mp hi
    have ex := (hall x hx).2
    refine ⟨x.msg.id, ⟨(hs.history _).mpr hxh, hxe⟩, (congrArg Msg.signer ex.msg).trans sx, ?_, ?_⟩
    · rw [ex.ballot, hs.ballot]; exact bx
    · rw [ex.fresh]; simpa [counts] using cx
  depth_two := by
    intro c m hm hd
    obtain ⟨dd, e, hI, he, rfl, hs, hall⟩ := locate h h' hc hm
    rw [hs.depth] at hd
    obtain ⟨-, -, hj⟩ := ((hI.spec e he).depth c 2 (by omega)).mp hd
    obtain ⟨s, hs', hsi⟩ := hj 2 (by omega) (Nat.le_refl 2)
    refine ⟨s, by rw [hs.ballot]; exact hs', fun i hi => ?_⟩
    obtain ⟨x, ⟨hx, hxh, hxe⟩, sx, bx, cx⟩ := (hsi i).mp hi
    have ex := (hall x hx).2
    refine ⟨x.msg.id, ⟨(hs.history _).mpr hxh, hxe⟩, (congrArg Msg.signer ex.msg).trans sx, ?_, ?_⟩
    · rw [ex.ballot, hs.ballot]; exact bx
    · rw [ex.depth]; simpa [counts] using cx

end Join

/-! ## Decisions of a node -/

/-- A quorum of `c` in `d` reached depth `D c` in ballot `b`. -/
def Decision (G : Graph) (D : Chain → Nat) (c : Chain) (d : DagState) (b : Ballot) : Prop :=
  ∃ s : Validators, G.isQuorum c b.value s = true ∧ ∀ i, s i = true →
    ∃ x ∈ d, x.msg.signer = i ∧ x.info.ballot = b ∧ D c ≤ x.info.depth.get c

theorem run_spec (G : Graph) (D : Chain → Nat) (ms : List Msg) :
    Built G D (run G D ms).dag ∧ (∀ e ∈ (run G D ms).dag, e.msg ∈ ms) ∧
      ∀ c b, (run G D ms).decided.get c = some b → Decision G D c (run G D ms).dag b := by
  rcases List.eq_nil_or_concat ms with rfl | ⟨ms', m, rfl⟩
  · refine ⟨.nil, by simp [run, Node.empty], fun c b h => ?_⟩
    cases c <;> simp [run, Node.empty, Both.get] at h
  · have ih := run_spec G D ms'
    have step : run G D (ms' ++ [m]) = (run G D ms').insert G D m := by
      simp [run, List.foldl_append]
    rw [List.concat_eq_append, step]
    generalize run G D ms' = n at ih
    obtain ⟨hb, hm, hdec⟩ := ih
    have hm' : ∀ e ∈ n.dag, e.msg ∈ ms' ++ [m] := fun e he => by simp [hm e he]
    unfold Node.insert
    split
    · exact ⟨hb, hm', hdec⟩
    rename_i hnew
    have hnew : ∀ e ∈ n.dag, e.msg.id ≠ m.id := by simpa using hnew
    split
    · exact ⟨hb, hm', hdec⟩
    rename_i info he
    refine ⟨hb.snoc hnew he, ?_, ?_⟩
    · intro e hed
      rcases List.mem_append.mp hed with h | h
      · exact hm' e h
      · simp only [List.mem_singleton] at h; subst h; simp
    · intro c b hc
      simp only [Both.get_of, decideFor] at hc
      split at hc
      · obtain ⟨s, hs, hsi⟩ := hdec c b hc
        refine ⟨s, hs, fun i hi => ?_⟩
        obtain ⟨x, hx, rest⟩ := hsi i hi
        exact ⟨x, by simp [hx], rest⟩
      split at hc
      · rename_i hq
        simp only [Option.some.injEq] at hc
        subst hc
        refine ⟨_, hq, fun i hi => ?_⟩
        obtain ⟨x, hx, sx⟩ := signersOf_iff.mp hi
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
        exact ⟨x, hx.1, sx, hx.2.1, hx.2.2⟩
      · simp at hc
termination_by ms.length
decreasing_by simp_all

/-- Validators outside `F` are honest across both nodes' messages: of two votes they signed, one
always references the other. Nothing is assumed about validators in `F`, or about proposals. -/
def Honest (F : Validators) (d d' : DagState) : Prop :=
  ∀ x y, (x ∈ d ∨ x ∈ d') → (y ∈ d ∨ y ∈ d') → x.isVote = true → y.isVote = true →
    x.msg.signer = y.msg.signer → F x.msg.signer = false →
    x.msg.id = y.msg.id ∨ x.msg.id ∈ y.info.history ∨ y.msg.id ∈ x.info.history

/-- Digests identify messages: among everything received, equal ids mean equal messages. -/
def CollisionFree (ms ms' : List Msg) : Prop :=
  ∀ m ∈ ms, ∀ m' ∈ ms', m.id = m'.id → m = m'

section Main
variable {G : Graph} {ms ms' : List Msg} {F : Validators}

theorem prepare (hids : CollisionFree ms ms')
    (hF : Honest F (run G G.maxDepth ms).dag (run G G.maxDepth ms').dag) :
    ∃ H : History G, H.Honest F ∧
      (∀ c b, (run G G.maxDepth ms).decided.get c = some b → H.Decides c b) ∧
      (∀ c b, (run G G.maxDepth ms').decided.get c = some b → H.Decides c b) := by
  obtain ⟨h, hm, hd⟩ := run_spec G G.maxDepth ms
  obtain ⟨h', hm', hd'⟩ := run_spec G G.maxDepth ms'
  have hc : Consistent (run G G.maxDepth ms).dag (run G G.maxDepth ms').dag :=
    fun e he e' he' => hids _ (hm e he) _ (hm' e' he')
  refine ⟨history h h' hc, ?_, ?_, ?_⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ vx vy hxy hf
    have ex := pick_sim h h' hc hx
    have ey := pick_sim h h' hc hy
    simp only [history] at vx vy hxy hf
    rw [ex.isVote] at vx
    rw [ey.isVote] at vy
    rw [ex.msg] at hxy hf
    rw [ey.msg] at hxy
    by_cases hid : x.msg.id = y.msg.id
    · exact .inl hid
    · rcases hF x y hx hy vx vy hxy hf with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨(ey.history _).mpr h, hid⟩)
      · exact .inr (.inr ⟨(ex.history _).mpr h, fun e => hid e.symm⟩)
  · intro c b hcb
    obtain ⟨s, hs, hsi⟩ := hd c b hcb
    refine ⟨s, hs, fun i hi => ?_⟩
    obtain ⟨x, hx, sx, bx, dx⟩ := hsi i hi
    have ex := pick_sim h h' hc (.inl hx)
    exact ⟨x.msg.id, ⟨x, .inl hx, rfl⟩, (congrArg Msg.signer ex.msg).trans sx, ex.ballot.trans bx, by
      simp only [history]; rw [ex.depth]; exact dx⟩
  · intro c b hcb
    obtain ⟨s, hs, hsi⟩ := hd' c b hcb
    refine ⟨s, hs, fun i hi => ?_⟩
    obtain ⟨x, hx, sx, bx, dx⟩ := hsi i hi
    have ex := pick_sim h h' hc (.inr hx)
    exact ⟨x.msg.id, ⟨x, .inr hx, rfl⟩, (congrArg Msg.signer ex.msg).trans sx, ex.ballot.trans bx, by
      simp only [history]; rw [ex.depth]; exact dx⟩

/-- **A chain never contradicts itself.** Suppose at most `f` of chain `c`'s validators are in
`F`. Then any two nodes that have a decision for `c` have the same value. The partner's
validators can all be faulty. -/
theorem self_agreement (hG : G.Valid) (hids : CollisionFree ms ms')
    (hF : Honest F (run G G.maxDepth ms).dag (run G G.maxDepth ms').dag)
    {c : Chain} (hf : G.common (G.mem c) F ≤ G.faults c) {b b' : Ballot}
    (h : (run G G.maxDepth ms).decided.get c = some b)
    (h' : (run G G.maxDepth ms').decided.get c = some b') : b.value = b'.value := by
  obtain ⟨H, hon, hd, hd'⟩ := prepare hids hF
  exact H.self_agreement hG hon (by simpa [Graph.within] using hf) (hd c b h) (hd' c b' h')

/-- **Merged blocks are atomic.** Suppose each chain is within its fault limit and at most
`cross_faults` shared validators are in `F`. Then a decision for chain A and a decision for chain
B, at any two nodes, have the same value. -/
theorem cross_agreement (hG : G.Valid) (hids : CollisionFree ms ms')
    (hF : Honest F (run G G.maxDepth ms).dag (run G G.maxDepth ms').dag)
    (hfa : G.common (G.mem .A) F ≤ G.faults .A) (hfb : G.common (G.mem .B) F ≤ G.faults .B)
    (hfs : G.common G.shared F ≤ G.crossFaults) {b b' : Ballot}
    (h : (run G G.maxDepth ms).decided.get .A = some b)
    (h' : (run G G.maxDepth ms').decided.get .B = some b') : b.value = b'.value := by
  obtain ⟨H, hon, hd, hd'⟩ := prepare hids hF
  refine H.cross_agreement hG hon ?_ (hd .A b h) (hd' .B b' h')
  simp [Graph.connected, Graph.within, hfa, hfb, hfs]

end Main
end HPaxos
