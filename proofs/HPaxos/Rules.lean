import HPaxos.Dag

/-!
# The algorithm obeys the vote rules

`Spec` says what the information computed for a message means, without reference to insertion
order. Every entry of every reachable `DagState` satisfies it.
-/

namespace HPaxos

/-! ## Helper functions -/

theorem maxBallot_spec (l : List Ballot) :
    match maxBallot l with
    | none => l = []
    | some b => b ∈ l ∧ ∀ x ∈ l, x ≤ b := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
  · rfl
  · have ih := maxBallot_spec l'
    have step : maxBallot (l' ++ [b]) = maxStep (maxBallot l') b := by
      simp [maxBallot, List.foldl_append]
    rw [List.concat_eq_append, step]
    revert ih
    generalize maxBallot l' = r
    intro ih
    cases r with
    | none => simp only at ih; subst ih; simp [maxStep, Ballot.le_refl]
    | some a =>
      simp only [maxStep] at ih ⊢
      by_cases hab : a.lt b = true
      · simp only [hab, ite_true]
        refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact Ballot.le_trans (ih.2 x hx) (.inl hab)
        · simp at hx; exact .inr hx
      · simp only [hab]
        refine ⟨by simp [ih.1], fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · simp at hx; subst hx
          exact (Ballot.lt_or_ge a x).resolve_left hab
termination_by l.length
decreasing_by simp_all

theorem signersOf_iff {l : List Entry} {i : Nat} :
    signersOf l i = true ↔ ∃ x ∈ l, x.msg.signer = i := by
  simp [signersOf]

theorem takeWhile_all {l : List Nat} {p : Nat → Bool} (h : ∀ x ∈ l, p x = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a, ih fun x hx => h x (by simp [hx])]

theorem takeWhile_range (p : Nat → Bool) (D : Nat) (k : Nat) (hk : 1 ≤ k) :
    k ≤ ((((List.range D).map (· + 1)).takeWhile p).getLast?).getD 0 ↔
      k ≤ D ∧ ∀ j, 1 ≤ j → j ≤ k → p j = true := by
  induction D with
  | zero => simp; omega
  | succ D ih =>
    rw [List.range_succ, List.map_append, List.takeWhile_append]
    have hl : (((List.range D).map (· + 1)).takeWhile p).length = ((List.range D).map (· + 1)).length
        ↔ ∀ j, 1 ≤ j → j ≤ D → p j = true := by
      constructor
      · intro h j h1 h2
        have := List.Sublist.eq_of_length (List.takeWhile_sublist p) h
        have hj : j ∈ ((List.range D).map (· + 1)).takeWhile p := by
          rw [this]; simp only [List.mem_map, List.mem_range]; exact ⟨j - 1, by omega, by omega⟩
        exact List.all_eq_true.mp (List.all_takeWhile) j hj
      · intro h
        rw [takeWhile_all]
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact h _ (by omega) (by omega)
    split
    · rename_i hc
      have hall := hl.mp hc
      by_cases hp : p (D + 1) = true
      · simp only [List.map_cons, List.map_nil, List.takeWhile_cons, hp, ite_true,
          List.takeWhile_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.getD_some]
        constructor
        · intro h; refine ⟨h, fun j h1 h2 => ?_⟩
          by_cases hj : j = D + 1
          · rw [hj]; exact hp
          · exact hall j h1 (by omega)
        · exact fun h => h.1
      · simp only [List.map_cons, List.map_nil, List.takeWhile_cons, hp]
        have hself : ((List.range D).map (· + 1)).takeWhile p = (List.range D).map (· + 1) :=
          List.Sublist.eq_of_length (List.takeWhile_sublist p) hc
        rw [hself] at ih
        simp only [Bool.false_eq_true, ite_false, List.append_nil]
        rw [ih]
        constructor
        · exact fun h => ⟨by omega, h.2⟩
        · intro h
          refine ⟨?_, h.2⟩
          by_cases hkD : k = D + 1
          · exact absurd (h.2 (D + 1) (by omega) (by omega)) hp
          · omega
    · rename_i hc
      rw [ih]
      constructor
      · exact fun h => ⟨by omega, h.2⟩
      · intro h
        refine ⟨?_, h.2⟩
        by_cases hkD : k = D + 1
        · exact absurd (hl.mpr fun j h1 h2 => h.2 j h1 (by omega)) hc
        · omega

/-! ## Equivocation -/

/-- Two votes of `i`, neither of which references the other. -/
def Conflict (P : Entry → Prop) (i : Nat) : Prop :=
  ∃ x y, P x ∧ P y ∧ x.isVote = true ∧ y.isVote = true ∧ x.msg.signer = i ∧ y.msg.signer = i ∧
    x.msg.id ≠ y.msg.id ∧ x.msg.id ∉ y.info.history ∧ y.msg.id ∉ x.info.history

theorem caught_votes (l : List Entry) :
    (l.foldl caughtStep ([], [])).1 = (l.filter (·.isVote)).reverse := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', e, rfl⟩
  · rfl
  · have ih := caught_votes l'
    simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.filter_append, caughtStep]
    split
    · rename_i h; simp [ih, h]
    · rename_i h; simp [ih, h]
termination_by l.length
decreasing_by simp_all

/-- The linear scan in `Dag::caught`, which compares only consecutive votes, finds exactly the
validators with conflicting votes. It relies on references preceding the messages that use them. -/
theorem caughtIn_iff (l : List Entry)
    (topo : l.Pairwise fun a b => b.msg.id ∉ a.info.history)
    (uniq : l.Pairwise fun a b => a.msg.id ≠ b.msg.id)
    (trans : ∀ x ∈ l, ∀ y ∈ l, x.msg.id ∈ y.info.history → ∀ z ∈ x.info.history,
      z ∈ y.info.history)
    (i : Nat) : i ∈ caughtIn l ↔ Conflict (· ∈ l) i := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', e, rfl⟩
  · simp [caughtIn, Conflict]
  simp only [List.concat_eq_append] at *
  rw [List.pairwise_append] at topo uniq
  obtain ⟨topo', -, topoe⟩ := topo
  obtain ⟨uniq', -, uniqe⟩ := uniq
  have ih := caughtIn_iff l' topo' uniq'
    (fun x hx y hy => trans x (by simp [hx]) y (by simp [hy])) i
  have lift : Conflict (· ∈ l') i → Conflict (· ∈ l' ++ [e]) i := by
    rintro ⟨x, y, hx, hy, rest⟩
    exact ⟨x, y, by simp [hx], by simp [hy], rest⟩
  -- A conflict in the longer list is old, or pairs the new vote with an old one.
  have split_new : Conflict (· ∈ l' ++ [e]) i → Conflict (· ∈ l') i ∨ (e.isVote = true ∧
      e.msg.signer = i ∧ ∃ x ∈ l', x.isVote = true ∧ x.msg.signer = i ∧
        x.msg.id ∉ e.info.history) := by
    rintro ⟨x, y, hx, hy, vx, vy, sx, sy, hne, h1, h2⟩
    simp only [List.mem_append, List.mem_singleton] at hx hy
    rcases hx with hx | rfl <;> rcases hy with hy | rfl
    · exact .inl ⟨x, y, hx, hy, vx, vy, sx, sy, hne, h1, h2⟩
    · exact .inr ⟨vy, sy, x, hx, vx, sx, h1⟩
    · exact .inr ⟨vx, sx, y, hy, vy, sy, h2⟩
    · exact absurd rfl hne
  have step : caughtIn (l' ++ [e]) = (caughtStep (l'.foldl caughtStep ([], [])) e).2 := by
    simp [caughtIn, List.foldl_append]
  rw [step]
  change i ∈ (l'.foldl caughtStep ([], [])).2 ↔ _ at ih
  simp only [caughtStep, caught_votes]
  by_cases hv : e.isVote = true
  case neg =>
    simp only [hv]
    exact ih.trans ⟨lift, fun h => (split_new h).resolve_right fun h => hv h.1⟩
  simp only [hv, ite_true]
  cases hf : (l'.filter (·.isVote)).reverse.find? (fun p => p.msg.signer == e.msg.signer) with
  | none =>
    refine ih.trans ⟨lift, fun h => (split_new h).resolve_right ?_⟩
    rintro ⟨-, se, x, hx, vx, sx, -⟩
    have := List.find?_eq_none.mp hf x (by simp [hx, vx])
    simp [sx, se] at this
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hps := List.find?_some hf
    simp only [List.mem_reverse, List.mem_filter, beq_iff_eq] at hp hps
    by_cases hc : e.info.history.contains p.msg.id = true
    · simp only [hc, ite_true]
      refine ih.trans ⟨lift, fun h => (split_new h).elim id ?_⟩
      rintro ⟨-, se, x, hx, vx, sx, hxe⟩
      have hpe : p.msg.id ∈ e.info.history := by simpa using hc
      -- `p` is the newest vote of this signer, so `x` precedes it.
      obtain ⟨_, as, bs, hsplit, has⟩ := List.find?_eq_some_iff_append.mp hf
      have hx' : x ∈ as ++ p :: bs := hsplit ▸ by simp [hx, vx]
      simp only [List.mem_append, List.mem_cons] at hx'
      have hxas : x ∉ as := fun h => by have := has x h; simp [sx, se] at this
      rcases hx'.resolve_left hxas with rfl | hxb
      · exact absurd hpe hxe
      · have topoR : ((l'.filter (·.isVote)).reverse).Pairwise
            fun a b => a.msg.id ∉ b.info.history := by
          rw [List.pairwise_reverse]; exact topo'.filter _
        have uniqR : ((l'.filter (·.isVote)).reverse).Pairwise
            fun a b => b.msg.id ≠ a.msg.id := by
          rw [List.pairwise_reverse]; exact uniq'.filter _
        rw [hsplit, List.pairwise_append] at topoR uniqR
        have h1 := (List.pairwise_cons.mp topoR.2.1).1 x hxb
        have h2 := (List.pairwise_cons.mp uniqR.2.1).1 x hxb
        refine ⟨x, p, hx, hp.1, vx, hp.2, sx, hps.trans se, h2, fun hxp => ?_, h1⟩
        exact hxe (trans p (by simp [hp.1]) e (by simp) hpe _ hxp)
    · simp only [hc]
      have hpe : p.msg.id ∉ e.info.history := by simpa using hc
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨p, e, by simp [hp.1], by simp, hp.2, hv, hps, rfl, uniqe p hp.1 e (by simp),
            hpe, topoe p hp.1 e (by simp)⟩
        · exact lift h
      · intro h
        exact (split_new h).symm.imp (fun h => h.2.1.symm) id
termination_by l.length
decreasing_by simp_all

/-! ## Meaning of an entry -/

/-- `x` binds a first vote of chain `c` that knows `caught` to be faulty. -/
def Binds (G : Graph) (c : Chain) (caught : List Nat) (x : Entry) : Prop :=
  ∃ d, 1 ≤ x.info.depth.get d ∧ G.connected c d caught.contains = true

/-- What the information in `e` means, where `P` holds for the entries in its past. -/
structure Spec (G : Graph) (D : Chain → Nat) (P : Entry → Prop) (e : Entry) : Prop where
  vote_ballot : e.isVote = true → ∃ x, P x ∧ x.info.ballot = e.info.ballot
  ballot_max : ∀ x, P x → x.info.ballot ≤ e.info.ballot
  proposal : ∀ b, e.msg.body = some b → e.info.ballot = b
  caught : ∀ i, i ∈ e.info.caught ↔ Conflict P i
  fresh : ∀ c, e.info.fresh.get c = true ↔ e.isVote = true ∧
    (∃ u, P u ∧ u.info.ballot = e.info.ballot ∧
      ∀ u', P u' → u'.info.ballot = e.info.ballot → u'.msg.id = u.msg.id) ∧
    ((∃ z, P z ∧ Binds G c e.info.caught z) → ∃ z, P z ∧ Binds G c e.info.caught z ∧
      (∀ z', P z' → Binds G c e.info.caught z' → z'.info.ballot ≤ z.info.ballot) ∧
      z.info.ballot.value = e.info.ballot.value)
  depth : ∀ c k, 1 ≤ k → (k ≤ e.info.depth.get c ↔ e.isVote = true ∧ k ≤ D c ∧
    ∀ j, 1 ≤ j → j ≤ k → ∃ s : Validators, G.isQuorum c e.info.ballot.value s = true ∧
      ∀ i, s i = true ↔ ∃ x, P x ∧ x.msg.signer = i ∧ x.info.ballot = e.info.ballot ∧ counts c j x = true)

theorem depthIn_iff {G : Graph} {D : Chain → Nat} {c : Chain} {past : List Entry} {b : Ballot}
    {k : Nat} (hk : 1 ≤ k) :
    k ≤ depthIn G D c b.value (past.filter (·.info.ballot == b)) ↔ k ≤ D c ∧
      ∀ j, 1 ≤ j → j ≤ k → ∃ s : Validators, G.isQuorum c b.value s = true ∧ ∀ i, s i = true ↔
        ∃ x, x ∈ past ∧ x.msg.signer = i ∧ x.info.ballot = b ∧ counts c j x = true := by
  rw [depthIn, takeWhile_range _ _ _ hk]
  have h : ∀ j i, signersOf ((past.filter (·.info.ballot == b)).filter (counts c j)) i = true ↔
      ∃ x, x ∈ past ∧ x.msg.signer = i ∧ x.info.ballot = b ∧ counts c j x = true := by
    intro j i
    simp only [signersOf_iff, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨x, ⟨⟨a, b⟩, c⟩, d⟩; exact ⟨x, a, d, b, c⟩
    · rintro ⟨x, a, d, b, c⟩; exact ⟨x, ⟨⟨a, b⟩, c⟩, d⟩
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  refine imp_congr Iff.rfl (imp_congr Iff.rfl ⟨fun hq => ⟨_, hq, h j⟩, ?_⟩)
  rintro ⟨s, hs, hsi⟩
  have : s = signersOf ((past.filter (·.info.ballot == b)).filter (counts c j)) := by
    funext i
    rw [Bool.eq_iff_iff, hsi, h]
  exact this ▸ hs

theorem isFresh_iff {G : Graph} {c : Chain} {b : Ballot} {caught : List Nat} {past : List Entry} :
    isFresh G c b caught past = true ↔ ((∃ z, z ∈ past ∧ Binds G c caught z) →
      ∃ z, z ∈ past ∧ Binds G c caught z ∧
        (∀ z', z' ∈ past → Binds G c caught z' → z'.info.ballot ≤ z.info.ballot) ∧
        z.info.ballot.value = b.value) := by
  have hq : ∀ x : Entry, ((x.attests .A && G.connected c .A caught.contains)
      || (x.attests .B && G.connected c .B caught.contains)) = true ↔ Binds G c caught x := by
    intro x
    simp only [Bool.or_eq_true, Bool.and_eq_true, Entry.attests, decide_eq_true_eq, Binds]
    constructor
    · rintro (h | h)
      · exact ⟨.A, h⟩
      · exact ⟨.B, h⟩
    · rintro ⟨d, h⟩; cases d
      · exact .inl h
      · exact .inr h
  have hs := maxBallot_spec ((past.filter fun x =>
    (x.attests .A && G.connected c .A caught.contains)
      || (x.attests .B && G.connected c .B caught.contains)).map (·.info.ballot))
  simp only [isFresh, binding]
  split at hs <;> rename_i heq
  · simp only [heq, true_iff]
    rintro ⟨z, hz, hb⟩
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hs
    exact absurd ((hq z).mpr hb) (hs z hz)
  · rename_i best
    simp only [heq, beq_iff_eq]
    obtain ⟨hm, hmax⟩ := hs
    simp only [List.mem_map, List.mem_filter] at hm hmax
    obtain ⟨z, ⟨hz, hzq⟩, rfl⟩ := hm
    have hmax' : ∀ z', z' ∈ past → Binds G c caught z' → z'.info.ballot ≤ z.info.ballot :=
      fun z' h1 h2 => hmax _ ⟨z', ⟨h1, (hq z').mpr h2⟩, rfl⟩
    constructor
    · exact fun h _ => ⟨z, hz, (hq z).mp hzq, hmax', h⟩
    · intro h
      obtain ⟨y, hy, hyb, hymax, hyv⟩ := h ⟨z, hz, (hq z).mp hzq⟩
      rw [Ballot.le_antisymm (hymax z hz ((hq z).mp hzq)) (hmax' y hy hyb)]
      exact hyv

/-! ## Reachable states -/

/-- States produced by inserting messages one at a time. -/
inductive Built (G : Graph) (D : Chain → Nat) : DagState → Prop
  | nil : Built G D []
  | snoc {d m info} : Built G D d → (∀ e ∈ d, e.msg.id ≠ m.id) → evaluate G D d m = some info →
      Built G D (d ++ [⟨m, info⟩])

/-- Entries of `d` strictly in the past of `e`. -/
def Past (d : DagState) (e x : Entry) : Prop :=
  x ∈ d ∧ x.msg.id ∈ e.info.history ∧ x.msg.id ≠ e.msg.id

structure Inv (G : Graph) (D : Chain → Nat) (d : DagState) : Prop where
  uniq : d.Pairwise fun a b => a.msg.id ≠ b.msg.id
  topo : d.Pairwise fun a b => b.msg.id ∉ a.info.history
  refl : ∀ e ∈ d, e.msg.id ∈ e.info.history
  known : ∀ e ∈ d, ∀ x ∈ e.info.history, ∃ y ∈ d, y.msg.id = x ∧
    ∀ z ∈ y.info.history, z ∈ e.info.history
  refs : ∀ e ∈ d, ∀ r ∈ e.msg.refs, ∃ y ∈ d, y.msg.id = r
  history : ∀ e ∈ d, ∀ x, x ∈ e.info.history ↔ x = e.msg.id ∨
    ∃ r ∈ d, r.msg.id ∈ e.msg.refs ∧ x ∈ r.info.history
  spec : ∀ e ∈ d, Spec G D (Past d e) e

theorem Inv.eq_of_id {G D d} (h : Inv G D d) {x y : Entry} (hx : x ∈ d) (hy : y ∈ d)
    (hid : x.msg.id = y.msg.id) : x = y := by
  have := h.uniq
  clear h
  induction d with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at this
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hid (this.1 y hy)
    · exact absurd hid.symm (this.1 x hx)
    · exact ih hx hy this.2

theorem Inv.trans {G D d} (h : Inv G D d) {x y : Entry} (hx : x ∈ d) (hy : y ∈ d)
    (hxy : x.msg.id ∈ y.info.history) : ∀ z ∈ x.info.history, z ∈ y.info.history := by
  obtain ⟨x', hx', hid, ht⟩ := h.known y hy _ hxy
  rwa [h.eq_of_id hx' hx hid] at ht

theorem mem_pastOf {d : DagState} {refs : List Nat} {x : Entry} :
    x ∈ pastOf d refs ↔ x ∈ d ∧ ∃ r ∈ d, r.msg.id ∈ refs ∧ x.msg.id ∈ r.info.history := by
  simp [pastOf]

theorem evaluate_spec {G : Graph} {D : Chain → Nat} {d : DagState} {m : Msg} {info : Info}
    (h : Inv G D d) (he : evaluate G D d m = some info) :
    (∀ r ∈ m.refs, ∃ y ∈ d, y.msg.id = r) ∧
    info.history = (pastOf d m.refs).map (·.msg.id) ++ [m.id] ∧
    Spec G D (· ∈ pastOf d m.refs) ⟨m, info⟩ := by
  have sub : (pastOf d m.refs).Sublist d := List.filter_sublist
  have hcaught := caughtIn_iff (pastOf d m.refs) (h.topo.sublist sub) (h.uniq.sublist sub)
    (fun x hx y hy => h.trans (sub.subset hx) (sub.subset hy))
  have hmax := maxBallot_spec ((pastOf d m.refs).map (·.info.ballot))
  unfold evaluate at he
  split at he
  · simp at he
  split at he
  · simp at he
  split at he
  · simp at he
  rename_i _ _ hrefs
  have hrefs : ∀ r ∈ m.refs, ∃ y ∈ d, y.msg.id = r := by simpa using hrefs
  refine ⟨hrefs, ?_⟩
  dsimp only at he
  split at he
  · -- Proposal
    rename_i ballot hbody
    split at he
    · simp at he
    rename_i hhigh
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨rfl, ?_, ?_, ?_, hcaught, ?_, ?_⟩
    · intro hv; simp [Entry.isVote, hbody] at hv
    · intro x hx
      split at hmax <;> rename_i heq
      · simp only [List.map_eq_nil_iff] at hmax; rw [hmax] at hx; simp at hx
      · rename_i best
        simp only [heq, Option.any_some, Bool.not_eq_true', Bool.not_eq_false] at hhigh
        exact Ballot.le_trans (hmax.2 _ (List.mem_map_of_mem hx)) (.inl hhigh)
    · intro b hb; simp only [hbody, Option.some.injEq] at hb; exact hb
    · intro c; cases c <;> simp [Both.get, Entry.isVote, hbody]
    · intro c k hk; cases c <;> simp [Both.get, Entry.isVote, hbody] <;> omega
  · -- Vote
    rename_i hbody
    have hv : ∀ i, (Entry.mk m i).isVote = true := fun i => by simp [Entry.isVote, hbody]
    split at he
    · simp at he
    rename_i ballot hhigh
    split at he
    · simp at he
    simp only [Option.some.injEq] at he
    subst he
    simp only [hhigh] at hmax
    obtain ⟨hin, hmax⟩ := hmax
    simp only [List.mem_map] at hin
    refine ⟨rfl, ?_, ?_, ?_, hcaught, ?_, ?_⟩
    · intro _; obtain ⟨x, hx, hb⟩ := hin; exact ⟨x, hx, hb⟩
    · exact fun x hx => hmax _ (List.mem_map_of_mem hx)
    · intro b hb; simp [hbody] at hb
    · intro c
      simp only [Both.get_of, Bool.and_eq_true, isFresh_iff, hv, true_and]
      refine and_congr ?_ Iff.rfl
      rw [beq_iff_eq, List.length_eq_one_iff]
      constructor
      · rintro ⟨u, hu⟩
        have hmem : ∀ v, v ∈ (pastOf d m.refs).filter (·.info.ballot == ballot) ↔ v = u := by
          simp [hu]
        simp only [List.mem_filter, beq_iff_eq] at hmem
        have := (hmem u).mpr rfl
        exact ⟨u, this.1, this.2, fun u' h1 h2 => by rw [(hmem u').mp ⟨h1, h2⟩]⟩
      · rintro ⟨u, hu, hub, huniq⟩
        refine ⟨u, ?_⟩
        have hmem : ∀ v ∈ (pastOf d m.refs).filter (·.info.ballot == ballot), v = u := by
          intro v hv
          simp only [List.mem_filter, beq_iff_eq] at hv
          exact h.eq_of_id (sub.subset hv.1) (sub.subset hu) (huniq v hv.1 hv.2)
        have hu' : u ∈ (pastOf d m.refs).filter (·.info.ballot == ballot) := by simp [hu, hub]
        have hnd := (h.uniq.sublist sub).filter (·.info.ballot == ballot)
        revert hmem hu' hnd
        generalize (pastOf d m.refs).filter (·.info.ballot == ballot) = l
        intro hmem hu' hnd
        match l with
        | [] => simp at hu'
        | [v] => rw [hmem v (by simp)]
        | v :: w :: l =>
          rw [List.pairwise_cons] at hnd
          exact absurd (by rw [hmem v (by simp), hmem w (by simp)]) (hnd.1 w (by simp))
    · intro c k hk
      simp only [Both.get_of, hv, true_and]
      exact depthIn_iff hk

theorem Spec.congr {G : Graph} {D : Chain → Nat} {P Q : Entry → Prop} {e : Entry}
    (h : Spec G D P e) (hPQ : ∀ x, P x ↔ Q x) : Spec G D Q e := by
  have : P = Q := funext fun x => propext (hPQ x)
  exact this ▸ h

theorem Built.inv {G : Graph} {D : Chain → Nat} {d : DagState} (h : Built G D d) :
    Inv G D d := by
  induction h with
  | nil => constructor <;> simp
  | @snoc d m info _ hnew he ih =>
    obtain ⟨hrefs, hhist, hspec⟩ := evaluate_spec ih he
    have hidsub : ∀ e ∈ d, ∀ x ∈ e.info.history, x ≠ m.id := by
      intro e hed x hx hxm
      obtain ⟨y, hy, hyx, _⟩ := ih.known e hed x hx
      exact hnew y hy (hyx.trans hxm)
    have hmem : ∀ x, x ∈ info.history ↔ x = m.id ∨
        ∃ r ∈ d, r.msg.id ∈ m.refs ∧ x ∈ r.info.history := by
      intro x
      simp only [hhist, List.mem_append, List.mem_map, List.mem_singleton, mem_pastOf]
      constructor
      · rintro (⟨y, ⟨_, r, hr, h1, h2⟩, rfl⟩ | rfl)
        · exact .inr ⟨r, hr, h1, h2⟩
        · exact .inl rfl
      · rintro (rfl | ⟨r, hr, h1, h2⟩)
        · exact .inr rfl
        · obtain ⟨y, hy, rfl, _⟩ := ih.known r hr x h2
          exact .inl ⟨y, ⟨hy, r, hr, h1, h2⟩, rfl⟩
    have hold : ∀ {p : Entry → Prop}, (∀ e ∈ d, p e) → p ⟨m, info⟩ → ∀ e ∈ d ++ [⟨m, info⟩], p e := by
      intro p h1 h2 e he
      rcases List.mem_append.mp he with he | he
      · exact h1 e he
      · simp only [List.mem_singleton] at he; exact he ▸ h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨ih.uniq, by simp, fun a ha b hb => by simp at hb; subst hb; exact hnew a ha⟩
    · rw [List.pairwise_append]
      exact ⟨ih.topo, by simp, fun a ha b hb => by
        simp at hb; subst hb; exact fun hx => hidsub a ha _ hx rfl⟩
    · exact hold ih.refl ((hmem _).mpr (.inl rfl))
    · refine hold (fun e hed x hx => ?_) (fun x hx => ?_)
      · obtain ⟨y, hy, rest⟩ := ih.known e hed x hx
        exact ⟨y, by simp [hy], rest⟩
      · rcases (hmem x).mp hx with rfl | ⟨r, hr, h1, h2⟩
        · exact ⟨⟨m, info⟩, by simp, rfl, fun z hz => hz⟩
        · obtain ⟨y, hy, hyx, ht⟩ := ih.known r hr x h2
          exact ⟨y, by simp [hy], hyx, fun z hz => (hmem z).mpr (.inr ⟨r, hr, h1, ht z hz⟩)⟩
    · refine hold (fun e hed r hr => ?_) (fun r hr => ?_)
      · obtain ⟨y, hy, rest⟩ := ih.refs e hed r hr; exact ⟨y, by simp [hy], rest⟩
      · obtain ⟨y, hy, rest⟩ := hrefs r hr; exact ⟨y, by simp [hy], rest⟩
    · refine hold (fun e hed x => ?_) (fun x => ?_)
      · rw [ih.history e hed x]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨r, hr, rest⟩; exact ⟨r, by simp [hr], rest⟩
        · rintro ⟨r, hr, h1, h2⟩
          obtain ⟨y, hy, hyr⟩ := ih.refs e hed _ h1
          rcases List.mem_append.mp hr with hr | hr
          · exact ⟨r, hr, h1, h2⟩
          · simp only [List.mem_singleton] at hr; subst hr
            exact absurd hyr (hnew y hy)
      · refine (hmem x).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, hr, rest⟩; exact ⟨r, by simp [hr], rest⟩
        · rintro ⟨r, hr, h1, h2⟩
          obtain ⟨y, hy, hyr⟩ := hrefs _ h1
          rcases List.mem_append.mp hr with hr | hr
          · exact ⟨r, hr, h1, h2⟩
          · simp only [List.mem_singleton] at hr; subst hr
            exact absurd hyr (hnew y hy)
    · refine hold (fun e hed => (ih.spec e hed).congr fun x => ?_) (hspec.congr fun x => ?_)
      · refine and_congr_left fun hx => ⟨fun h => by simp [h], fun h => ?_⟩
        rcases List.mem_append.mp h with h | h
        · exact h
        · simp only [List.mem_singleton] at h; subst h
          exact absurd rfl (hidsub e hed _ hx.1)
      · rw [mem_pastOf]
        constructor
        · rintro ⟨hx, hr⟩
          exact ⟨by simp [hx], (hmem _).mpr (.inr hr), hnew x hx⟩
        · rintro ⟨hx, h1, h2⟩
          have hx : x ∈ d := by
            rcases List.mem_append.mp hx with h | h
            · exact h
            · simp only [List.mem_singleton] at h; subst h; exact absurd rfl h2
          exact ⟨hx, ((hmem _).mp h1).resolve_left h2⟩

end HPaxos
