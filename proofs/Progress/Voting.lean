import Progress.Rounds

/-! # Votes within one ballot of an honest leader -/

namespace Progress
open HPaxos Restart
variable {G : Graph} {X : Chain} {leader : Nat → Nat} {me r : Nat}

theorem add_dag {a a' : Acceptor} {m : Msg} (h : a.add G me m = some a') :
    ∃ more, a'.node.dag = a.node.dag ++ more := by
  rcases known_or_new a m with hk | hn
  · rw [add_known hk] at h; cases h; exact ⟨[], by simp⟩
  · obtain ⟨info, _, hd, _⟩ := add_new h hn; exact ⟨_, hd⟩

theorem Act.dag {a a' : Acceptor} (h : Act G leader me r a a') :
    ∃ more, a'.node.dag = a.node.dag ++ more := by
  cases h with
  | learn _ _ h => exact add_dag h
  | vote _ _ h => exact add_dag h

theorem Act.proper {a a' : Acceptor} (h : Act G leader me r a a') (p : Proper G me a) :
    Proper G me a' := by
  cases h with
  | learn _ _ h => exact p.add h
  | vote _ _ h => exact p.add h

theorem Acts.dag {a a' : Acceptor} (h : Acts G leader me r a a') :
    ∃ more, a'.node.dag = a.node.dag ++ more := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ h ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := h.dag
    exact ⟨x ++ y, by rw [hy, hx, List.append_assoc]⟩

theorem Acts.sub {a a' : Acceptor} (h : Acts G leader me r a a') :
    ∀ e ∈ a.node.dag, e ∈ a'.node.dag := by
  obtain ⟨m, hm⟩ := h.dag
  intro e he; rw [hm]; exact List.mem_append_left _ he

theorem Acts.proper {a a' : Acceptor} (h : Acts G leader me r a a') (p : Proper G me a) :
    Proper G me a' := by
  induction h with
  | refl => exact p
  | step _ h ih => exact h.proper ih

/-- No ballot is from a round after `r`. -/
def Upto (r : Nat) (a : Acceptor) : Prop := ∀ e ∈ a.node.dag, e.info.ballot.round ≤ r

theorem upto_add {a a' : Acceptor} {m : Msg} (p : Proper G me a) (u : Upto r a)
    (hm : ∀ b, m.body = some b → b.round ≤ r) (h : a.add G me m = some a') : Upto r a' := by
  have p' := p.add h
  rcases known_or_new a m with hk | hn
  · rw [add_known hk] at h; cases h; exact u
  obtain ⟨info, he, hd, _⟩ := add_new h hn
  intro e hed
  have hed' := hed
  rw [hd] at hed
  rcases List.mem_append.mp hed with hed | hed
  · exact u e hed
  · simp only [List.mem_singleton] at hed; subst hed
    cases hb : m.body with
    | some b => rw [ballot_of_proposal p'.sound.built hed' hb]; exact hm b hb
    | none =>
      obtain ⟨q, hq, hqb⟩ := has_proposal p'.sound.built _ hed'
      have hqe := ballot_of_proposal p'.sound.built hq hqb
      rw [hd] at hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [← hqe]; exact u q hq
      · simp only [List.mem_singleton] at hq; subst hq; simp [hb] at hqb

theorem Act.upto {a a' : Acceptor} (h : Act G leader me r a a') (p : Proper G me a)
    (u : Upto r a) : Upto r a' := by
  cases h with
  | learn _ hm h => exact upto_add p u (fun b hb => (hm b hb).1) h
  | vote _ _ h => exact upto_add p u (by simp) h

theorem Acts.upto {a a' : Acceptor} (h : Acts G leader me r a a') (p : Proper G me a)
    (u : Upto r a) : Upto r a' := by
  induction h with
  | refl => exact u
  | step h' h ih => exact h.upto (h'.proper p) ih

/-- What an honest leader's proposal `m` in ballot `b` guarantees in one validator's history `d`.
`old` are the messages that the leader knew. -/
structure Led (X : Chain) (m : Msg) (b : Ballot) (old : Nat → Prop) (d : DagState) : Prop where
  body : m.body = some b
  only : ∀ e ∈ d, ∀ v, e.msg.body = some ⟨b.round, v⟩ → e.msg = m
  covers : ∀ e ∈ d, e.msg = m → ∀ x, old x → x ∈ e.info.history
  fresh : ∀ e ∈ d, e.msg.body = none → e.msg.refs = [m.id] → e.info.fresh.get X = true

theorem Led.sub {m : Msg} {b : Ballot} {old : Nat → Prop} {d d' : DagState}
    (h : Led X m b old d) (hs : ∀ e ∈ d', e ∈ d) : Led X m b old d' :=
  ⟨h.body, fun e he => h.only e (hs e he), fun e he => h.covers e (hs e he),
    fun e he => h.fresh e (hs e he)⟩

/-- Own votes are ones that the leader knew, or are in its ballot, and then one is a first vote that
supports it. -/
def Votes (X : Chain) (me : Nat) (b : Ballot) (old : Nat → Prop) (a : Acceptor) : Prop :=
  (∀ e ∈ a.node.dag, Own me e → e.info.ballot = b ∨ old e.msg.id) ∧
  ((∃ e ∈ a.node.dag, Own me e ∧ e.info.ballot = b) →
    ∃ e ∈ a.node.dag, Own me e ∧ e.info.ballot = b ∧ e.info.fresh.get X = true)

section
variable {m : Msg} {b : Ballot} {old : Nat → Prop} {a : Acceptor}

/-- In the leader's round, its ballot is the highest one around. -/
theorem highest_eq (p : Proper G me a) (u : Upto b.round a) (l : Led X m b old a.node.dag)
    {hb : Ballot} (h : maxBallot (ballots a.node.dag) = some hb) (hr : b.round ≤ hb.round) :
    hb = b ∧ ∃ q ∈ a.node.dag, q.msg = m := by
  have sp := maxBallot_spec (ballots a.node.dag)
  rw [h] at sp
  obtain ⟨x, hx, hxb⟩ := List.mem_map.mp sp.1
  obtain ⟨q, hq, hqb⟩ := has_proposal p.sound.built x hx
  have hround : hb.round = b.round := Nat.le_antisymm (hxb ▸ u x hx) hr
  have e : x.info.ballot = ⟨b.round, hb.value⟩ := by rw [hxb, ← hround]
  have hqm := l.only q hq hb.value (e ▸ hqb)
  refine ⟨?_, q, hq, hqm⟩
  rw [hqm, l.body, Option.some.injEq] at hqb
  rw [hqb, hxb]

theorem firstRefs_eq (p : Proper G me a) (l : Led X m b old a.node.dag) (v : Votes X me b old a)
    (hv : a.voted b = none) {q : Entry} (hq : q ∈ a.node.dag) (hqm : q.msg = m) :
    a.firstRefs q = [q.msg.id] := by
  simp only [Acceptor.firstRefs]
  cases hl : a.last with
  | none => rfl
  | some x =>
    obtain ⟨id, bl, dp⟩ := x
    obtain ⟨e, he, ho, hid, hbl, _⟩ := p.last id bl dp hl
    have hne : bl ≠ b := by
      intro h; simp [Acceptor.voted, hl, h] at hv
    rcases v.1 e he ho with h | h
    · exact absurd (hbl.symm.trans h) hne
    · have := l.covers q hq hqm _ h
      rw [hid] at this
      simp [this]

/-- A vote in the round of an honest leader is for the only ballot there is. -/
theorem votedIn_eq (p : Proper G me a) (l : Led X m b old a.node.dag) (hv : a.voted b = none) :
    a.votedIn b.round = false := by
  simp only [Acceptor.votedIn]
  cases hl : a.last with
  | none => rfl
  | some x =>
    obtain ⟨id, bl, dp⟩ := x
    obtain ⟨e, he, _, _, hbl, _⟩ := p.last id bl dp hl
    have hne : bl ≠ b := by
      intro h; simp [Acceptor.voted, hl, h] at hv
    simp only [beq_eq_false_iff_ne]
    intro hr
    obtain ⟨q, hq, hqb⟩ := has_proposal p.sound.built e he
    have h1 : e.info.ballot = ⟨b.round, bl.value⟩ := by rw [hbl, ← hr]
    have hqm := l.only q hq bl.value (h1 ▸ hqb)
    rw [hqm, l.body, Option.some.injEq] at hqb
    exact hne (hbl.symm.trans hqb.symm)

theorem find_proposal (l : Led X m b old a.node.dag) {q : Entry}
    (h : a.node.dag.find? (·.msg.body == some b) = some q) : q ∈ a.node.dag ∧ q.msg = m := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [beq_iff_eq] at h2
  exact ⟨h1, l.only q h1 b.value h2⟩

theorem voted_own (p : Proper G me a) {dp : Both Nat} (h : a.voted b = some dp) :
    ∃ e ∈ a.node.dag, Own me e ∧ e.info.ballot = b ∧ e.info.depth = dp := by
  simp only [Acceptor.voted] at h
  split at h
  · rename_i id bl d hl
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      obtain ⟨e, he, ho, _, h1, h2⟩ := p.last id bl d hl
      exact ⟨e, he, ho, h1.trans hb, h2.trans h⟩
    · cases h
  · cases h

theorem Act.votes {a' : Acceptor} (h : Act G leader me b.round a a')
    (hme : ∃ c, G.mem c me = true) (p : Proper G me a) (u : Upto b.round a)
    (l : Led X m b old a'.node.dag) (v : Votes X me b old a) : Votes X me b old a' := by
  have l0 : Led X m b old a.node.dag := by
    obtain ⟨more, hd⟩ := h.dag
    exact l.sub fun e he => by rw [hd]; exact List.mem_append_left _ he
  cases h with
  | @learn m' hown _ h =>
    rcases known_or_new a m' with hk | hn
    · rw [add_known hk] at h; cases h; exact v
    obtain ⟨info, _, hd, _⟩ := add_new h hn
    have hno : ¬ Own me ⟨m', info⟩ := fun ho => by
      obtain ⟨e, he, hid⟩ := hown ho.1 ho.2; exact hn e he hid
    refine ⟨fun e he ho => ?_, ?_⟩
    · rw [hd] at he
      rcases List.mem_append.mp he with he | he
      · exact v.1 e he ho
      · simp only [List.mem_singleton] at he; subst he; exact absurd ho hno
    · rintro ⟨e, he, ho, hb⟩
      rw [hd] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨x, hx, hr⟩ := v.2 ⟨e, he, ho, hb⟩
        exact ⟨x, by rw [hd]; exact List.mem_append_left _ hx, hr⟩
      · simp only [List.mem_singleton] at he; subst he; exact absurd ho hno
  | @vote refs id hpoll hn h =>
    obtain ⟨info, he, hd, _⟩ := add_new h hn
    -- The new vote is in ballot `b`, and it or an older one supports it.
    have key : info.ballot = b ∧ ((∃ e ∈ a.node.dag, Own me e ∧ e.info.ballot = b) ∨
        info.fresh.get X = true) := by
      simp only [Acceptor.poll] at hpoll
      split at hpoll
      · cases hpoll
      rename_i hb hmax
      split at hpoll
      · cases hpoll
      rename_i hround
      obtain ⟨rfl, q, hq, hqm⟩ := highest_eq p u l0 hmax (Nat.le_of_not_lt hround)
      split at hpoll
      · rename_i dp hv
        split at hpoll
        · cases hpoll
        split at hpoll
        · cases hpoll
          obtain ⟨x, hx, hxo, hxb, _⟩ := voted_own p hv
          refine ⟨?_, .inl ⟨x, hx, hxo, hxb⟩⟩
          have sp := (evaluate_spec p.sound.built.inv he).2.2
          rw [pastOf_tips p] at sp
          obtain ⟨y, hy, hyb⟩ := sp.vote_ballot rfl
          have top := maxBallot_spec (ballots a.node.dag)
          rw [show maxBallot (ballots a.node.dag) = _ from hmax] at top
          have h1 := top.2 _ (List.mem_map_of_mem hy)
          have h2 := sp.ballot_max x hx
          rw [hyb] at h1; rw [hxb] at h2
          exact Ballot.le_antisymm h1 h2
        · cases hpoll
      · rename_i hv
        split at hpoll
        · cases hpoll
        split at hpoll
        · cases hpoll
        rename_i q' hf
        obtain ⟨hq', hqm'⟩ := find_proposal l0 hf
        simp only [Option.map_eq_some_iff] at hpoll
        obtain ⟨_, _, rfl⟩ := hpoll
        rw [firstRefs_eq p l0 v hv hq' hqm'] at he hd
        obtain ⟨info', h1, h2, _⟩ :=
          evaluate_first p.sound.built hme hq' (hqm' ▸ l.body) id
        rw [h1] at he; cases he
        refine ⟨h2, .inr ?_⟩
        exact l.fresh _ (by rw [hd]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
          rfl (by simp [hqm'])
    have new : (⟨⟨id, me, none, refs⟩, info⟩ : Entry) ∈ a'.node.dag := by rw [hd]; simp
    refine ⟨fun e he ho => ?_, fun _ => ?_⟩
    · rw [hd] at he
      rcases List.mem_append.mp he with he | he
      · exact v.1 e he ho
      · simp only [List.mem_singleton] at he; subst he; exact .inl key.1
    · rcases key.2 with h' | h'
      · obtain ⟨x, hx, hr⟩ := v.2 h'
        exact ⟨x, by rw [hd]; exact List.mem_append_left _ hx, hr⟩
      · exact ⟨_, new, ⟨rfl, rfl⟩, key.1, h'⟩

theorem Acts.votes {a' : Acceptor} (h : Acts G leader me b.round a a')
    (hme : ∃ c, G.mem c me = true) (p : Proper G me a) (u : Upto b.round a)
    (l : Led X m b old a'.node.dag) (v : Votes X me b old a) : Votes X me b old a' := by
  induction h with
  | refl => exact v
  | step h' h ih =>
    obtain ⟨more, hd⟩ := h.dag
    exact h.votes hme (h'.proper p) (h'.upto p u) l
      (ih (l.sub fun e he => by rw [hd]; exact List.mem_append_left _ he))

/-- Once it knows the proposal, a validator with nothing left to do has voted, and proved
everything it can. -/
theorem must_vote (hme : ∃ c, G.mem c me = true) (p : Proper G me a) (u : Upto b.round a)
    (l : Led X m b old a.node.dag) (v : Votes X me b old a) (hq : ∃ q ∈ a.node.dag, q.msg = m)
    (hpoll : a.poll G me b.round = none) :
    ∃ e ∈ a.node.dag, Own me e ∧ e.info.ballot = b ∧ ∀ c k, 1 ≤ k →
      k ≤ depthIn G G.maxDepth c b.value (a.node.dag.filter (·.info.ballot == b)) →
      k ≤ e.info.depth.get c := by
  obtain ⟨q, hq, hqm⟩ := hq
  have hqb := ballot_of_proposal p.sound.built hq (hqm ▸ l.body)
  have hmax : maxBallot (ballots a.node.dag) = some b := by
    have sp := maxBallot_spec (ballots a.node.dag)
    have mem : b ∈ ballots a.node.dag := hqb ▸ List.mem_map_of_mem hq
    cases h : maxBallot (ballots a.node.dag) with
    | none => rw [h] at sp; simp only at sp; rw [sp] at mem; cases mem
    | some hb =>
      rw [h] at sp
      have hr : b.round ≤ hb.round := by
        rcases sp.2 b mem with h | h
        · have := Ballot.lt_def.mp h; omega
        · rw [h]; exact Nat.le_refl _
      rw [(highest_eq p u l h hr).1]
  simp only [Acceptor.poll, show maxBallot (a.node.dag.map (·.info.ballot)) = some b from hmax,
    Nat.lt_irrefl, ite_false] at hpoll
  cases hv : a.voted b with
  | none =>
    exfalso
    simp only [hv, votedIn_eq p l hv, Bool.false_eq_true, ite_false] at hpoll
    split at hpoll
    · rename_i hf
      have := List.find?_eq_none.mp hf q hq
      simp [hqm, l.body] at this
    · rename_i q' hf
      obtain ⟨hq', hqm'⟩ := find_proposal l hf
      obtain ⟨info, h1, _⟩ := evaluate_first p.sound.built hme hq' (hqm' ▸ l.body) 0
      rw [firstRefs_eq p l v hv hq' hqm', h1] at hpoll
      simp at hpoll
  | some dp =>
    obtain ⟨e, he, ho, heb, hed⟩ := voted_own p hv
    refine ⟨e, he, ho, heb, fun c k hk hle => ?_⟩
    obtain ⟨info, h1, _, h3⟩ := evaluate_tips p hme hmax (Nat.le_trans hk hle) 0
    simp only [hv, h1] at hpoll
    split at hpoll
    · cases hpoll
    · rename_i hno
      rw [← h3 c] at hle
      rw [hed]
      cases c <;> simp only [Both.get] at hle ⊢ <;> omega
end

/-- Enough validators at every level give a vote that depth. -/
theorem depth_of_quorums {d : DagState} {H : Validators} {b : Ballot}
    (hH : G.isQuorum X b.value H = true)
    {k : Nat} (hk : 1 ≤ k) (hD : k ≤ G.maxDepth X)
    (h : ∀ j, 1 ≤ j → j ≤ k → ∀ i, H i = true →
      ∃ e ∈ d, e.msg.signer = i ∧ e.info.ballot = b ∧ counts X j e = true) :
    k ≤ depthIn G G.maxDepth X b.value (d.filter (·.info.ballot == b)) := by
  refine (depthIn_iff hk).mpr ⟨hD, fun j h1 h2 => ?_⟩
  refine ⟨signersOf ((d.filter (·.info.ballot == b)).filter (counts X j)), ?_, fun i => ?_⟩
  · refine quorum_mono (fun i hi => ?_) hH
    obtain ⟨e, he, hs, hb, hc⟩ := h j h1 h2 i hi
    exact signersOf_iff.mpr ⟨e, by simp [he, hb, hc], hs⟩
  · rw [signersOf_iff]
    constructor
    · rintro ⟨e, he, hs⟩
      simp only [List.mem_filter, beq_iff_eq] at he
      exact ⟨e, he.1.1, hs, he.1.2, he.2⟩
    · rintro ⟨e, he, hs, hb, hc⟩
      exact ⟨e, by simp [he, hb, hc], hs⟩

/-- An honest leader's proposal gets the support of `X` from every vote that references just it. -/
theorem proposal_supported {a a' : Acceptor} (p : Proper G me a) {m : Msg} {b : Ballot}
    (hb : m.body = some b) (hrefs : m.refs = a.tips) (hn : ∀ e ∈ a.node.dag, e.msg.id ≠ m.id)
    (hval : ∀ b', binding G X (caughtIn a.node.dag) a.node.dag = some b' → b.value = b'.value)
    (h : a.add G me m = some a') :
    ∃ q ∈ a'.node.dag, q.msg = m ∧ (∀ e ∈ a.node.dag, e.msg.id ∈ q.info.history) ∧
      isFresh G X b (caughtIn (pastOf a'.node.dag [q.msg.id])) (pastOf a'.node.dag [q.msg.id]) = true := by
  obtain ⟨info, he, hd, _⟩ := add_new h hn
  have p' := p.add h
  have new : (⟨m, info⟩ : Entry) ∈ a'.node.dag := by rw [hd]; simp
  have hall : ∀ e ∈ a.node.dag, e.msg.id ∈ info.history := by
    intro e hed
    rw [(evaluate_spec p.sound.built.inv he).2.1, hrefs, pastOf_tips p]
    exact List.mem_append_left _ (List.mem_map_of_mem hed)
  refine ⟨_, new, rfl, hall, ?_⟩
  have hpast : pastOf a'.node.dag [m.id] = a.node.dag ++ [⟨m, info⟩] := by
    rw [hd]
    refine List.filter_eq_self.mpr fun e hed => ?_
    refine List.any_eq_true.mpr ⟨⟨m, info⟩, by simp, ?_⟩
    rcases List.mem_append.mp hed with hed | hed
    · simp [hall e hed]
    · simp only [List.mem_singleton] at hed; subst hed
      simp [p'.sound.built.inv.refl _ new]
  have hcaught : caughtIn (a.node.dag ++ [⟨m, info⟩]) = caughtIn a.node.dag := by
    simp [caughtIn, List.foldl_append, caughtStep, Entry.isVote, hb]
  have hdepth : ∀ c, (⟨m, info⟩ : Entry).attests c = false := by
    intro c
    have sp := p'.sound.built.inv.spec _ new
    simp only [Entry.attests, decide_eq_false_iff_not]
    intro hpos
    have := ((sp.depth c 1 (Nat.le_refl _)).mp hpos).1
    simp [Entry.isVote, hb] at this
  have hbind : binding G X (caughtIn a.node.dag) (a.node.dag ++ [⟨m, info⟩])
      = binding G X (caughtIn a.node.dag) a.node.dag := by
    simp [binding, List.filter_append, hdepth]
  simp only [hpast, hcaught, isFresh, hbind]
  split
  · rfl
  · rename_i b' hb'; simp [hval b' hb']

end Progress
