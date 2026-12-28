import Restart.Main

/-! # When an acceptor has to vote, and when it has decided -/

namespace Progress
open HPaxos Restart
variable {G : Graph} {me : Nat}

def Own (me : Nat) (e : Entry) : Prop := e.msg.signer = me ∧ e.msg.body = none

/-! ## Facts about any valid history -/

/-- A proposal is above everything it references. -/
theorem proposal_above {D : Chain → Nat} {d : DagState} (h : Built G D d) :
    ∀ e ∈ d, ∀ b, e.msg.body = some b → ∀ x, Past d e x → x.info.ballot < b := by
  induction h with
  | nil => simp
  | @snoc d m info hb hn he ih =>
    have i' := (hb.snoc hn he).inv
    have hsub : ∀ e ∈ d, ∀ x, Past (d ++ [⟨m, info⟩]) e x → Past d e x := by
      rintro e hed x ⟨hx, hxe, hne⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨hx, hxe, hne⟩
      · simp only [List.mem_singleton] at hx; subst hx
        obtain ⟨y, hy, hyi, _⟩ := hb.inv.known e hed _ hxe
        exact absurd hyi (hn y hy)
    intro e hed b heb x hx
    rcases List.mem_append.mp hed with hed | hed
    · exact ih e hed b heb x (hsub e hed x hx)
    · simp only [List.mem_singleton] at hed; subst hed
      obtain ⟨hx, hxe, hne⟩ := hx
      have hx : x ∈ d := by
        rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · simp only [List.mem_singleton] at hx; subst hx; exact absurd rfl hne
      have hh := (evaluate_spec hb.inv he).2.1
      simp only at heb hxe hne
      rw [hh] at hxe
      simp only [List.mem_append, List.mem_map, List.mem_singleton, hne, or_false] at hxe
      obtain ⟨y, hy, hyx⟩ := hxe
      have : y = x := hb.inv.eq_of_id (mem_pastOf.mp hy).1 hx hyx
      subst this
      unfold evaluate at he
      split at he
      · cases he
      split at he
      · cases he
      split at he
      · cases he
      simp only [heb] at he
      split at he
      · cases he
      rename_i hh'
      have sp := maxBallot_spec ((pastOf d m.refs).map (·.info.ballot))
      have hyb : y.info.ballot ∈ (pastOf d m.refs).map (·.info.ballot) :=
        List.mem_map_of_mem hy
      cases hm : maxBallot ((pastOf d m.refs).map (·.info.ballot)) with
      | none => rw [hm] at sp; simp only at sp; rw [sp] at hyb; cases hyb
      | some top =>
        rw [hm] at sp hh'
        simp at hh'
        exact Ballot.lt_of_le_of_lt (sp.2 _ hyb) hh'

/-- Every ballot was proposed. -/
theorem has_proposal {D : Chain → Nat} {d : DagState} (h : Built G D d) :
    ∀ e ∈ d, ∃ p ∈ d, p.msg.body = some e.info.ballot := by
  induction h with
  | nil => simp
  | @snoc d m info hb hn he ih =>
    intro e hed
    rcases List.mem_append.mp hed with hed | hed
    · obtain ⟨p, hp, h⟩ := ih e hed
      exact ⟨p, List.mem_append_left _ hp, h⟩
    · simp only [List.mem_singleton] at hed; subst hed
      have sp := (evaluate_spec hb.inv he).2.2
      cases hbody : m.body with
      | some b => exact ⟨⟨m, info⟩, by simp, hbody.trans (congrArg some (sp.proposal b hbody).symm)⟩
      | none =>
        obtain ⟨x, hx, hxb⟩ := sp.vote_ballot (by simp [Entry.isVote, hbody])
        obtain ⟨p, hp, h⟩ := ih x (mem_pastOf.mp hx).1
        exact ⟨p, List.mem_append_left _ hp, by rw [h, hxb]⟩

theorem ballot_of_proposal {D : Chain → Nat} {d : DagState} (h : Built G D d) {e : Entry}
    (he : e ∈ d) {b : Ballot} (hb : e.msg.body = some b) : e.info.ballot = b :=
  (h.inv.spec e he).proposal b hb

theorem maxBallot_eq {l : List Ballot} {b : Ballot} (hb : b ∈ l) (h : ∀ x ∈ l, x ≤ b) :
    maxBallot l = some b := by
  have sp := maxBallot_spec l
  cases hm : maxBallot l with
  | none => rw [hm] at sp; simp only at sp; subst sp; cases hb
  | some t => rw [hm] at sp; exact congrArg _ (Ballot.le_antisymm (h _ sp.1) (sp.2 _ hb))

/-! ## What `evaluate` says about votes -/

def ballots (d : DagState) : List Ballot := d.map (·.info.ballot)

/-- A vote that references just the newest proposal is always a first vote. -/
theorem evaluate_first {d : DagState} (h : Built G G.maxDepth d) (hme : ∃ c, G.mem c me = true)
    {p : Entry} (hp : p ∈ d) {b : Ballot} (hb : p.msg.body = some b) (id : Nat) :
    ∃ info, evaluate G G.maxDepth d ⟨id, me, none, [p.msg.id]⟩ = some info ∧ info.ballot = b ∧
      ∀ c, info.fresh.get c =
        isFresh G c b (caughtIn (pastOf d [p.msg.id])) (pastOf d [p.msg.id]) := by
  have hpb := ballot_of_proposal h hp hb
  have hpp : p ∈ pastOf d [p.msg.id] :=
    mem_pastOf.mpr ⟨hp, p, hp, by simp, h.inv.refl p hp⟩
  have below : ∀ x ∈ pastOf d [p.msg.id], x = p ∨ x.info.ballot < b := by
    intro x hx
    obtain ⟨hxd, r, hr, hrp, hxr⟩ := mem_pastOf.mp hx
    simp only [List.mem_singleton] at hrp
    have := h.inv.eq_of_id hr hp hrp
    subst this
    by_cases e : x.msg.id = r.msg.id
    · exact .inl (h.inv.eq_of_id hxd hr e)
    · exact .inr (proposal_above h r hr b hb x ⟨hxd, hxr, e⟩)
  have hmax : maxBallot ((pastOf d [p.msg.id]).map (·.info.ballot)) = some b := by
    refine maxBallot_eq (hpb ▸ List.mem_map_of_mem hpp) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rcases below y hy with rfl | h
    · exact .inr hpb
    · exact .inl h
  have hone : ((pastOf d [p.msg.id]).filter (·.info.ballot == b)).length = 1 := by
    have nodup : ((pastOf d [p.msg.id]).filter (·.info.ballot == b)).Pairwise
        fun a b => a.msg.id ≠ b.msg.id := (h.inv.uniq.filter _).filter _
    have all : ∀ x ∈ (pastOf d [p.msg.id]).filter (·.info.ballot == b), x = p := by
      intro x hx
      simp only [List.mem_filter, beq_iff_eq] at hx
      rcases below x hx.1 with h | h
      · exact h
      · rw [hx.2] at h; exact absurd h (Ballot.lt_irrefl _)
    have mem : p ∈ (pastOf d [p.msg.id]).filter (·.info.ballot == b) := by
      simp [hpp, hpb]
    revert nodup all mem
    generalize (pastOf d [p.msg.id]).filter (·.info.ballot == b) = l
    intro nodup all mem
    match l with
    | [] => cases mem
    | [_] => rfl
    | x :: y :: l =>
      have h1 := all x (by simp)
      have h2 := all y (by simp)
      simp only [List.pairwise_cons] at nodup
      exact absurd (by rw [h1, h2]) (nodup.1 y (by simp))
  have hs : (G.mem .A me || G.mem .B me) = true := by
    obtain ⟨c, hc⟩ := hme; cases c <;> simp [hc]
  have hk : (d.any fun x => x.msg.id == p.msg.id) = true :=
    List.any_eq_true.mpr ⟨p, hp, by simp⟩
  simp only [evaluate, hs, hmax, hone, List.pairwise_singleton, List.all_cons, List.all_nil, hk]
  refine ⟨_, rfl, rfl, fun c => ?_⟩
  simp

/-- The invariants of `Acceptor`. -/
structure Proper (G : Graph) (me : Nat) (a : Acceptor) : Prop where
  sound : Sound G a
  sorted : a.tips.Pairwise (· < ·)
  known : ∀ t ∈ a.tips, ∃ e ∈ a.node.dag, e.msg.id = t
  voted : ∀ e ∈ a.node.dag, Own me e → a.last ≠ none
  last : ∀ id b dp, a.last = some (id, b, dp) →
    ∃ l ∈ a.node.dag, Own me l ∧ l.msg.id = id ∧ l.info.ballot = b ∧ l.info.depth = dp
  decided : ∀ c b, Decision G G.maxDepth c a.node.dag b → a.node.decided.get c ≠ none
  reason : ∀ c b, a.node.decided.get c = some b → Decision G G.maxDepth c a.node.dag b

theorem insertTip_sorted {x : Nat} {l : List Nat} (h : l.Pairwise (· < ·)) :
    (insertTip x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertTip]
  | cons y l ih =>
    have h' := List.pairwise_cons.mp h
    simp only [insertTip]
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.lt_trans hxy (h'.1 z hz)
    · split
      · exact h
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih h'.2⟩
        rcases mem_insertTip.mp hz with rfl | hz
        · omega
        · exact h'.1 z hz

theorem quorum_mono {c : Chain} {v : Nat} {s t : Validators} (h : ∀ i, s i = true → t i = true)
    (hs : G.isQuorum c v s = true) : G.isQuorum c v t = true := by
  simp only [Graph.isQuorum, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨Nat.le_trans hs.1 (G.common_mono h), Nat.le_trans hs.2 (G.common_mono h)⟩

theorem Proper.add {a a' : Acceptor} {m : Msg} (p : Proper G me a)
    (h : a.add G me m = some a') : Proper G me a' := by
  rcases known_or_new a m with hk | hn
  · rw [add_known hk] at h; cases h; exact p
  have hs := p.sound.add h
  obtain ⟨info, he, hd, ht, hl⟩ := add_new h hn
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; exact insertTip_sorted (p.sorted.filter _)
  · intro t htt
    rw [ht] at htt; rw [hd]
    rcases mem_insertTip.mp htt with rfl | htt
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
    · obtain ⟨e, h1, h2⟩ := p.known t (List.mem_filter.mp htt).1
      exact ⟨e, List.mem_append_left _ h1, h2⟩
  · intro e hed ho
    rw [hd] at hed; rw [hl]
    rcases List.mem_append.mp hed with hed | hed
    · split
      · simp
      · exact p.voted e hed ho
    · simp only [List.mem_singleton] at hed; subst hed
      obtain ⟨h1, h2⟩ := ho
      simp only at h1 h2
      simp [h1, h2]
  · intro id b dp hla
    rw [hl] at hla; rw [hd]
    split at hla
    · rename_i hv
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hla
      exact ⟨⟨m, info⟩, by simp, hv, hla.1, hla.2.1, hla.2.2⟩
    · obtain ⟨l, h1, h2⟩ := p.last id b dp hla
      exact ⟨l, List.mem_append_left _ h1, h2⟩
  · intro c b hdec
    cases hold : a.node.decided.get c with
    | some o => rw [add_decided h hold]; simp
    | none =>
      have hdag : a'.node = a.node.insert G G.maxDepth m := by
        have hk : a.node.dag.any (·.msg.id == m.id) = false := by simpa using hn
        simp only [Acceptor.add, hk, he] at h
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        rw [← h]
      have hk : a.node.dag.any (·.msg.id == m.id) = false := by simpa using hn
      obtain ⟨s, hs, hsP⟩ := hdec
      rw [hd] at hsP
      by_cases hin : info.ballot = b ∧ G.maxDepth c ≤ info.depth.get c
      · rw [hdag]
        have : G.isQuorum c info.ballot.value (signersOf ((a.node.dag ++ [(⟨m, info⟩ : Entry)]).filter fun e =>
            e.info.ballot == info.ballot && decide (G.maxDepth c ≤ e.info.depth.get c))) = true := by
          refine quorum_mono (fun i hi => ?_) (hin.1 ▸ hs)
          obtain ⟨x, hx, h1, h2, h3⟩ := hsP i hi
          exact signersOf_iff.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [h2, h3, hin.1]⟩, h1⟩
        have hlt : ¬ info.depth.get c < G.maxDepth c := by omega
        simp only [Node.insert, hk, he, Bool.false_eq_true, ite_false, Both.get_of, decideFor, hold,
          Option.isSome_none, Bool.false_or, decide_eq_true_eq, hlt, this, ite_true]
        simp
      · exfalso
        refine p.decided c b ⟨s, hs, fun i hi => ?_⟩ hold
        obtain ⟨x, hx, h1, h2, h3⟩ := hsP i hi
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨x, hx, h1, h2, h3⟩
        · simp only [List.mem_singleton] at hx; subst hx; exact absurd ⟨h2, h3⟩ hin
  · intro c b hb
    have hk : a.node.dag.any (·.msg.id == m.id) = false := by simpa using hn
    cases hold : a.node.decided.get c with
    | some o =>
      rw [add_decided h hold] at hb; cases hb
      obtain ⟨s, hq, hsP⟩ := p.reason c _ hold
      refine ⟨s, hq, fun i hi => ?_⟩
      obtain ⟨x, hx, rest⟩ := hsP i hi
      exact ⟨x, by rw [hd]; exact List.mem_append_left _ hx, rest⟩
    | none =>
      have hdag : a'.node = a.node.insert G G.maxDepth m := by
        simp only [Acceptor.add, hk, he] at h
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
        rw [← h]
      have hdag' := hd
      rw [hdag] at hb hdag'
      rw [hd]
      simp only [Node.insert, hk, he, Bool.false_eq_true, ite_false, Both.get_of, decideFor,
        hold] at hb
      split at hb
      · cases hb
      split at hb
      · rename_i hq
        simp only [Option.some.injEq] at hb; subst hb
        refine ⟨_, hq, fun i hi => ?_⟩
        obtain ⟨x, hx, sx⟩ := signersOf_iff.mp hi
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
        exact ⟨x, hx.1, sx, hx.2.1, hx.2.2⟩
      · cases hb

theorem proper_new (hG : G.Valid) : Proper G me .new where
  sound := sound_new
  sorted := by simp [Acceptor.new]
  known := by simp [Acceptor.new]
  voted := by simp [Acceptor.new, Node.empty]
  last := by simp [Acceptor.new]
  decided := by
    rintro c b ⟨s, hs, h⟩
    obtain ⟨i, hi⟩ := G.quorum_nonempty hG hs
    obtain ⟨x, hx, _⟩ := h i hi
    simp [Acceptor.new, Node.empty] at hx
  reason := by intro c b h; cases c <;> simp [Acceptor.new, Node.empty, Both.get] at h

/-- Whatever is in its log, an acceptor satisfies the invariants. -/
theorem proper_accOf (hG : G.Valid) (log : List Record) (k : Key) :
    Proper G me (accOf G me log k) := by
  induction log using snoc_induction with
  | nil => exact proper_new hG
  | snoc l r ih =>
    rw [accOf_snoc]
    rcases record_cases (G := G) (me := me) k (accOf G me l k) r with h | ⟨_, h⟩
    · rw [h]; exact ih
    · exact ih.add h

theorem pastOf_tips {a : Acceptor} (p : Proper G me a) : pastOf a.node.dag a.tips = a.node.dag := by
  refine List.filter_eq_self.mpr fun e he => ?_
  obtain ⟨t, h1, h2, h3⟩ := p.sound.covered e he
  exact List.any_eq_true.mpr ⟨t, h1, by simp [h2, h3]⟩

/-- A vote that references everything counts everything. -/
theorem evaluate_tips {a : Acceptor} (p : Proper G me a) (hme : ∃ c, G.mem c me = true)
    {b : Ballot} (hb : maxBallot (ballots a.node.dag) = some b) {c : Chain}
    (hd : 1 ≤ depthIn G G.maxDepth c b.value (a.node.dag.filter (·.info.ballot == b))) (id : Nat) :
    ∃ info, evaluate G G.maxDepth a.node.dag ⟨id, me, none, a.tips⟩ = some info ∧
      info.ballot = b ∧
      ∀ c, info.depth.get c =
        depthIn G G.maxDepth c b.value (a.node.dag.filter (·.info.ballot == b)) := by
  have hs : (G.mem .A me || G.mem .B me) = true := by
    obtain ⟨c, hc⟩ := hme; cases c <;> simp [hc]
  have hk : (a.tips.all fun r => a.node.dag.any (·.msg.id == r)) = true := by
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq]; exact p.known
  have hz : (Both.of (fun c => depthIn G G.maxDepth c b.value (a.node.dag.filter (·.info.ballot == b)))
      == ⟨0, 0⟩) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Both.of, Both.mk.injEq]
    rintro ⟨h1, h2⟩; cases c <;> omega
  simp only [ballots] at hb
  simp only [evaluate, hs, pastOf_tips p, hb, hk, hz, p.sorted]
  exact ⟨_, by simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]; rfl,
    rfl, fun c => by simp⟩

end Progress
