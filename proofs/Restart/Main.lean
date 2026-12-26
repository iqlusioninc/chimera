import Restart.Replay

/-! # A validator never contradicts itself, however often it restarts -/

namespace Restart
open HPaxos
variable {S : Setup}

/-- One of two messages is in the other's past, or they are the same. -/
def Ordered (x y : Entry) : Prop :=
  x.msg.id = y.msg.id ∨ x.msg.id ∈ y.info.history ∨ y.msg.id ∈ x.info.history

def OwnVote (S : Setup) (m : Msg) : Prop := m.signer = S.me ∧ m.body = none

def OwnOrdered (S : Setup) (a : Acceptor) : Prop :=
  ∀ x ∈ a.node.dag, ∀ y ∈ a.node.dag, OwnVote S x.msg → OwnVote S y.msg → Ordered x y

/-- The last vote covers all earlier ones. -/
def LastCovers (S : Setup) (a : Acceptor) : Prop :=
  ∀ e ∈ a.node.dag, OwnVote S e.msg → ∃ l ∈ a.node.dag, ∃ b dp,
    a.last = some (l.msg.id, b, dp) ∧ e.msg.id ∈ l.info.history

/-- What `m` references covers every own vote. -/
def CoversOwn (S : Setup) (a : Acceptor) (m : Msg) : Prop :=
  ∀ e ∈ a.node.dag, OwnVote S e.msg → ∃ r ∈ a.node.dag, r.msg.id ∈ m.refs ∧
    e.msg.id ∈ r.info.history

/-- A new message that is not an own vote, or that covers them all, keeps own votes ordered. -/
theorem OwnOrdered.add {a a' : Acceptor} {m : Msg} (o : OwnOrdered S a) (c : LastCovers S a)
    (s : Sound S.graph a) (h : a.add S.graph S.me m = some a')
    (hm : (∀ e ∈ a.node.dag, e.msg.id ≠ m.id) → ¬ OwnVote S m ∨ CoversOwn S a m) :
    OwnOrdered S a' ∧ LastCovers S a' := by
  rcases known_or_new a m with hk | hn
  · rw [add_known hk] at h; cases h; exact ⟨o, c⟩
  obtain ⟨info, he, hd, _, hl⟩ := add_new h hn
  have i := (s.built.snoc hn he).inv
  have new : (⟨m, info⟩ : Entry) ∈ a.node.dag ++ [⟨m, info⟩] := by simp
  have over : OwnVote S m → ∀ e ∈ a.node.dag, OwnVote S e.msg → e.msg.id ∈ info.history := by
    intro hv e hed ve
    obtain ⟨t, htd, htt, het⟩ := (hm hn).resolve_left (fun h => h hv) e hed ve
    exact (i.history _ new _).mpr (.inr ⟨t, List.mem_append_left _ htd, htt, het⟩)
  constructor
  · intro x hx y hy vx vy
    rw [hd] at hx hy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact o x hx y hy vx vy
    · simp only [List.mem_singleton] at hy; subst hy; exact .inr (.inl (over vy x hx vx))
    · simp only [List.mem_singleton] at hx; subst hx; exact .inr (.inr (over vx y hy vy))
    · simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact .inl rfl
  · intro e hed ve
    rw [hd] at hed ⊢
    by_cases hv : OwnVote S m
    · refine ⟨_, new, info.ballot, info.depth, by simp [hl, hv.1, hv.2], ?_⟩
      rcases List.mem_append.mp hed with hed | hed
      · exact over hv e hed ve
      · simp only [List.mem_singleton] at hed; subst hed; exact i.refl _ new
    · rcases List.mem_append.mp hed with hed | hed
      · obtain ⟨l, h1, b, dp, h2, h3⟩ := c e hed ve
        refine ⟨l, List.mem_append_left _ h1, b, dp, ?_, h3⟩
        have : (m.signer == S.me && m.body.isNone) = false := by
          simp only [OwnVote] at hv
          cases hb : m.body <;> simp_all
        rw [hl, this]; simpa using h2
      · simp only [List.mem_singleton] at hed; subst hed; exact absurd ve hv

theorem poll_covers_own {a : Acceptor} {round : Nat} {refs : List Nat} {k : Key}
    (s : Sound S.graph a) (c : LastCovers S a) (h : a.poll S.graph S.me round = some refs) :
    CoversOwn S a (S.vote k refs) := by
  intro e he ve
  obtain ⟨l, h1, b, dp, h2, h3⟩ := c e he ve
  obtain ⟨r, h4, h5, h6⟩ := poll_covers s h h1 h2
  exact ⟨r, h4, h5, s.built.inv.trans h1 h4 h6 _ h3⟩

/-- What holds at every moment of a validator's life. -/
structure Safe (S : Setup) (σ : Machine) : Prop where
  written : Written S (σ.log ++ σ.queue)
  tracks : Tracks S (σ.log ++ σ.queue) σ.node
  ids : ∀ r ∈ σ.log ++ σ.queue, r.2.id = S.digest r.1 r.2.signer r.2.body r.2.refs
  ordered : ∀ k, OwnOrdered S (accOf S.graph S.me (σ.log ++ σ.queue) k)
  covered : ∀ n k, LastCovers S (accOf S.graph S.me ((σ.log ++ σ.queue).take n) k)
  length : σ.durable ≤ σ.log.length
  /-- Own votes in the log are durable. -/
  synced : ∀ r ∈ σ.log, OwnVote S r.2 → r ∈ σ.log.take σ.durable
  /-- Own votes that left the machine are durable. -/
  kept : ∀ r ∈ σ.sent, OwnVote S r.2 ∧ r ∈ σ.log.take σ.durable

theorem Safe.record {σ : Machine} (h : Safe S σ) {k : Key} {m : Msg} {a a' : Acceptor}
    (hs : σ.node.slots k = some a) (ha : a.add S.graph S.me m = some a')
    (hid : m.id = S.digest k m.signer m.body m.refs)
    (hm : (∀ e ∈ a.node.dag, e.msg.id ≠ m.id) → ¬ OwnVote S m ∨ CoversOwn S a m) :
    Safe S { σ with node := σ.node.set k a', queue := σ.queue ++ [(k, m)] } := by
  have e := h.tracks.acceptors k a hs
  have cov := h.covered (σ.log ++ σ.queue).length
  rw [List.take_length] at cov
  have both := (e ▸ h.ordered k : OwnOrdered S a).add (e ▸ cov k) (e ▸ accOf_sound _ _) ha hm
  refine ⟨?_, ?_, ?_, ?_, ?_, h.length, h.synced, h.kept⟩
  · simp only [← List.append_assoc]
    obtain ⟨c, kc, h1, h2, _⟩ := h.tracks.slots k a hs
    exact h.written.snoc ⟨c, (h.tracks.chains c).mpr (by simp [h1]), h2⟩ (by rw [← e, ha]; rfl)
  · simp only [← List.append_assoc]; exact h.tracks.learn hs ha
  · intro r hr
    simp only [← List.append_assoc] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.ids r hr
    · simp only [List.mem_singleton] at hr; subst hr; exact hid
  · intro k'
    simp only [← List.append_assoc]
    by_cases ek : k = k'
    · subst ek
      rw [accOf_snoc_eq (e ▸ ha)]
      exact both.1
    · rw [accOf_snoc_ne ek]; exact h.ordered k'
  · intro n k'
    simp only [← List.append_assoc]
    by_cases hn : n ≤ (σ.log ++ σ.queue).length
    · rw [List.take_append_of_le_length hn]; exact h.covered n k'
    · rw [List.take_of_length_le (by simp only [List.length_append, List.length_singleton] at hn ⊢; omega)]
      by_cases ek : k = k'
      · subst ek
        rw [accOf_snoc_eq (e ▸ ha)]; exact both.2
      · rw [accOf_snoc_ne ek]; exact cov k'

theorem mem_dag_of_record (hd : IdealDigest S.digest) {log : List Record} (w : Written S log)
    (ids : ∀ r ∈ log, r.2.id = S.digest r.1 r.2.signer r.2.body r.2.refs) {k : Key} {m : Msg}
    (h : (k, m) ∈ log) : ∃ e ∈ (accOf S.graph S.me log k).node.dag, e.msg = m := by
  obtain ⟨l, l', rfl⟩ := List.append_of_mem h
  obtain ⟨_, hs⟩ := w l k m l' rfl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  have : ∃ e ∈ a.node.dag, e.msg.id = m.id := by
    rcases known_or_new (accOf S.graph S.me l k) m with hk | hn
    · rw [add_known hk] at ha; cases ha; exact hk
    · obtain ⟨info, _, e, _⟩ := add_new ha hn
      exact ⟨⟨m, info⟩, by simp [e], rfl⟩
  obtain ⟨e, he, hid⟩ := this
  have eq : l ++ (k, m) :: l' = (l ++ [(k, m)]) ++ l' := by simp
  obtain ⟨more, hmore⟩ := accOf_append (G := S.graph) (me := S.me) (l ++ [(k, m)]) l' k
  have he' : e ∈ (accOf S.graph S.me (l ++ (k, m) :: l') k).node.dag := by
    rw [eq, hmore, accOf_snoc_eq ha]; exact List.mem_append_left _ he
  refine ⟨e, he', ?_⟩
  have i1 := ids _ (mem_log he')
  have i2 := ids _ h
  simp only at i1 i2
  rw [hid, i2] at i1
  obtain ⟨_, h1, h2, h3⟩ := hd _ _ _ _ _ _ _ _ i1
  obtain ⟨⟨_, _, _, _⟩, _⟩ := e
  obtain ⟨_, _, _, _⟩ := m
  simp only at hid h1 h2 h3
  simp only [hid, h1, h2, h3]

theorem Safe.step (hd : IdealDigest S.digest) (hm : S.Member) {σ σ' : Machine} (h : Safe S σ)
    (st : Step S σ σ') : Safe S σ' := by
  cases st with
  | @learn k m a a' hs hn hid hu ha =>
    refine h.record hs ha hid fun hn => .inl fun hv => ?_
    -- An own vote that comes back is already known.
    have hk := (h.kept _ (hu hv.1 hv.2)).2
    obtain ⟨e, he, hem⟩ := mem_dag_of_record hd h.written h.ids
      (List.mem_append_left _ (List.mem_of_mem_take hk))
    exact hn e (h.tracks.acceptors k a hs ▸ he) (by rw [hem])
  | @vote k a a' refs round hs hp ha =>
    have cov := h.covered (σ.log ++ σ.queue).length k
    rw [List.take_length, ← h.tracks.acceptors k a hs] at cov
    exact h.record hs ha rfl fun _ => .inr
      (poll_covers_own (h.tracks.acceptors k a hs ▸ accOf_sound _ _) cov hp)
  | move mv => exact ⟨h.written, h.tracks.move mv, h.ids, h.ordered, h.covered, h.length, h.synced,
    h.kept⟩
  | flush =>
    have grow : ∀ r, r ∈ σ.log.take σ.durable → r ∈ (σ.log ++ σ.queue).take
        (if σ.queue.any (S.isOwnVote ·.2) then (σ.log ++ σ.queue).length else σ.durable) := by
      intro r hr
      split
      · rw [List.take_length]; exact List.mem_append_left _ (List.mem_of_mem_take hr)
      · rw [List.take_append_of_le_length h.length]; exact hr
    refine ⟨by simpa using h.written, by simpa using h.tracks, by simpa using h.ids,
      by simpa using h.ordered, by simpa using h.covered, ?_, ?_, fun r hr => ⟨(h.kept r hr).1, grow r (h.kept r hr).2⟩⟩
    · have := h.length
      simp only; split
      · exact Nat.le_refl _
      · rw [List.length_append]; omega
    · intro r hr hv
      simp only at hr ⊢
      rcases List.mem_append.mp hr with h' | h'
      · exact grow r (h.synced r h' hv)
      · have : σ.queue.any (S.isOwnVote ·.2) = true :=
          List.any_eq_true.mpr ⟨r, h', by simp [Setup.isOwnVote, hv.1, hv.2]⟩
        rw [ite_eq_left this, List.take_length]; exact hr
  | @send k a e hq hs he h1 h2 =>
    refine ⟨h.written, h.tracks, h.ids, h.ordered, h.covered, h.length, h.synced, fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · have := mem_log (h.tracks.acceptors k a hs ▸ he)
      rw [hq, List.append_nil] at this
      exact ⟨⟨h1, h2⟩, h.synced _ this ⟨h1, h2⟩⟩
    · exact h.kept r hr
  | @crash n s hn hr =>
    have w := h.written.take n
    refine ⟨by simpa using w, by simpa using (hr.tracks hm w).1,
      fun r hr => h.ids r (List.mem_of_mem_take (by simpa using hr)), ?_, ?_, Nat.le_refl _,
      fun r hr _ => by rw [List.take_length]; exact hr, fun r hr => ⟨(h.kept r hr).1, ?_⟩⟩
    · intro k x hx y hy
      obtain ⟨more, e⟩ := accOf_append (G := S.graph) (me := S.me)
        ((σ.log ++ σ.queue).take n) ((σ.log ++ σ.queue).drop n) k
      rw [List.take_append_drop] at e
      simp only [List.append_nil] at hx hy
      exact h.ordered k x (e ▸ List.mem_append_left _ hx) y (e ▸ List.mem_append_left _ hy)
    · intro n' k
      simp only [List.append_nil, List.take_take]
      exact h.covered _ k
    · rw [List.take_length]
      have := (h.kept r hr).2
      rw [← List.take_append_of_le_length (l₂ := σ.queue) h.length] at this
      exact (List.take_subset_take_left _ hn) this

theorem Reachable.safe (hd : IdealDigest S.digest) (hm : S.Member) {σ : Machine}
    (h : Reachable S σ) : Safe S σ := by
  induction h with
  | start =>
    refine ⟨?_, tracks_init hm, by simp [Machine.start], ?_, ?_, Nat.le_refl _,
      by simp [Machine.start],
      by simp [Machine.start]⟩
    · intro l k m l' e; simp [Machine.start] at e
    · intro k x hx; simp [Machine.start, accOf, Acceptor.new, Node.empty] at hx
    · intro n k x hx; simp [Machine.start, accOf, Acceptor.new, Node.empty] at hx
  | step _ st ih => exact ih.step hd hm st

/-! ## Results -/

/-- **Restarts never make a validator contradict itself.** Of any two votes it ever sent in one
instance, one references the other, directly or not. -/
theorem votes_stay_ordered (hd : IdealDigest S.digest) (hm : S.Member) {σ : Machine}
    (h : Reachable S σ) {k : Key} {m m' : Msg} (h1 : (k, m) ∈ σ.sent) (h2 : (k, m') ∈ σ.sent) :
    ∃ d, Built S.graph S.graph.maxDepth d ∧ (∀ e ∈ d, (k, e.msg) ∈ σ.log ++ σ.queue) ∧
      ∃ x ∈ d, ∃ y ∈ d, x.msg = m ∧ y.msg = m' ∧ Ordered x y := by
  have s := h.safe hd hm
  have inLog : ∀ m, (k, m) ∈ σ.sent → (k, m) ∈ σ.log ++ σ.queue := fun m hm =>
    List.mem_append_left _ (List.mem_of_mem_take (s.kept _ hm).2)
  obtain ⟨x, hx, ex⟩ := mem_dag_of_record hd s.written s.ids (inLog m h1)
  obtain ⟨y, hy, ey⟩ := mem_dag_of_record hd s.written s.ids (inLog m' h2)
  exact ⟨_, (accOf_sound _ k).built, fun e he => mem_log he, x, hx, y, hy, ex, ey,
    s.ordered k x hx y hy (ex ▸ (s.kept _ h1).1) (ey ▸ (s.kept _ h2).1)⟩

/-- **A node can always read its own log back.** `Node::new` does not panic on whatever part of the
log a crash leaves. -/
theorem log_is_readable (hd : IdealDigest S.digest) (hm : S.Member) {σ : Machine}
    (h : Reachable S σ) {l l' : List Record} {k : Key} {m : Msg} {s : NodeState} {a : Acceptor}
    (e : σ.log ++ σ.queue = l ++ (k, m) :: l') (hr : Replay S l s) (hs : s.slots k = some a) :
    (a.add S.graph S.me m).isSome = true := by
  refine hr.accepts hm ?_ hs
  have w := (h.safe hd hm).written.take (l.length + 1)
  have : (l ++ (k, m) :: l').take (l.length + 1) = l ++ [(k, m)] := by
    rw [List.take_append]; simp [List.take_of_length_le]
  rw [e, this] at w; exact w

/-- `Dag::evaluate` rejects messages from outside both chains. -/
theorem signer_member {G : Graph} {D : Chain → Nat} {d : DagState} (h : Built G D d) :
    ∀ e ∈ d, ∃ c, G.mem c e.msg.signer = true := by
  induction h with
  | nil => simp
  | @snoc d m info _ _ he ih =>
    intro e hed
    rcases List.mem_append.mp hed with h | h
    · exact ih e h
    · simp only [List.mem_singleton] at h; subst h
      unfold evaluate at he
      split at he
      · simp at he
      · rename_i hm
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true] at hm
        exact hm.elim (fun h => ⟨.A, h⟩) (fun h => ⟨.B, h⟩)

/-- Validators that run this code, one machine per index outside `F`. -/
structure Network (G : Graph) (genesis : Nat) (digest : Key → Nat → Option Ballot → List Nat → Nat)
    (F : Validators) (machine : Nat → Machine) : Prop where
  ideal : IdealDigest digest
  runs : ∀ i, F i = false → (∃ c, G.mem c i = true) → Reachable ⟨G, i, genesis, digest⟩ (machine i)

/-- Messages of instance `k` as a node may receive them: ids are digests, and nobody forges a vote
of a validator that runs this code. -/
def Authentic (F : Validators) (digest : Key → Nat → Option Ballot → List Nat → Nat)
    (machine : Nat → Machine) (k : Key) (messages : List Msg) : Prop :=
  ∀ m ∈ messages, m.id = digest k m.signer m.body m.refs ∧
    (m.body = none → F m.signer = false → (k, m) ∈ (machine m.signer).sent)

/-- **The assumption `Honest` of the agreement theorems holds**, with crashes and restarts. -/
theorem honest_across_restarts {G : Graph} {genesis : Nat}
    {digest : Key → Nat → Option Ballot → List Nat → Nat} {F : Validators} {machine : Nat → Machine}
    (net : Network G genesis digest F machine) {k : Key} {ms ms' : List Msg}
    (ha : Authentic F digest machine k ms) (ha' : Authentic F digest machine k ms') :
    CollisionFree ms ms' ∧ Honest F (run G G.maxDepth ms).dag (run G G.maxDepth ms').dag := by
  have same : ∀ m m' : Msg, m.id = digest k m.signer m.body m.refs →
      m'.id = digest k m'.signer m'.body m'.refs → m.id = m'.id → m = m' := by
    intro m m' h h' e
    obtain ⟨_, a, b, c⟩ := net.ideal _ _ _ _ _ _ _ _ (h.symm.trans (e.trans h'))
    cases m; cases m'; simp_all
  refine ⟨fun m hm m' hm' => same m m' (ha m hm).1 (ha' m' hm').1, ?_⟩
  obtain ⟨b, hb, _⟩ := run_spec G G.maxDepth ms
  obtain ⟨b', hb', _⟩ := run_spec G G.maxDepth ms'
  -- Either node's view of a message matches any other valid view.
  have view : ∀ x, (x ∈ (run G G.maxDepth ms).dag ∨ x ∈ (run G G.maxDepth ms').dag) →
      (x.msg.id = digest k x.msg.signer x.msg.body x.msg.refs ∧
        (x.msg.body = none → F x.msg.signer = false → (k, x.msg) ∈ (machine x.msg.signer).sent)) ∧
      ∀ d, Built G G.maxDepth d →
        (∀ e ∈ d, e.msg.id = digest k e.msg.signer e.msg.body e.msg.refs) →
        ∀ e ∈ d, e.msg = x.msg → Sim e x := by
    rintro x (hx | hx)
    · exact ⟨ha _ (hb x hx), fun d hd ids e he em => hd.sim b
        (fun e he e' he' => same _ _ (ids e he) (ha _ (hb e' he')).1) e he x hx (by rw [em])⟩
    · exact ⟨ha' _ (hb' x hx), fun d hd ids e he em => hd.sim b'
        (fun e he e' he' => same _ _ (ids e he) (ha' _ (hb' e' he')).1) e he x hx (by rw [em])⟩
  intro x y hx hy vx vy hxy hF
  obtain ⟨⟨_, sx⟩, simx⟩ := view x hx
  obtain ⟨⟨_, sy⟩, simy⟩ := view y hy
  simp only [Entry.isVote, Option.isNone_iff_eq_none] at vx vy
  have sx := sx vx hF
  have sy := sy vy (hxy ▸ hF)
  rw [← hxy] at sy
  have member : ∃ c, G.mem c x.msg.signer = true := hx.elim (signer_member b x) (signer_member b' x)
  have r := net.runs _ hF member
  obtain ⟨d, hd, hl, x', hx', y', hy', ex, ey, o⟩ :=
    votes_stay_ordered (S := ⟨G, x.msg.signer, genesis, digest⟩) net.ideal member r sx sy
  have ids := fun e he => (Reachable.safe (S := ⟨G, x.msg.signer, genesis, digest⟩)
    net.ideal member r).ids _ (hl e he)
  have ex' := simx d hd ids x' hx' ex
  have ey' := simy d hd ids y' hy' ey
  rcases o with o | o | o
  · exact .inl (by rw [← ex, ← ey]; exact o)
  · exact .inr (.inl ((ey'.history _).mp (ex ▸ o)))
  · exact .inr (.inr ((ex'.history _).mp (ey ▸ o)))

/-- `HPaxos.self_agreement` without assuming that validators stay honest. -/
theorem self_agreement_across_restarts {G : Graph} (hG : G.Valid) {genesis : Nat}
    {digest : Key → Nat → Option Ballot → List Nat → Nat} {F : Validators} {machine : Nat → Machine}
    (net : Network G genesis digest F machine) {k : Key} {ms ms' : List Msg}
    (ha : Authentic F digest machine k ms) (ha' : Authentic F digest machine k ms')
    {c : Chain} (hf : G.common (G.mem c) F ≤ G.faults c) {b b' : Ballot}
    (h : (run G G.maxDepth ms).decided.get c = some b)
    (h' : (run G G.maxDepth ms').decided.get c = some b') : b.value = b'.value :=
  have a := honest_across_restarts net ha ha'
  self_agreement hG a.1 a.2 hf h h'

/-- `HPaxos.cross_agreement` without assuming that validators stay honest. -/
theorem cross_agreement_across_restarts {G : Graph} (hG : G.Valid) {genesis : Nat}
    {digest : Key → Nat → Option Ballot → List Nat → Nat} {F : Validators} {machine : Nat → Machine}
    (net : Network G genesis digest F machine) {k : Key} {ms ms' : List Msg}
    (ha : Authentic F digest machine k ms) (ha' : Authentic F digest machine k ms')
    (hfa : G.common (G.mem .A) F ≤ G.faults .A) (hfb : G.common (G.mem .B) F ≤ G.faults .B)
    (hfs : G.common G.shared F ≤ G.crossFaults) {b b' : Ballot}
    (h : (run G G.maxDepth ms).decided.get .A = some b)
    (h' : (run G G.maxDepth ms').decided.get .B = some b') : b.value = b'.value :=
  have a := honest_across_restarts net ha ha'
  cross_agreement hG a.1 a.2 hfa hfb hfs h h'

end Restart
