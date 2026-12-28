import Progress.Voting

/-! # A chain within its fault limit keeps deciding -/

namespace Progress
open HPaxos Restart
variable {G : Graph} {X : Chain} {H : Validators} {T : Timing} {R : Run} {start : Nat}

section
variable (S : Stable G X H T R start) (hG : G.Valid)
include S

theorem Stable.member {i : Nat} (hi : H i = true) : ∃ c, G.mem c i = true :=
  ⟨X, (S.members i hi).1⟩

theorem Stable.sub {i : Nat} (hi : H i = true) {t t' : Nat} (hs : start ≤ t) (h : t ≤ t') :
    ∀ e ∈ (R.state i t).node.dag, e ∈ (R.state i t').node.dag := by
  induction h with
  | refl => exact fun _ h => h
  | @step t' ht ih =>
    exact fun e he => (S.acts i hi t' (Nat.le_trans hs ht)).sub e (ih e he)

include hG

theorem Stable.proper {i : Nat} (hi : H i = true) {t : Nat} (hs : start ≤ t) :
    Proper G i (R.state i t) := by
  induction hs with
  | refl => obtain ⟨log, k, h⟩ := S.logs i hi; rw [h]; exact proper_accOf hG log k
  | @step t ht ih => exact (S.acts i hi t ht).proper ih

theorem Stable.upto {i : Nat} (hi : H i = true) {t : Nat} (hs : start ≤ t) :
    Upto (R.round i t) (R.state i t) := by
  induction hs with
  | refl => exact S.rounds i hi
  | @step t ht ih =>
    exact (S.acts i hi t ht).upto (S.proper hG hi ht) fun e he =>
      Nat.le_trans (ih e he) (S.forward i t hi)

/-- Both see the same in a message they both know. -/
theorem Stable.sim {i j : Nat} (hi : H i = true) (hj : H j = true) {t t' : Nat} (hs : start ≤ t)
    (hs' : start ≤ t') {e e' : Entry} (he : e ∈ (R.state i t).node.dag)
    (he' : e' ∈ (R.state j t').node.dag) (h : e.msg = e'.msg) : Sim e e' :=
  (S.proper hG hi hs).sound.built.sim (S.proper hG hj hs').sound.built
    (fun x hx y hy => S.same i j hi hj t t' x hx y hy) e he e' he' (by rw [h])

/-- What every honest validator's vote shows, everybody knows one delay later. -/
theorem Stable.share {b : Ballot} {Q : Entry → Prop} (hQ : ∀ e e', Sim e e' → Q e → Q e') {t : Nat}
    (hs : start ≤ t) (hr : ∀ j, H j = true → b.round ≤ R.round j (t + T.delay))
    (h : ∀ i, H i = true → ∃ e ∈ (R.state i t).node.dag, Own i e ∧ e.info.ballot = b ∧ Q e) :
    ∀ j, H j = true → ∀ i, H i = true → ∃ e ∈ (R.state j (t + T.delay)).node.dag,
      e.msg.signer = i ∧ e.info.ballot = b ∧ Q e := by
  intro j hj i hi
  obtain ⟨e, he, ho, hb, hq⟩ := h i hi
  obtain ⟨e', he', hm⟩ := S.delivered i j hi hj t hs e he ho.1 (hb ▸ hr j hj)
  have sim := S.sim hG hi hj hs (by omega) he he' hm.symm
  exact ⟨e', he', by rw [hm]; exact ho.1, sim.ballot ▸ hb, hQ _ _ sim hq⟩

/-- **A chain keeps deciding.** Once the network is stable, some honest validator of `X` decides, if
none has already. -/
theorem Stable.decides : ∃ t i, start ≤ t ∧ H i = true ∧ (R.state i t).node.decided.get X ≠ none := by
  refine Classical.byContradiction fun hno => ?_
  have hopen : ∀ t, start ≤ t → R.Open H X t := fun t ht i hi => Classical.byContradiction fun h =>
    hno ⟨t, i, ht, hi, h⟩
  obtain ⟨r, lo, hi, hl, hsv, hlo, hlohi, h0, hearly, hlate, hend, hlong⟩ :=
    S.good_round hopen (5 * T.delay + 5)
  -- While it lasts, everyone is in round `r`.
  have inRound : ∀ i, H i = true → ∀ t, hi ≤ t → t < lo + T.length r → R.round i t = r := by
    intro i hi' t h1 h2
    have a := S.mono hi' h1
    have b := hlate i hi'
    have c : ¬ r + 1 ≤ R.round i t := fun h => by have := hend i t hi' (by omega) h; omega
    omega
  -- The moment a validator enters.
  have entry : ∀ i, H i = true → ∃ t, start < t ∧ lo ≤ t ∧ t ≤ hi ∧ R.round i (t - 1) < r ∧
      r ≤ R.round i t := by
    intro i hi'
    have : ∀ n, start + n ≤ hi → (R.round i (start + n) < r) ∨ ∃ t, start < t ∧ t ≤ start + n ∧
        R.round i (t - 1) < r ∧ r ≤ R.round i t := by
      intro n
      induction n with
      | zero => exact fun _ => .inl (h0 i hi')
      | succ n ih =>
        intro hn
        rcases ih (by omega) with h | ⟨t, h1, h2, h3⟩
        · by_cases h' : R.round i (start + (n + 1)) < r
          · exact .inl h'
          · exact .inr ⟨start + (n + 1), by omega, Nat.le_refl _, h, by omega⟩
        · exact .inr ⟨t, h1, by omega, h3⟩
    have e : start + (hi - start) = hi := by omega
    rcases this (hi - start) (by omega) with h | ⟨t, h1, h2, h3, h4⟩
    · rw [e] at h; have := hlate i hi'; omega
    · exact ⟨t, h1, hearly i t hi' (by omega) h4, by omega, h3, h4⟩
  -- The leader proposes.
  obtain ⟨te, e1, e2, e3, e4, e5⟩ := entry _ hl
  have hstay : ∀ s, te ≤ s → s ≤ te + T.length r / 4 + 1 → R.round (T.leader r) s = r := by
    intro s h1 h2
    have a := S.mono hl h1
    have c : ¬ r + 1 ≤ R.round (T.leader r) s := fun h => by
      have := hend _ s hl (by omega) h; omega
    omega
  obtain ⟨a, a', m, v, acts1, hsig, hbody, hrefs, hnew, hval, hadd, acts2⟩ :=
    S.proposes r hl hsv te e1 e4 hstay (hopen _ (by omega))
  let q := te + T.length r / 4
  have hq : te + T.length r / 4 = q := rfl
  rw [hq] at acts1 acts2
  have hqs : start ≤ q := by omega
  let b : Ballot := ⟨r, v⟩
  have pa : Proper G (T.leader r) a := acts1.proper (S.proper hG hl hqs)
  have pa' := pa.add hadd
  obtain ⟨p, hp, hpm, hcov, hfr⟩ := proposal_supported (X := X) (b := b) pa hbody hrefs hnew hval hadd
  have hpL : p ∈ (R.state (T.leader r) (q + 1)).node.dag := acts2.sub p hp
  let old : Nat → Prop := fun x => ∃ e ∈ a.node.dag, e.msg.id = x
  -- What the proposal guarantees to everyone.
  have led : ∀ i, H i = true → ∀ t, start ≤ t → Led X m b old (R.state i t).node.dag := by
    intro i hi' t ht
    refine ⟨hbody, ?_, ?_, ?_⟩
    · intro e he v' hv'
      rw [← hpm]
      exact S.once r hl i _ hi' hl t _ e he p hpL v' v hv' (hpm ▸ hbody)
    · rintro e he hem x ⟨y, hy, rfl⟩
      have sim := S.sim hG hl hi' (by omega) ht hpL he (hpm.trans hem.symm)
      exact (sim.history _).mp (hcov y hy)
    · intro e he hb hr'
      have pe := S.proper hG hi' ht
      have hmem : ∃ c, G.mem c e.msg.signer = true := by
        have := signer_member pe.sound.built e he; exact this
      obtain ⟨info, h1, h2, h3⟩ :=
        evaluate_first pa'.sound.built hmem hp (hpm ▸ hbody) e.msg.id
      have hmsg : (⟨e.msg.id, e.msg.signer, none, [p.msg.id]⟩ : Msg) = e.msg := by
        rw [hpm, ← hr', ← hb]
      rw [hmsg] at h1
      have hnew' : ∀ x ∈ a'.node.dag, x.msg.id ≠ e.msg.id := by
        intro x hx hid
        have hxm := S.same _ i hl hi' _ t x (acts2.sub x hx) e he hid
        obtain ⟨info', _, hd, _⟩ := add_new hadd hnew
        rw [hd] at hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, hyi⟩ := pa.sound.built.inv.refs x hx m.id (by rw [hxm, hr']; simp)
          exact hnew y hy hyi
        · simp only [List.mem_singleton] at hx; subst hx
          simp only at hxm; rw [← hxm, hbody] at hb; cases hb
      have sim := (pa'.sound.built.snoc hnew' h1).sim pe.sound.built (by
        intro x hx y hy hid
        rcases List.mem_append.mp hx with hx | hx
        · exact S.same _ i hl hi' _ t x (acts2.sub x hx) y hy hid
        · simp only [List.mem_singleton] at hx; subst hx
          exact S.same i i hi' hi' t t e he y hy hid)
        ⟨e.msg, info⟩ (by simp) e he rfl
      rw [← sim.fresh X]
      simp only [h3 X]; exact hfr
  -- Validators vote as the leader needs them to.
  have votes : ∀ i, H i = true → ∀ t, hi ≤ t → t < lo + T.length r →
      Votes X i b old (R.state i t) := by
    intro i hi' t h1 h2
    obtain ⟨ti, t1, t2, t3, t4, t5⟩ := entry i hi'
    have base : Votes X i b old (R.state i (ti - 1)) := by
      have up := S.upto hG hi' (t := ti - 1) (by omega)
      refine ⟨fun e he ho => .inr ?_, ?_⟩
      · have he' := S.sub hi' (by omega) (show ti - 1 ≤ hi by omega) e he
        have hrd := inRound _ hl (hi + T.delay) (by omega) (by omega)
        obtain ⟨x, hx, hxm⟩ := S.delivered i _ hi' hl hi (by omega) e he' ho.1
          (by have := up e he; omega)
        exact ⟨x, acts1.sub x (S.sub hl (by omega) (show hi + T.delay ≤ q by omega) x hx),
          by rw [hxm]⟩
      · rintro ⟨e, he, _, hb⟩
        have := up e he
        rw [hb] at this
        have : b.round = r := rfl
        omega
    have go : ∀ n, ti - 1 + n < lo + T.length r → Votes X i b old (R.state i (ti - 1 + n)) := by
      intro n
      induction n with
      | zero => exact fun _ => base
      | succ n ih =>
        intro hn
        have hs : start ≤ ti - 1 + n := by omega
        have ac := S.acts i hi' (ti - 1 + n) hs
        have hrd : R.round i (ti - 1 + n + 1) = b.round := by
          have a := S.mono hi' (show ti ≤ ti - 1 + n + 1 by omega)
          have c : ¬ r + 1 ≤ R.round i (ti - 1 + n + 1) := fun h => by
            have := hend i _ hi' (by omega) h; omega
          show _ = r
          omega
        rw [hrd] at ac
        have up := S.upto hG hi' hs
        have hle := S.forward i (ti - 1 + n) hi'
        exact ac.votes (S.member hi') (S.proper hG hi' hs)
          (fun e he => by have := up e he; omega) (led i hi' _ (by omega)) (ih (by omega))
    have := go (t - (ti - 1)) (by omega)
    rwa [show ti - 1 + (t - (ti - 1)) = t by omega] at this
  -- Once the proposal has arrived, everyone has voted.
  have voted : ∀ i, H i = true → ∀ t, q + 1 + T.delay ≤ t → t < lo + T.length r →
      ∃ e ∈ (R.state i t).node.dag, Own i e ∧ e.info.ballot = b ∧ ∀ c k, 1 ≤ k →
        k ≤ depthIn G G.maxDepth c b.value ((R.state i t).node.dag.filter (·.info.ballot == b)) →
        k ≤ e.info.depth.get c := by
    intro i hi' t h1 h2
    have hrd := inRound i hi' t (by omega) h2
    have pb := ballot_of_proposal (S.proper hG hl (t := q + 1) (by omega)).sound.built hpL
      (hpm ▸ hbody)
    have hrd' := inRound i hi' (q + 1 + T.delay) (by omega) (by omega)
    obtain ⟨x, hx, hxm⟩ := S.delivered _ i hl hi' (q + 1) (by omega) p hpL (by rw [hpm, hsig])
      (by rw [pb, hrd']; exact Nat.le_refl r)
    have up := S.upto hG hi' (t := t) (by omega)
    rw [hrd] at up
    have pr := S.prompt i hi' t (by omega)
    rw [hrd] at pr
    exact must_vote (b := b) (S.member hi') (S.proper hG hi' (by omega)) up
      (led i hi' t (by omega)) (votes i hi' t (by omega) h2)
      ⟨x, S.sub hi' (by omega) h1 x hx, hxm.trans hpm⟩ pr
  have rounds : ∀ t, hi ≤ t → t + T.delay < lo + T.length r → ∀ j, H j = true →
      b.round ≤ R.round j (t + T.delay) := by
    intro t h1 h2 j hj
    rw [inRound j hj _ (by omega) h2]; exact Nat.le_refl r
  have supports : ∀ j, H j = true → ∀ i, H i = true →
      ∃ e ∈ (R.state j (q + 1 + T.delay + T.delay)).node.dag,
        e.msg.signer = i ∧ e.info.ballot = b ∧ e.info.fresh.get X = true := by
    refine S.share hG (Q := fun e => e.info.fresh.get X = true)
      (fun e e' s h => (s.fresh X) ▸ h) (by omega) (rounds _ (by omega) (by omega)) ?_
    intro i hi'
    obtain ⟨e, he, ho, hb, _⟩ := voted i hi' _ (Nat.le_refl _) (by omega)
    exact (votes i hi' _ (by omega) (by omega)).2 ⟨e, he, ho, hb⟩
  -- Each further delay adds one level of proof.
  have hM := G.maxDepth_le X
  have climb : ∀ k, 1 ≤ k → k ≤ G.maxDepth X → ∀ i, H i = true →
      ∃ e ∈ (R.state i (q + 1 + T.delay + k * T.delay)).node.dag,
        Own i e ∧ e.info.ballot = b ∧ k ≤ e.info.depth.get X := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkM i hi'
      have hmul : (k + 1) * T.delay = k * T.delay + T.delay := Nat.succ_mul _ _
      have hkle : k * T.delay ≤ 1 * T.delay := Nat.mul_le_mul_right _ (by omega)
      have hone : 1 * T.delay = T.delay := Nat.one_mul _
      have hle : q + 1 + T.delay + (k + 1) * T.delay < lo + T.length r := by omega
      obtain ⟨e, he, ho, hb, hd⟩ := voted i hi' (q + 1 + T.delay + (k + 1) * T.delay) (by omega) hle
      refine ⟨e, he, ho, hb, hd X (k + 1) (by omega) ?_⟩
      refine depth_of_quorums (S.quorum _) (by omega) hkM fun j hj1 hj2 x hx => ?_
      by_cases ej : j = 1
      · subst ej
        obtain ⟨y, hy, h1, h2, h3⟩ := supports i hi' x hx
        exact ⟨y, S.sub hi' (by omega) (by omega) y hy, h1, h2, by simpa [counts] using h3⟩
      · obtain ⟨y, hy, h1, h2, h3⟩ := S.share hG (Q := fun e => k ≤ e.info.depth.get X)
          (fun e e' s h => (s.depth X) ▸ h) (t := q + 1 + T.delay + k * T.delay) (by omega)
          (rounds _ (by omega) (by omega)) (ih (by omega) (by omega)) i hi' x hx
        refine ⟨y, by rw [hmul, ← Nat.add_assoc]; exact hy, h1, h2, ?_⟩
        simp only [counts, ej, ite_false, decide_eq_true_eq]; omega
  -- A quorum at full depth is a decision.
  have hMp := G.maxDepth_pos X
  have hmul : G.maxDepth X * T.delay ≤ 2 * T.delay := Nat.mul_le_mul_right _ hM
  have final := S.share hG (Q := fun e => G.maxDepth X ≤ e.info.depth.get X)
    (fun e e' s h => (s.depth X) ▸ h) (by omega) (rounds _ (by omega) (by omega))
    (climb _ hMp (Nat.le_refl _))
  refine (S.proper hG hl (t := q + 1 + T.delay + G.maxDepth X * T.delay + T.delay)
    (by omega)).decided X b ⟨H, S.quorum _, fun i hi' => ?_⟩
    (hopen (q + 1 + T.delay + G.maxDepth X * T.delay + T.delay) (by omega) _ hl)
  obtain ⟨e, he, h1, h2, h3⟩ := final _ hl i hi'
  exact ⟨e, he, h1, h2, h3⟩

end

/-- What `Node` does for validators that are behind: whatever a validator knew when it decided
reaches everybody in the end. -/
def CatchUp (H : Validators) (X : Chain) (R : Run) (start : Nat) : Prop :=
  ∀ i j, H i = true → H j = true → ∀ t, start ≤ t → (R.state i t).node.decided.get X ≠ none →
    ∀ e ∈ (R.state i t).node.dag, ∃ t', start ≤ t' ∧ ∃ e' ∈ (R.state j t').node.dag, e'.msg = e.msg

/-- **Everybody decides.** Every honest validator of `X` does, in the end. -/
theorem Stable.everyone_decides (S : Stable G X H T R start) (hG : G.Valid)
    (hc : CatchUp H X R start) :
    ∀ j, H j = true → ∃ t, start ≤ t ∧ (R.state j t).node.decided.get X ≠ none := by
  intro j hj
  obtain ⟨t, i, ht, hi, hd⟩ := S.decides hG
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hd
  -- One moment when `j` knows all of it.
  have all : ∀ l : List Entry, (∀ e ∈ l, e ∈ (R.state i t).node.dag) → ∃ t', start ≤ t' ∧
      ∀ e ∈ l, ∃ e' ∈ (R.state j t').node.dag, e'.msg = e.msg := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨start, Nat.le_refl _, by simp⟩
    | cons x l ih =>
      intro hl
      obtain ⟨t1, h1, h2⟩ := ih fun e he => hl e (by simp [he])
      obtain ⟨t2, h3, y, hy, hyx⟩ := hc i j hi hj t ht hd x (hl x (by simp))
      refine ⟨max t1 t2, by omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨y, S.sub hj h3 (by omega) y hy, hyx⟩
      · obtain ⟨z, hz, hze⟩ := h2 e he
        exact ⟨z, S.sub hj h1 (by omega) z hz, hze⟩
  obtain ⟨t', ht', h⟩ := all _ fun _ h => h
  obtain ⟨s, hs, hsP⟩ := (S.proper hG hi ht).reason X b hb
  refine ⟨t', ht', (S.proper hG hj ht').decided X b ⟨s, hs, fun k hk => ?_⟩⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := hsP k hk
  obtain ⟨y, hy, hyx⟩ := h x hx
  have sim := S.sim hG hi hj ht ht' hx hy hyx.symm
  exact ⟨y, hy, by rw [hyx]; exact h1, sim.ballot ▸ h2, (sim.depth X) ▸ h3⟩

/-! ## Leaders -/

/-- `Node::leader` with `n` validators. -/
def leaderAt (n height round : Nat) : Nat := (height + round) % n

def _root_.HPaxos.Chain.index : Chain → Nat
  | .A => 0
  | .B => 1

/-- The chain that the leader serves in `Node::propose`, while both are undecided. -/
def servesAt (n : Nat) (X : Chain) (round : Nat) : Prop := (round / n + round % n) % 2 = X.index

/-- `rotates` holds for the leaders in `Node`: every validator serves either chain again and again. -/
theorem leaders_rotate {n i : Nat} (hi : i < n) (height : Nat) (X : Chain) :
    ∀ m, ∃ r, m ≤ r ∧ leaderAt n height r = i ∧ servesAt n X r := by
  intro m
  have hn : 0 < n := by omega
  let c := (i + (n - height % n)) % n
  have hcn : c < n := Nat.mod_lt _ hn
  have hlead : (height + c) % n = i := by
    have h1 : height % n < n := Nat.mod_lt _ hn
    show (height + (i + (n - height % n)) % n) % n = i
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
    have : height % n + (i + (n - height % n)) = i + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  let k := 2 * m + (c + X.index) % 2
  refine ⟨c + n * k, ?_, ?_, ?_⟩
  · have : 1 * k ≤ n * k := Nat.mul_le_mul_right _ hn
    omega
  · show (height + (c + n * k)) % n = i
    rw [← Nat.add_assoc, Nat.add_mul_mod_self_left, hlead]
  · show ((c + n * k) / n + (c + n * k) % n) % 2 = X.index
    rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hcn,
      Nat.mod_eq_of_lt hcn]
    have : X.index ≤ 1 := by cases X <;> simp [Chain.index]
    omega

end Progress
