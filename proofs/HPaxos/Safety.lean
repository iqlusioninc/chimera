import HPaxos.Graph

/-!
# Agreement

The argument, over any message history that obeys the vote rules (`History`). `Dag.lean` shows
that histories built by the algorithm in `dag.rs` obey them.
-/

namespace HPaxos

/-- `Ballot` in `dag.rs`: ordered by round, then value. -/
structure Ballot where
  round : Nat
  value : Nat
deriving DecidableEq, Repr

namespace Ballot

def lt (a b : Ballot) : Bool :=
  decide (a.round < b.round) || (decide (a.round = b.round) && decide (a.value < b.value))

instance : LT Ballot := ⟨fun a b => a.lt b = true⟩
instance : LE Ballot := ⟨fun a b => a.lt b = true ∨ a = b⟩

theorem lt_def {a b : Ballot} :
    a < b ↔ a.round < b.round ∨ (a.round = b.round ∧ a.value < b.value) := by
  show a.lt b = true ↔ _
  simp [lt]

theorem le_def {a b : Ballot} : a ≤ b ↔ a < b ∨ a = b := Iff.rfl

theorem lt_irrefl (a : Ballot) : ¬a < a := by simp [lt_def]

theorem lt_of_lt_of_le {a b c : Ballot} (h : a < b) (h' : b ≤ c) : a < c := by
  rcases h' with h' | rfl
  · have h' : b < c := h'
    rw [lt_def] at *; omega
  · exact h

theorem lt_of_le_of_lt {a b c : Ballot} (h : a ≤ b) (h' : b < c) : a < c := by
  rcases h with h | rfl
  · exact lt_of_lt_of_le h (.inl h')
  · exact h'

theorem le_trans {a b c : Ballot} (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by
  rcases h with h | rfl
  · exact .inl (lt_of_lt_of_le h h')
  · exact h'

theorem le_refl (a : Ballot) : a ≤ a := .inr rfl

theorem lt_or_ge (a b : Ballot) : a < b ∨ b ≤ a := by
  by_cases h : a = b
  · exact .inr (.inr h.symm)
  · by_cases h' : a < b
    · exact .inl h'
    · right; left; show b < a
      rw [lt_def] at *
      have : ¬(a.round = b.round ∧ a.value = b.value) := fun e => h (by cases a; cases b; simp_all)
      omega

theorem le_antisymm {a b : Ballot} (h : a ≤ b) (h' : b ≤ a) : a = b := by
  rcases h with h | h
  · exact absurd (lt_of_lt_of_le h h') (lt_irrefl a)
  · exact h

theorem wf : WellFounded (fun a b : Ballot => a < b) := by
  have : WellFounded (Prod.Lex (· < ·) (· < ·) : Nat × Nat → Nat × Nat → Prop) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine Subrelation.wf (r := InvImage _ fun b : Ballot => (b.round, b.value)) ?_
    (InvImage.wf _ this)
  intro a b h
  rw [lt_def] at h
  simp only [InvImage, Prod.lex_def]
  exact h

end Ballot

/-- Some quorum of `c` for value `v` consists of validators with property `P`. -/
def Quorate (G : Graph) (c : Chain) (v : Nat) (P : Nat → Prop) : Prop :=
  ∃ s : Validators, G.isQuorum c v s = true ∧ ∀ i, s i = true → P i

/-- A set `W` of messages, what each one proves, and the rules relating them. `past x m` means
that `m` references `x`, directly or not. -/
structure History (G : Graph) where
  W : Nat → Prop
  past : Nat → Nat → Prop
  signer : Nat → Nat
  vote : Nat → Prop
  bal : Nat → Ballot
  caught : Nat → Validators
  fresh : Chain → Nat → Prop
  depth : Chain → Nat → Nat
  closed : ∀ {x m}, W m → past x m → W x
  trans : ∀ {x y m}, W m → past y m → past x y → past x m
  irrefl : ∀ {m}, W m → ¬past m m
  mono : ∀ {x m}, W m → past x m → bal x ≤ bal m
  vote_ballot : ∀ {m}, W m → vote m → ∃ x, past x m ∧ bal x = bal m
  caught_iff : ∀ {m i}, W m → (caught m i = true ↔ ∃ x y, past x m ∧ past y m ∧ vote x ∧ vote y ∧
    signer x = i ∧ signer y = i ∧ x ≠ y ∧ ¬past x y ∧ ¬past y x)
  fresh_vote : ∀ {c m}, W m → fresh c m → vote m
  fresh_first : ∀ {c m x y}, W m → fresh c m → past x m → past y m → bal x = bal m →
    bal y = bal m → x = y
  fresh_binding : ∀ {c m z d}, W m → fresh c m → past z m → 1 ≤ depth d z →
    G.connected c d (caught m) = true → ∃ z' d', past z' m ∧ 1 ≤ depth d' z' ∧
      G.connected c d' (caught m) = true ∧ bal z ≤ bal z' ∧ (bal z').value = (bal m).value
  depth_vote : ∀ {c m}, W m → 1 ≤ depth c m → vote m
  depth_one : ∀ {c m}, W m → 1 ≤ depth c m →
    Quorate G c (bal m).value fun i => ∃ x, past x m ∧ signer x = i ∧ bal x = bal m ∧ fresh c x
  depth_two : ∀ {c m}, W m → 2 ≤ depth c m →
    Quorate G c (bal m).value fun i => ∃ x, past x m ∧ signer x = i ∧ bal x = bal m ∧ 1 ≤ depth c x

namespace History
variable {G : Graph} (H : History G)

/-- Two messages where at least one references the other. -/
def Ordered (x y : Nat) : Prop := x = y ∨ H.past x y ∨ H.past y x

/-- Validators outside `F` never sign two votes that ignore each other. -/
def Honest (F : Validators) : Prop :=
  ∀ x y, H.W x → H.W y → H.vote x → H.vote y → H.signer x = H.signer y →
    F (H.signer x) = false → H.Ordered x y

/-- A quorum of `c` reached the deciding depth in ballot `b`. -/
def Decides (c : Chain) (b : Ballot) : Prop :=
  Quorate G c b.value fun i => ∃ x, H.W x ∧ H.signer x = i ∧ H.bal x = b ∧ G.maxDepth c ≤ H.depth c x

variable {H}

/-- An honest signer's earlier vote is in the past of its vote in a higher ballot. -/
theorem past_of_ordered {x w : Nat} (hx : H.W x) (h : H.Ordered x w)
    (hb : H.bal x < H.bal w) : H.past x w := by
  rcases h with rfl | h | h
  · exact absurd hb (Ballot.lt_irrefl _)
  · exact h
  · exact absurd (Ballot.lt_of_lt_of_le hb (H.mono hx h)) (Ballot.lt_irrefl _)

/-- Attesting messages before a first vote belong to strictly lower ballots. -/
theorem lt_of_past_first {c d : Chain} {z w : Nat} (hw : H.W w) (hf : H.fresh c w)
    (hz : H.past z w) (hd : 1 ≤ H.depth d z) : H.bal z < H.bal w := by
  rcases Ballot.le_def.mp (H.mono hw hz) with h | h
  · exact h
  · have hzW := H.closed hw hz
    obtain ⟨u, hu, hub⟩ := H.vote_ballot hzW (H.depth_vote hzW hd)
    have := H.fresh_first hw hf (H.trans hw hz hu) hz (hub.trans h) h
    subst this
    exact absurd hu (H.irrefl hzW)

/-- If a quorum of `X` attested ballot `b` within `S`, and the chains stay connected given every
fault visible in `S`, then nothing in `S` attests another value in a later ballot, for either
chain. `S` is either everything or one message's past. -/
theorem attested_value_sticks (hG : G.Valid) {X : Chain} {S : Nat → Prop} {C : Validators}
    {b : Ballot} (hSW : ∀ {x}, S x → H.W x) (hS : ∀ {x m}, S m → H.past x m → S x)
    (hord : ∀ {x y}, S x → S y → H.vote x → H.vote y → H.signer x = H.signer y →
      C (H.signer x) = false → H.Ordered x y)
    (hcaught : ∀ {w}, S w → ∀ i, H.caught w i = true → C i = true)
    (hconn : G.connected X X.other C = true)
    (hq : Quorate G X b.value fun i => ∃ x, S x ∧ H.signer x = i ∧ H.bal x = b ∧ 1 ≤ H.depth X x) :
    ∀ z d, S z → 1 ≤ H.depth d z → b ≤ H.bal z → (H.bal z).value = b.value := by
  have hconn' : ∀ d, G.connected X d C = true := fun d => by
    by_cases h : d = X
    · subst h; exact G.connected_self (G.connected_within hconn)
    · have : d = X.other := by cases d <;> cases X <;> simp_all [Chain.other]
      exact this ▸ hconn
  suffices ∀ k z d, H.bal z = k → S z → 1 ≤ H.depth d z → b ≤ k → k.value = b.value from
    fun z d => this _ z d rfl
  intro k
  induction k using Ballot.wf.induction with
  | _ k ih =>
    intro z d hk hz hd hb
    rcases Ballot.le_def.mp hb with hlt | rfl
    case inr => rfl
    -- Quorums of both chains for the same value need not meet.
    by_cases hne : k.value = b.value
    case pos => exact hne
    obtain ⟨s, hs, hsP⟩ := hq
    obtain ⟨t, ht, htP⟩ := H.depth_one (hSW hz) hd
    obtain ⟨i, hi, hi', hiC⟩ := G.connected_intersect hG (by rw [hk]; exact Ne.symm hne) hs ht (hconn' d)
    obtain ⟨x, hx, hxi, hxb, hxd⟩ := hsP i hi
    obtain ⟨w, hwz, hwi, hwb, hwf⟩ := htP i hi'
    have hw := hS hz hwz
    have hxw : H.past x w := past_of_ordered (hSW hx)
      (hord hx hw (H.depth_vote (hSW hx) hxd) (H.fresh_vote (hSW hw) hwf)
        (hxi.trans hwi.symm) (hxi ▸ hiC)) (by rw [hxb, hwb, hk]; exact hlt)
    have hc := G.connected_anti (hcaught hw) (G.connected_symm (hconn' d))
    obtain ⟨z', d', hz', hd', _, hle, hval⟩ := H.fresh_binding (hSW hw) hwf hxw hxd hc
    have hlt' := lt_of_past_first (hSW hw) hwf hz' hd'
    rw [hwb, hk] at hlt' hval
    rw [← hval]
    exact ih _ hlt' z' d' rfl (hS hw hz') hd' (hxb ▸ hle)

theorem caught_faulty {F : Validators} (hF : H.Honest F) {m : Nat} (hm : H.W m) (i : Nat)
    (h : H.caught m i = true) : F i = true := by
  obtain ⟨x, y, hx, hy, vx, vy, rfl, sy, hne, h1, h2⟩ := (H.caught_iff hm).mp h
  cases hf : F (H.signer x)
  · rcases hF x y (H.closed hm hx) (H.closed hm hy) vx vy sy.symm hf with h | h | h
    · exact absurd h hne
    · exact absurd h h1
    · exact absurd h h2
  · rfl

/-- After chain `X` decides in ballot `b`, no later ballot attests another value for `X`. -/
theorem decided_value_sticks (hG : G.Valid) {F : Validators} (hF : H.Honest F) {X : Chain}
    (hX : G.within X F = true) {b : Ballot} (hb : H.Decides X b) :
    ∀ m, H.W m → 1 ≤ H.depth X m → b ≤ H.bal m → (H.bal m).value = b.value := by
  have hD := G.maxDepth_pos X
  have hD' := G.maxDepth_le X
  obtain ⟨s, hs, hsP⟩ := hb
  rcases (show G.maxDepth X = 1 ∨ G.maxDepth X = 2 by omega) with h1 | h2
  · -- No tolerated fault separates the chains, so everything is connected.
    intro m hm hd
    exact attested_value_sticks hG (S := H.W) (C := F) id H.closed (hF _ _) (caught_faulty hF)
      (G.connected_of_maxDepth_one h1 hX)
      ⟨s, hs, fun i hi => by
        obtain ⟨x, a, b, c, d⟩ := hsP i hi; exact ⟨x, a, b, c, by omega⟩⟩ m X hm hd
  · suffices ∀ k m, H.bal m = k → H.W m → 1 ≤ H.depth X m → b ≤ k → k.value = b.value from
      fun m => this _ m rfl
    intro k
    induction k using Ballot.wf.induction with
    | _ k ih =>
      intro m hk hm hd hle
      rcases Ballot.le_def.mp hle with hlt | rfl
      case inr => rfl
      obtain ⟨t, ht, htP⟩ := H.depth_one hm hd
      obtain ⟨i, hi, hi', hiF⟩ := G.quorums_intersect hG hs ht hX
      obtain ⟨x, hx, hxi, hxb, hxd⟩ := hsP i hi
      obtain ⟨y, hym, hyi, hyb, hyf⟩ := htP i hi'
      have hy := H.closed hm hym
      have hxy : H.past x y := past_of_ordered hx
        (hF x y hx hy (H.depth_vote (c := X) hx (by omega)) (H.fresh_vote hy hyf) (hxi.trans hyi.symm)
          (hxi ▸ hiF)) (by rw [hxb, hyb, hk]; exact hlt)
      have hself := G.connected_self (G.within_anti (caught_faulty hF hy) hX)
      obtain ⟨z, d, hz, hzd, hzc, hle', hval⟩ :=
        H.fresh_binding (d := X) hy hyf hxy (by omega) hself
      rw [hxb] at hle'
      have hlt' := lt_of_past_first hy hyf hz hzd
      rw [hyb, hk] at hlt' hval
      rw [← hval]
      by_cases hdX : d = X
      · subst hdX
        exact ih _ hlt' z rfl (H.closed hy hz) hzd hle'
      · -- The partner attested the value. `y` still counts it as connected, and `x` shows `y`
        -- a whole quorum of `X` supporting `b`.
        have : d = X.other := by cases d <;> cases X <;> simp_all [Chain.other]
        subst this
        obtain ⟨r, hr, hrP⟩ := H.depth_two hx (by omega : 2 ≤ H.depth X x)
        rw [hxb] at hr
        refine attested_value_sticks hG (S := fun u => H.past u y) (C := H.caught y)
          (H.closed hy) (fun a b => H.trans hy a b) ?_ ?_ hzc ?_ z _ hz hzd hle'
        · intro u v hu hv vu vv huv hc
          apply Classical.byContradiction
          intro hn
          have : H.caught y (H.signer u) = true := (H.caught_iff hy).mpr
            ⟨u, v, hu, hv, vu, vv, rfl, huv.symm, fun e => hn (.inl e), fun e => hn (.inr (.inl e)),
              fun e => hn (.inr (.inr e))⟩
          simp [this] at hc
        · intro w hw j hj
          obtain ⟨u, v, hu, hv, rest⟩ := (H.caught_iff (H.closed hy hw)).mp hj
          exact (H.caught_iff hy).mpr ⟨u, v, H.trans hy hw hu, H.trans hy hw hv, rest⟩
        · refine ⟨r, hr, fun j hj => ?_⟩
          obtain ⟨u, hu, hus, hub, hud⟩ := hrP j hj
          exact ⟨u, H.trans hy hxy hu, hus, hub.trans hxb, hud⟩

theorem Decides.attests (hG : G.Valid) {X : Chain} {b : Ballot} (h : H.Decides X b) :
    ∃ m, H.W m ∧ H.bal m = b ∧ 1 ≤ H.depth X m := by
  obtain ⟨s, hs, hsP⟩ := h
  obtain ⟨i, hi⟩ := G.quorum_nonempty hG hs
  obtain ⟨m, hm, _, hb, hd⟩ := hsP i hi
  have := G.maxDepth_pos X
  exact ⟨m, hm, hb, by omega⟩

/-- A chain within its own fault limit never decides two values. -/
theorem self_agreement (hG : G.Valid) {F : Validators} (hF : H.Honest F) {X : Chain}
    (hX : G.within X F = true) {b b' : Ballot} (h : H.Decides X b) (h' : H.Decides X b') :
    b.value = b'.value := by
  rcases Ballot.lt_or_ge b b' with hl | hl
  · obtain ⟨m, hm, rfl, hd⟩ := h'.attests hG
    exact (decided_value_sticks hG hF hX h m hm hd (.inl hl)).symm
  · obtain ⟨m, hm, rfl, hd⟩ := h.attests hG
    exact decided_value_sticks hG hF hX h' m hm hd hl

/-- Two chains connected under the real faults decide the same value. -/
theorem cross_agreement (hG : G.Valid) {F : Validators} (hF : H.Honest F)
    (hAB : G.connected .A .B F = true) {b b' : Ballot} (h : H.Decides .A b)
    (h' : H.Decides .B b') : b.value = b'.value := by
  have key : ∀ {X : Chain} {b b' : Ballot}, G.connected X X.other F = true → H.Decides X b →
      H.Decides X.other b' → b ≤ b' → b'.value = b.value := by
    intro X b b' hc h h' hle
    obtain ⟨m, hm, rfl, hd⟩ := h'.attests hG
    obtain ⟨s, hs, hsP⟩ := h
    have hD := G.maxDepth_pos X
    exact attested_value_sticks hG (S := H.W) (C := F) id H.closed (hF _ _) (caught_faulty hF) hc
      ⟨s, hs, fun i hi => by
        obtain ⟨x, a, b, c, d⟩ := hsP i hi; exact ⟨x, a, b, c, by omega⟩⟩ m _ hm hd hle
  rcases Ballot.lt_or_ge b b' with hl | hl
  · exact (key (X := .A) hAB h h' (.inl hl)).symm
  · exact key (X := .B) (G.connected_symm hAB) h' h hl

end History
end HPaxos
