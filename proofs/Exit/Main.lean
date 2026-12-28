import Exit.Model
import HPaxos.Main
import Merge.Main

/-!
# Chains that settle merges themselves still agree, and can always finish

`Inv` says who decided what one chain has applied and the other has not. That was the lane, except
right on top of a chain B that gave up its say: there, chain A may have aborted.
-/

namespace Exit
open HPaxos (Chain)
variable {V : Type}

/-! ## Lists that only grow -/

theorem suffix_split {l p : List V} (h : p <:+ l) (ne : p.length < l.length) :
    ∃ xs v, l = xs ++ v :: p := by
  obtain ⟨ys, rfl⟩ := h
  have : ys ≠ [] := by rintro rfl; simp at ne
  exact ⟨ys.dropLast, ys.getLast this, by
    rw [← List.singleton_append, ← List.append_assoc, List.dropLast_concat_getLast this]⟩

theorem cons_suffix {l xs p : List V} {v : V} (h : l = xs ++ v :: p) : v :: p <:+ l := ⟨xs, h.symm⟩

theorem suffix_length {l l' : List V} (h : l <:+ l') : l.length ≤ l'.length := h.length_le

/-- Nothing is above the whole list. -/
theorem no_room {l l' xs p : List V} {v : V} (h : l = xs ++ v :: p) (hp : l' <:+ p)
    (le : l.length ≤ l'.length) : False := by
  have := suffix_length hp
  subst h; simp at le; omega

/-- Two lists that share `x` and have the same on top of anything longer agree as far as both go. -/
theorem both_grow {x : List V} (xs : List V) {y : List V} (hy : x <:+ y)
    (same : ∀ us us' p v v', xs ++ x = us ++ v :: p → y = us' ++ v' :: p → x <:+ p → v = v') :
    xs ++ x <:+ y ∨ y <:+ xs ++ x := by
  induction xs with
  | nil => exact .inl hy
  | cons v xs ih =>
    have ih := ih fun us us' p w w' h h' hx => same (v :: us) us' p w w' (by simp [h]) h' hx
    rcases ih with h | h
    · rcases Nat.lt_or_ge (xs ++ x).length y.length with lt | ge
      · obtain ⟨us', v', e⟩ := suffix_split h lt
        have := same [] us' (xs ++ x) v v' rfl e (List.suffix_append ..)
        subst this
        exact .inl ⟨us', by simp [e]⟩
      · have e := h.eq_of_length_le ge
        exact .inr (by rw [← e]; exact List.suffix_cons ..)
    · exact .inr (h.trans (List.suffix_cons ..))

/-- An entry of a longer list is above the shorter one, or in it. -/
theorem split_old {l l' xs p : List V} {v : V} (h : l <:+ l') (e : l' = xs ++ v :: p) :
    l <:+ p ∨ ∃ us, l = us ++ v :: p := by
  have hv := cons_suffix e
  rcases Nat.lt_or_ge p.length l.length with lt | ge
  · obtain ⟨us, h⟩ := List.suffix_of_suffix_length_le hv h (by simp only [List.length_cons]; omega)
    exact .inr ⟨us, h.symm⟩
  · exact .inl (List.suffix_of_suffix_length_le h ((List.suffix_cons ..).trans hv) ge)

variable [DecidableEq V]

/-- What the lane part of a block can do. -/
theorem settle_cases {s t : Lane V} {history : List V} {height : Nat}
    (h : s.settle history height = some t) :
    t = s ∨ s.yielded = false ∧ t.yielded = false ∧ s.applied <:+ t.applied ∧
      t.applied <:+ history := by
  unfold Lane.settle at h
  split at h
  · simp only [Option.some.injEq] at h; exact .inl h.symm
  · split at h
    · simp at h
    · rename_i _ hn
      simp only [not_or, Bool.not_eq_true, Decidable.not_not] at hn
      obtain ⟨h1, h2, h3, h4⟩ := hn
      simp only [Option.some.injEq] at h
      subst h
      refine .inr ⟨h3, h3, ?_, List.drop_suffix ..⟩
      have hs : s.applied <:+ history := by rw [← h4]; exact List.drop_suffix ..
      exact List.suffix_of_suffix_length_le hs (List.drop_suffix ..) (by simp; omega)

theorem execute_some {rule : Rule V} {giveUp : Nat} {c : Chain} {opened : Option Nat} {time : Nat}
    {s t : Lane V} {history : List V} {b : Block V}
    (h : execute rule giveUp c opened time s history b = some t) :
    (∃ e, b.exit = some e ∧ rule giveUp c opened time s e = some t) ∨
      s.settle history t.applied.length = some t := by
  unfold execute at h
  cases hb : b.exit with
  | some e =>
    simp only [hb] at h
    split at h
    · exact .inl ⟨e, rfl, h⟩
    · simp at h
  | none =>
    simp only [hb] at h
    split at h
    · rename_i hc
      have e : b.claims = t := Option.some.inj (hc.symm.trans h)
      exact .inr (e ▸ h)
    · simp at h

/-! ## The invariant -/

/-- The lane agrees with itself, for one chain and across both. -/
def Agrees (lane : Chain → List V → V → Prop) : Prop :=
  ∀ c c' below v v', lane c below v → lane c' below v' → v = v'

structure Inv (lane : Chain → List V → V → Prop) (w : World V) : Prop where
  comparable : (w.now .A).applied <:+ (w.now .B).applied ∨ (w.now .B).applied <:+ (w.now .A).applied
  a_decides : (w.now .A).yielded = false
  from_a : ∀ xs v p, (w.now .A).applied = xs ++ v :: p → (w.now .B).applied <:+ p →
    lane .A p v ∨ p = (w.now .B).applied ∧ (w.now .B).yielded = true
  from_b : ∀ xs v p, (w.now .B).applied = xs ++ v :: p → (w.now .A).applied <:+ p → lane .B p v
  grows : ∀ c, ∀ s ∈ w.past c, s.applied <:+ (w.now c).applied
  noted : ∀ c, w.now c ∈ w.past c
  /-- Whenever chain B gave up its say, it still waits, or chain A has decided. -/
  asked : ∀ s ∈ w.past .B, s.yielded = true →
    s.applied = (w.now .B).applied ∧ (w.now .B).yielded = true ∨
      s.applied <:+ (w.now .A).applied ∧ s.applied.length < (w.now .A).applied.length

omit [DecidableEq V] in
theorem Inv.start (lane : Chain → List V → V → Prop) : Inv lane World.start := by
  constructor <;> simp [World.start]

section Step
variable {lane : Chain → List V → V → Prop} {w : World V}

omit [DecidableEq V] in
theorem put_grows {c : Chain} {t : Lane V} (h : ∀ c, ∀ s ∈ w.past c, s.applied <:+ (w.now c).applied)
    (more : (w.now c).applied <:+ t.applied) :
    ∀ c', ∀ s ∈ (w.put c t).past c', s.applied <:+ ((w.put c t).now c').applied := by
  intro c' s hs
  by_cases e : c' = c
  · subst e
    simp only [World.put, ite_true, List.mem_cons] at hs ⊢
    rcases hs with rfl | hs
    · exact List.suffix_refl _
    · exact (h _ s hs).trans more
  · simp only [World.put, e, ite_false] at hs ⊢
    exact h _ s hs

omit [DecidableEq V] in
theorem put_noted {c : Chain} {t : Lane V} (h : ∀ c, w.now c ∈ w.past c) :
    ∀ c', (w.put c t).now c' ∈ (w.put c t).past c' := by
  intro c'
  by_cases e : c' = c
  · subst e; simp [World.put]
  · simpa [World.put, e] using h c'

omit [DecidableEq V] in
/-- Chain A applies more. -/
theorem Inv.put_a (I : Inv lane w) {t : Lane V} (more : (w.now .A).applied <:+ t.applied)
    (ny : t.yielded = false)
    (cmp : t.applied <:+ (w.now .B).applied ∨ (w.now .B).applied <:+ t.applied)
    (new : ∀ xs v p, t.applied = xs ++ v :: p → (w.now .A).applied <:+ p →
      (w.now .B).applied <:+ p → lane .A p v ∨ p = (w.now .B).applied ∧ (w.now .B).yielded = true) :
    Inv lane (w.put .A t) where
  comparable := by simpa [World.put] using cmp
  a_decides := by simpa [World.put] using ny
  from_a := by
    simp only [World.put, ite_true, reduceCtorEq, ite_false]
    intro xs v p e hb
    rcases split_old more e with h | ⟨us, h⟩
    · exact new xs v p e h hb
    · exact I.from_a us v p h hb
  from_b := by
    simp only [World.put, ite_true, reduceCtorEq, ite_false]
    intro xs v p e ha
    exact I.from_b xs v p e (more.trans ha)
  grows := put_grows I.grows more
  noted := put_noted I.noted
  asked := by
    simp only [World.put, ite_true, reduceCtorEq, ite_false]
    intro s hs hy
    rcases I.asked s hs hy with h | ⟨h, lt⟩
    · exact .inl h
    · exact .inr ⟨h.trans more, Nat.lt_of_lt_of_le lt (suffix_length more)⟩

theorem Inv.step (ag : Agrees lane) (I : Inv lane w) {skip : V} {giveUp : Nat} {opened : Option Nat}
    {time : Nat} {w' : World V} (h : Step (exit skip) giveUp lane opened time w w') :
    Inv lane w' := by
  obtain ⟨c, history, b, t, lanes, genuine, valid⟩ := h
  have settled {xs v p} (hist : t.applied <:+ history) (e : t.applied = xs ++ v :: p)
      (hp : (w.now c).applied <:+ p) : lane c p v := by
    obtain ⟨ys, hy⟩ := hist
    exact lanes (ys ++ xs) v p (by rw [← hy, e, List.append_assoc]) hp
  rcases execute_some valid with ⟨e, he, hr⟩ | hs
  · -- The chain settles it itself.
    have gen := fun m => genuine e m he
    unfold exit at hr
    split at hr
    · simp at hr
    cases e with
    | yield =>
      cases opened with
      | none => simp at hr
      | some t0 =>
        simp only at hr
        split at hr
        · rename_i hc
          obtain ⟨rfl, hy, _⟩ := hc
          simp only [Option.some.injEq] at hr
          subst hr
          refine ⟨by simpa [World.put] using I.comparable, by simpa [World.put] using I.a_decides,
            ?_, ?_, put_grows I.grows (List.suffix_refl _), put_noted I.noted, ?_⟩
          · simp only [World.put, ite_true, reduceCtorEq, ite_false]
            intro xs v p e hb
            rcases I.from_a xs v p e hb with h | ⟨_, h⟩
            · exact .inl h
            · simp [hy] at h
          · simpa [World.put] using I.from_b
          · simp only [World.put, ite_true, reduceCtorEq, ite_false, List.mem_cons]
            rintro s (rfl | hs) hsy
            · simp
            · rcases I.asked s hs hsy with ⟨_, h⟩ | h
              · simp [hy] at h
              · exact .inr h
        · simp at hr
    | abort m =>
      simp only at hr
      split at hr
      · rename_i hc
        obtain ⟨rfl, hy, ha⟩ := hc
        simp only [Option.some.injEq] at hr
        subst hr
        obtain ⟨hb, hby⟩ : m.applied = (w.now .B).applied ∧ (w.now .B).yielded = true := by
          rcases I.asked m (gen m rfl) hy with h | ⟨_, lt⟩
          · exact h
          · rw [ha] at lt; omega
        refine I.put_a (List.suffix_cons ..) rfl (.inr ?_) ?_
        · rw [← hb, ha]; exact List.suffix_cons ..
        · intro xs v p e hp hbp
          rcases split_old (List.suffix_cons ..) e with _ | ⟨us, h⟩
          · refine .inr ⟨?_, hby⟩
            have l1 := suffix_length hbp
            have l2 := congrArg List.length e
            rw [← hb, ha] at l1
            simp at l2
            rw [← hb, ha]
            exact (hp.eq_of_length_le (by omega)).symm
          · exact (no_room h hp (Nat.le_refl _)).elim
      · simp at hr
    | follow m merges =>
      simp only at hr
      split at hr
      · rename_i hc
        obtain ⟨ne, hm⟩ := hc
        simp only [Option.some.injEq] at hr
        subst hr
        have more : (w.now c).applied <:+ m.applied := ⟨merges, hm.symm⟩
        have longer : (w.now c).applied.length < m.applied.length := by
          have := List.length_pos_iff.mpr ne
          rw [hm]; simp; omega
        have theirs : m.applied <:+ (w.now (other c)).applied := I.grows _ m (gen m rfl)
        cases c with
        | A =>
          exact I.put_a more rfl (.inl theirs) fun xs v p e _ hb =>
            (no_room e hb (suffix_length theirs)).elim
        | B =>
          simp only [other] at theirs
          refine ⟨by simpa [World.put] using Or.inr theirs, by simpa [World.put] using I.a_decides,
            ?_, ?_, put_grows I.grows more, put_noted I.noted, ?_⟩
          · simp only [World.put, ite_true, reduceCtorEq, ite_false]
            intro xs v p e hb
            rcases I.from_a xs v p e (more.trans hb) with h | ⟨h, _⟩
            · exact .inl h
            · have := suffix_length hb
              rw [h] at this; omega
          · simp only [World.put, ite_true, reduceCtorEq, ite_false]
            intro xs v p e ha
            exact (no_room e ha (suffix_length theirs)).elim
          · simp only [World.put, ite_true, reduceCtorEq, ite_false, List.mem_cons]
            rintro s (rfl | hs) hsy
            · simp at hsy
            · rcases I.asked s hs hsy with ⟨h, _⟩ | h
              · have := suffix_length theirs
                exact .inr ⟨by rw [h]; exact more.trans theirs, by rw [h]; omega⟩
              · exact .inr h
      · simp at hr
  · rcases settle_cases hs with rfl | ⟨hy, hty, more, hist⟩
    · -- A block that has nothing to do with merges.
      refine ⟨?_, ?_, ?_, ?_, put_grows I.grows (List.suffix_refl _), put_noted I.noted, ?_⟩
        <;> cases c <;> simp only [World.put, ite_true, reduceCtorEq, ite_false, List.mem_cons]
      · exact I.comparable
      · exact I.comparable
      · exact I.a_decides
      · exact I.a_decides
      · exact I.from_a
      · exact I.from_a
      · exact I.from_b
      · exact I.from_b
      · exact I.asked
      · rintro s (rfl | hs) hsy
        · exact .inl ⟨rfl, hsy⟩
        · exact I.asked s hs hsy
    · -- The chain applies what the lane decided.
      obtain ⟨ys, hy'⟩ := more
      cases c with
      | A =>
        refine I.put_a ⟨ys, hy'⟩ hty ?_ fun xs v p e hp _ => .inl (settled hist e hp)
        rcases I.comparable with h | h
        · rw [← hy']
          refine both_grow ys h fun us us' p v v' e e' hp => ?_
          exact ag _ _ _ _ _ (settled hist (hy' ▸ e) hp) (I.from_b us' v' p e' hp)
        · exact .inr (h.trans ⟨ys, hy'⟩)
      | B =>
        have more : (w.now .B).applied <:+ t.applied := ⟨ys, hy'⟩
        have old {xs v p} (e : (w.now .A).applied = xs ++ v :: p)
            (hp : (w.now .B).applied <:+ p) : lane .A p v := by
          rcases I.from_a xs v p e hp with h | ⟨_, h⟩
          · exact h
          · simp [hy] at h
        refine ⟨?_, by simpa [World.put] using I.a_decides, ?_, ?_, put_grows I.grows more,
          put_noted I.noted, ?_⟩
        · simp only [World.put, ite_true, reduceCtorEq, ite_false]
          rcases I.comparable with h | h
          · exact .inl (h.trans more)
          · rw [← hy']
            refine (both_grow ys h fun us us' p v v' e e' hp => ?_).symm
            exact ag _ _ _ _ _ (settled hist (hy' ▸ e) hp) (old e' hp)
        · simp only [World.put, ite_true, reduceCtorEq, ite_false]
          intro xs v p e hb
          exact .inl (old e (more.trans hb))
        · simp only [World.put, ite_true, reduceCtorEq, ite_false]
          intro xs v p e ha
          rcases split_old more e with h | ⟨us, h⟩
          · exact settled hist e h
          · exact I.from_b us v p h ha
        · simp only [World.put, ite_true, reduceCtorEq, ite_false, List.mem_cons]
          rintro s (rfl | hs) hsy
          · simp [hty] at hsy
          · rcases I.asked s hs hsy with ⟨_, h⟩ | h
            · simp [hy] at h
            · exact .inr h

theorem Inv.reach (ag : Agrees lane) {skip : V} {giveUp : Nat} {w' : World V} (I : Inv lane w)
    (h : Reach (exit skip) giveUp lane w w') : Inv lane w' := by
  induction h with
  | refl => exact I
  | step _ s ih => exact ih.step ag s

end Step

/-! ## Agreement -/

section Main
variable {lane : Chain → List V → V → Prop} {skip : V} {giveUp : Nat} {w : World V}

/-- **Chains that settle merges themselves still agree.** Take whatever chain A and chain B ever
finalized. One of them has applied all that the other has, in the same order. -/
theorem chains_agree (ag : Agrees lane) (h : Reach (exit skip) giveUp lane .start w)
    {s t : Lane V} (hs : s ∈ w.past .A) (ht : t ∈ w.past .B) :
    s.applied <:+ t.applied ∨ t.applied <:+ s.applied := by
  have I := (Inv.start lane).reach ag h
  have hs := I.grows .A s hs
  have ht := I.grows .B t ht
  rcases I.comparable with h | h
  · exact List.suffix_or_suffix_of_suffix (hs.trans h) ht
  · exact List.suffix_or_suffix_of_suffix hs (ht.trans h)

/-- The same by height, as `Merge.merge_is_atomic` assumes it. -/
theorem same_at_every_height (ag : Agrees lane) (h : Reach (exit skip) giveUp lane .start w)
    {s t : Lane V} (hs : s ∈ w.past .A) (ht : t ∈ w.past .B) (i : Nat) (x y : V)
    (hx : s.applied.reverse[i]? = some x) (hy : t.applied.reverse[i]? = some y) : x = y := by
  have pick {l l' : List V} {x y : V} (h : l <:+ l') (hx : l.reverse[i]? = some x)
      (hy : l'.reverse[i]? = some y) : x = y := by
    obtain ⟨us, rfl⟩ := h
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hx
    rw [List.reverse_append, List.getElem?_append_left hi, hx] at hy
    simpa using hy
  rcases chains_agree ag h hs ht with h | h
  · exact pick h hx hy
  · exact (pick h hy hx).symm

/-- **Merges stay atomic.** So far, merged blocks could be anything. If they are those of `Merge`, all of
its theorems hold for what a chain has applied, whoever decided it. This is `Merge.merge_is_atomic`. -/
theorem merge_is_atomic {n : Nat} {lane : Chain → List (Merge.Merged n) → Merge.Merged n → Prop}
    {w : World (Merge.Merged n)} (ag : Agrees lane) (h : Reach (exit .skip) giveUp lane .start w)
    {balance : Chain → Fin n → Nat} {bid fee key : Chain → Nat} {k : Nat} {a b : Merge.Join n}
    {before after : Chain → Merge.State n}
    (hk : Merge.Settles (w.now .A).applied.reverse k (.execute a b))
    (ha : ∀ c, Merge.Applies c (balance c) (bid c) (fee c) (key c) (w.now c).applied.reverse k
      (before c) (after c)) :
    let real : Merge.View n := fun c i =>
      if (before c).locks c i then some ((before c).balance i) else none
    ∀ c, (before c).openJoin = (Merge.Merged.execute a b).claim c ∧ (after c).openJoin = none ∧
      (∀ i, (after c).balance i =
        (Merge.runAll (Merge.shared a b) real c i).getD ((before c).balance i)) ∧
      ∀ r ∈ Merge.shared a b, r.id ∈ (after c).spent :=
  Merge.merge_is_atomic (lane := fun c => (w.now c).applied.reverse)
    (same_at_every_height ag h (((Inv.start lane).reach ag h).noted .A)
      (((Inv.start lane).reach ag h).noted .B)) hk ha

/-- A chain never takes back what it has applied. -/
theorem nothing_is_undone (ag : Agrees lane) (h : Reach (exit skip) giveUp lane .start w)
    (c : Chain) {s : Lane V} (hs : s ∈ w.past c) : s.applied <:+ (w.now c).applied :=
  ((Inv.start lane).reach ag h).grows c s hs

omit [DecidableEq V] in
/-- **The voting rules are enough for this.** On top of any merged blocks, any number of nodes run the
consensus rules, each within the fault limits. `payload` finds a merged block by its digest. -/
theorem voting_agrees {G : HPaxos.Graph} (hG : G.Valid) {F : HPaxos.Validators}
    (hf : ∀ c, G.common (G.mem c) F ≤ G.faults c) (hfs : G.common G.shared F ≤ G.crossFaults)
    {N : Type} {payload : Nat → V} {messages : N → List V → List HPaxos.Msg}
    (hids : ∀ i j below, HPaxos.CollisionFree (messages i below) (messages j below))
    (hF : ∀ i j below, HPaxos.Honest F (HPaxos.run G G.maxDepth (messages i below)).dag
      (HPaxos.run G G.maxDepth (messages j below)).dag) :
    Agrees fun c below v => ∃ i b,
      (HPaxos.run G G.maxDepth (messages i below)).decided.get c = some b ∧ payload b.value = v := by
  rintro c c' below _ _ ⟨i, b, h, rfl⟩ ⟨j, b', h', rfl⟩
  congr 1
  cases c <;> cases c'
  · exact HPaxos.self_agreement hG (hids i j below) (hF i j below) (hf _) h h'
  · exact HPaxos.cross_agreement hG (hids i j below) (hF i j below) (hf .A) (hf .B) hfs h h'
  · exact (HPaxos.cross_agreement hG (hids j i below) (hF j i below) (hf .A) (hf .B) hfs h' h).symm
  · exact HPaxos.self_agreement hG (hids i j below) (hF i j below) (hf _) h h'

/-! ## The way out -/

/-- A block with this exit is valid, without anything from the lane. -/
theorem exit_step {rule : Rule V} {c : Chain} {opened : Option Nat} {time : Nat}
    {w : World V} {e : Exit V} {t : Lane V} (h : rule giveUp c opened time (w.now c) e = some t)
    (hm : ∀ m, e.mark? = some m → m ∈ w.past (other c)) :
    Step rule giveUp (fun _ _ _ => False) opened time w (w.put c t) :=
  .block c [] ⟨some e, t⟩ t (by simp) (by rintro _ m ⟨⟩ h; exact hm m h) (by simp [execute, h])

/-- The chain that is behind follows the other. -/
theorem follow_step {c : Chain} {opened : Option Nat} {time : Nat} (hg : 0 < giveUp)
    (hn : w.now (other c) ∈ w.past (other c))
    (h : (w.now c).applied <:+ (w.now (other c)).applied)
    (lt : (w.now c).applied.length < (w.now (other c)).applied.length) :
    Step (exit skip) giveUp (fun _ _ _ => False) opened time w
      (w.put c ⟨(w.now (other c)).applied, false⟩) := by
  obtain ⟨ms, e⟩ := h
  refine exit_step (e := .follow (w.now (other c)) ms) ?_ (by rintro m ⟨⟩; exact hn)
  have : ms ≠ [] := by rintro rfl; simp at e; rw [← e] at lt; omega
  simp [exit, this, e.symm, Nat.pos_iff_ne_zero.mp hg]

/-- Chain A aborts and chain B follows. -/
theorem abort_and_follow {opened time : Nat} (hg : 0 < giveUp) (hn : ∀ c, w.now c ∈ w.past c)
    (same : (w.now .B).applied = (w.now .A).applied) (hy : (w.now .B).yielded = true) :
    ∃ w', Path (exit skip) giveUp (fun _ _ _ => False) opened time w 2 w' ∧
      ∀ c, w'.now c = ⟨skip :: (w.now .A).applied, false⟩ := by
  have s1 : Step (exit skip) giveUp (fun _ _ _ => False) (some opened) time w
      (w.put .A ⟨skip :: (w.now .A).applied, false⟩) :=
    exit_step (e := .abort (w.now .B)) (by simp [exit, same, hy, Nat.pos_iff_ne_zero.mp hg])
      (by rintro m ⟨⟩; exact hn .B)
  have s2 := follow_step (w := w.put .A ⟨skip :: (w.now .A).applied, false⟩) (c := .B)
    (opened := some opened) (time := time) (skip := skip) hg (by simp [World.put, other])
    (by simp [World.put, other, same]) (by simp [World.put, other, same])
  exact ⟨_, .step (.step .refl s1) s2, by intro c; cases c <;> simp [World.put, other]⟩

/-- One block, then two more. -/
theorem Path.after {rule : Rule V} {lane : Chain → List V → V → Prop} {opened time k : Nat}
    {w1 w2 : World V} (s : Step rule giveUp lane (some opened) time w w1)
    (p : Path rule giveUp lane opened time w1 k w2) : Path rule giveUp lane opened time w (k + 1) w2 := by
  induction p with
  | refl => exact .step .refl s
  | step _ s' ih => exact .step ih s'

/-- **There is always a way out.** Whatever has happened, let chain B have had an open join for
`giveUp`. Then the chains can settle the next merge with at most three blocks, **even if the lane never
decides anything again**. They have applied the same then, and nobody waits. -/
theorem way_out (ag : Agrees lane) (h : Reach (exit skip) giveUp lane .start w) (hg : 0 < giveUp)
    {opened time : Nat} (due : opened + giveUp ≤ time) :
    ∃ k w', k ≤ 3 ∧ Path (exit skip) giveUp (fun _ _ _ => False) opened time w k w' ∧
      w'.now .A = w'.now .B ∧ (∀ c, (w'.now c).yielded = false) ∧
      ∀ c, (w.now c).applied <:+ (w'.now c).applied ∧
        min (w.now .A).applied.length (w.now .B).applied.length < (w'.now c).applied.length := by
  have I := (Inv.start lane).reach ag h
  rcases Nat.lt_trichotomy (w.now .A).applied.length (w.now .B).applied.length with lt | eq | gt
  · -- Chain A follows. If chain B waits, chain A then aborts the next merge.
    have hs : (w.now .A).applied <:+ (w.now .B).applied := by
      rcases I.comparable with h | h
      · exact h
      · have := suffix_length h; omega
    have s1 := follow_step (c := .A) (opened := some opened) (time := time) (skip := skip) hg
      (I.noted .B) hs lt
    cases hy : (w.now .B).yielded with
    | false =>
      refine ⟨1, _, by omega, .step .refl s1, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [World.put, other, ite_true, reduceCtorEq, ite_false]; rw [← hy]
      · intro c; cases c <;> simp [World.put, hy]
      · intro c; cases c <;> simp [World.put, other, hs] <;> omega
    | true =>
      obtain ⟨w', p, e⟩ := abort_and_follow (skip := skip) (opened := opened) (time := time)
        (w := w.put .A ⟨(w.now .B).applied, false⟩) hg (put_noted I.noted)
        (by simp [World.put]) (by simpa [World.put] using hy)
      have e' : ∀ c, w'.now c = ⟨skip :: (w.now .B).applied, false⟩ := by
        intro c; rw [e c]; simp [World.put]
      refine ⟨3, w', by omega, p.after s1, by rw [e', e'], fun c => by rw [e'], fun c => ?_⟩
      rw [e' c]
      refine ⟨?_, by simp; omega⟩
      cases c
      · exact hs.trans (List.suffix_cons ..)
      · exact List.suffix_cons ..
  · have same : (w.now .B).applied = (w.now .A).applied := by
      rcases I.comparable with h | h
      · exact (h.eq_of_length eq).symm
      · exact h.eq_of_length eq.symm
    cases hy : (w.now .B).yielded with
    | true =>
      obtain ⟨w', p, e⟩ := abort_and_follow (skip := skip) (opened := opened) (time := time)
        hg I.noted same hy
      refine ⟨2, w', by omega, p, by rw [e, e], fun c => by rw [e], fun c => ?_⟩
      rw [e c]
      exact ⟨by cases c <;> simp [same], by simp [same]⟩
    | false =>
      -- Nobody has decided. Chain B gives up its say first.
      have s1 : Step (exit skip) giveUp (fun _ _ _ => False) (some opened) time w
          (w.put .B ⟨(w.now .B).applied, true⟩) :=
        exit_step (e := .yield) (by simp [exit, hy, due, Nat.pos_iff_ne_zero.mp hg]) (by simp [Exit.mark?])
      obtain ⟨w', p, e⟩ := abort_and_follow (skip := skip) (opened := opened) (time := time)
        (w := w.put .B ⟨(w.now .B).applied, true⟩) hg (put_noted I.noted)
        (by simpa [World.put] using same) (by simp [World.put])
      have e' : ∀ c, w'.now c = ⟨skip :: (w.now .A).applied, false⟩ := by
        intro c; rw [e c]; simp [World.put]
      refine ⟨3, w', by omega, p.after s1, by rw [e', e'], fun c => by rw [e'], fun c => ?_⟩
      rw [e' c]
      exact ⟨by cases c <;> simp [same], by simp [same]⟩
  · -- Chain B follows, which also ends its wait.
    have hs : (w.now .B).applied <:+ (w.now .A).applied := by
      rcases I.comparable with h | h
      · have := suffix_length h; omega
      · exact h
    have s1 := follow_step (c := .B) (opened := some opened) (time := time) (skip := skip) hg
      (I.noted .A) hs gt
    refine ⟨1, _, by omega, .step .refl s1, ?_, ?_, ?_⟩
    · simp only [World.put, other, ite_true, reduceCtorEq, ite_false]; rw [← I.a_decides]
    · intro c; cases c <;> simp [World.put, I.a_decides]
    · intro c; cases c <;> simp [World.put, other, hs] <;> omega

end Main
end Exit
