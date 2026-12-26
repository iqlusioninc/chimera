import Restart.Acceptor

/-!
# Which instances are open

Each chain walks from instance to instance as it decides them. The log alone determines that path.
A running node may lag behind the end of the path, and a node that replayed the log is at the end.
Either way, an instance that has records in the log is open with all of them, or closed for good.
-/

namespace Restart
open HPaxos
variable {S : Setup}

/-- The instances that chain `c` works on according to the log. -/
inductive OnPath (S : Setup) (c : Chain) (log : List Record) : Key → Prop
  | first : OnPath S c log S.first
  | next {k b} : OnPath S c log k →
      (accOf S.graph S.me log k).node.decided.get c = some b →
      OnPath S c log ⟨k.height + 1, b.value⟩

theorem OnPath.append {c : Chain} {l : List Record} {k : Key} (h : OnPath S c l k)
    (l' : List Record) : OnPath S c (l ++ l') k := by
  induction h with
  | first => exact .first
  | next _ hd ih => exact .next ih (accOf_decided _ _ hd)

theorem OnPath.pos {c : Chain} {l : List Record} {k : Key} (h : OnPath S c l k) :
    1 ≤ k.height := by
  cases h with
  | first => exact Nat.le_refl _
  | next => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Below any instance on the path, each height has one that is decided. -/
theorem OnPath.decided_below {c : Chain} {l : List Record} {k : Key} (h : OnPath S c l k) {i : Nat}
    (h1 : 1 ≤ i) (h2 : i < k.height) : ∃ k', OnPath S c l k' ∧ k'.height = i ∧
      (accOf S.graph S.me l k').node.decided.get c ≠ none := by
  induction h with
  | first => simp only [Setup.first] at h2; omega
  | @next k b hk hd ih =>
    simp only at h2
    by_cases e : i = k.height
    · exact ⟨k, hk, e.symm, by simp [hd]⟩
    · exact ih (by omega)

theorem OnPath.unique {c : Chain} {l : List Record} {k k' : Key} (h : OnPath S c l k)
    (h' : OnPath S c l k') (e : k.height = k'.height) : k = k' := by
  induction h generalizing k' with
  | first =>
    cases h' with
    | first => rfl
    | next hk _ => have := hk.pos; simp only [Setup.first] at e; omega
  | next hk hd ih =>
    cases h' with
    | first => have := hk.pos; simp only [Setup.first] at e; omega
    | next hk' hd' =>
      simp only [Nat.add_right_cancel_iff] at e
      have := ih hk' e
      subst this
      rw [hd] at hd'; cases hd'; rfl

/-- Learning more does not change the path up to an instance already on it. -/
theorem OnPath.shrink {c : Chain} {l l' : List Record} {k k' : Key} (h : OnPath S c (l ++ l') k)
    (h' : OnPath S c l k') (e : k.height ≤ k'.height) : OnPath S c l k := by
  by_cases e' : k.height = k'.height
  · exact h.unique (h'.append l') e' ▸ h'
  · obtain ⟨x, hx, ex, _⟩ := h'.decided_below h.pos (by omega)
    exact h.unique (hx.append l') ex.symm ▸ hx

/-- A chain of this validator has come at least as far as `k`. -/
def Reached (S : Setup) (log : List Record) (s : NodeState) (k : Key) : Prop :=
  ∃ c kc, s.cursor c = some kc ∧ OnPath S c log k ∧ k.height ≤ kc.height

/-- Every chain of this validator works above `k`. -/
def Behind (s : NodeState) (k : Key) : Prop := ∀ c k', s.cursor c = some k' → k.height < k'.height

/-- How the open instances relate to the log. -/
structure Tracks (S : Setup) (log : List Record) (s : NodeState) : Prop where
  acceptors : ∀ k a, s.slots k = some a → a = accOf S.graph S.me log k
  cursors : ∀ c k, s.cursor c = some k → OnPath S c log k
  chains : ∀ c, S.graph.mem c S.me = true ↔ s.cursor c ≠ none
  opened : ∀ k, Reached S log s k → s.slots k ≠ none ∨ Behind s k
  slots : ∀ k a, s.slots k = some a → Reached S log s k
  records : ∀ r ∈ log, Reached S log s r.1

/-- `Node::new` asserts that the validator belongs to a chain. -/
def Setup.Member (S : Setup) : Prop := ∃ c, S.graph.mem c S.me = true

theorem tracks_init (hm : S.Member) : Tracks S [] (.init S) where
  acceptors k a h := by
    simp only [NodeState.init, update] at h
    split at h <;> simp at h
    exact h.symm
  cursors c k h := by
    simp only [NodeState.init] at h
    split at h <;> simp at h
    exact h ▸ .first
  chains c := by simp [NodeState.init]
  opened k := by
    rintro ⟨c, kc, hc, hp, hle⟩
    simp only [NodeState.init] at hc
    split at hc <;> simp at hc
    have : k = S.first := hp.unique .first (by
      have := hp.pos; subst hc; simp only [Setup.first] at hle ⊢; omega)
    exact .inl (by simp [NodeState.init, update, this])
  slots k a h := by
    simp only [NodeState.init, update] at h
    split at h <;> simp at h
    rename_i e
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, S.first, by simp [NodeState.init, hc], e ▸ .first, by simp [e]⟩
  records := by simp

theorem Tracks.open_slot {log : List Record} {s : NodeState} (t : Tracks S log s) {k' : Key}
    (hn : s.slots k' = none → ∀ r ∈ log, r.1 ≠ k') :
    (∀ k a, (s.open k').slots k = some a → a = accOf S.graph S.me log k) ∧
      (s.open k').slots k' ≠ none ∧ (∀ k, s.slots k ≠ none → (s.open k').slots k ≠ none) ∧
      (∀ k, k ≠ k' → (s.open k').slots k = s.slots k) := by
  unfold NodeState.open
  split
  · rename_i a ha
    exact ⟨t.acceptors, by simp [ha], fun _ h => h, fun _ _ => rfl⟩
  · rename_i ha
    refine ⟨?_, by simp [NodeState.set, update], ?_, ?_⟩
    · intro k a h
      simp only [NodeState.set, update] at h
      split at h
      · rename_i e
        simp only [Option.some.injEq] at h
        rw [← h, e, accOf_empty (hn ha)]
      · exact t.acceptors k a h
    · intro k h
      simp only [NodeState.set, update]
      split <;> simp [h]
    · intro k h; simp [NodeState.set, update, h]

theorem Tracks.move {log : List Record} {s s' : NodeState} (t : Tracks S log s) (m : Move s s') :
    Tracks S log s' := by
  cases m with
  | @advance c k a b hc ha hd =>
    have hpk := t.cursors c k hc
    rw [t.acceptors k a ha] at hd
    have hp : OnPath S c log ⟨k.height + 1, b.value⟩ := .next hpk hd
    -- The next instance was closed only if nothing is known about it.
    have hn : s.slots ⟨k.height + 1, b.value⟩ = none →
        ∀ r ∈ log, r.1 ≠ ⟨k.height + 1, b.value⟩ := by
      intro h r hr e
      rcases t.opened _ (e ▸ t.records r hr) with h' | h'
      · exact h' h
      · have := h' c k hc; simp only at this; omega
    obtain ⟨o1, o2, o3, o4⟩ := t.open_slot hn
    have grow : ∀ x, Reached S log s x → Reached S log { s.open ⟨k.height + 1, b.value⟩ with
        cursor := update s.cursor c (some ⟨k.height + 1, b.value⟩) } x := by
      rintro x ⟨c', kc, h1, h2, h3⟩
      by_cases e : c' = c
      · subst e
        rw [hc] at h1; cases h1
        exact ⟨c', ⟨k.height + 1, b.value⟩, by simp [update], h2, by simp only; omega⟩
      · exact ⟨c', kc, by simp [update, e, h1], h2, h3⟩
    refine ⟨o1, ?_, ?_, ?_, ?_, fun r hr => grow _ (t.records r hr)⟩
    · intro c' k' h
      simp only [update] at h
      split at h
      · rename_i e; subst e; cases h; exact hp
      · exact t.cursors c' k' h
    · intro c'
      simp only [update]; split
      · rename_i e; subst e; simp [(t.chains c').mpr (by simp [hc])]
      · exact t.chains c'
    · rintro x ⟨c', kc, h1, h2, h3⟩
      have old : Reached S log s x → (s.open ⟨k.height + 1, b.value⟩).slots x ≠ none ∨
          Behind { s.open ⟨k.height + 1, b.value⟩ with
            cursor := update s.cursor c (some ⟨k.height + 1, b.value⟩) } x := by
        intro hx
        rcases t.opened x hx with h | h
        · exact .inl (o3 x h)
        · refine .inr fun c'' k'' h'' => ?_
          simp only [update] at h''
          split at h''
          · cases h''; have := h c k hc; simp only; omega
          · exact h c'' k'' h''
      simp only [update] at h1
      split at h1
      · rename_i e
        subst e; cases h1
        simp only at h3
        by_cases e : x.height = k.height + 1
        · exact .inl (h2.unique hp e ▸ o2)
        · exact old ⟨c', k, hc, h2, by omega⟩
      · exact old ⟨c', kc, h1, h2, h3⟩
    · intro x a' h
      by_cases e : x = ⟨k.height + 1, b.value⟩
      · exact ⟨c, ⟨k.height + 1, b.value⟩, by simp [update], e ▸ hp, by simp [e]⟩
      · exact grow _ (t.slots x a' (by rw [← o4 x e]; exact h))
  | @drop k hb =>
    have grow : ∀ x, Reached S log s x →
        Reached S log { s with slots := update s.slots k none } x := fun x h => h
    refine ⟨?_, t.cursors, t.chains, ?_, ?_, t.records⟩
    · intro x a h
      simp only [update] at h
      split at h
      · simp at h
      · exact t.acceptors x a h
    · intro x hx
      by_cases e : x = k
      · exact .inr (e ▸ hb)
      · rcases t.opened x hx with h | h
        · exact .inl (by simp [update, e, h])
        · exact .inr h
    · intro x a h
      simp only [update] at h
      split at h
      · simp at h
      · exact t.slots x a h

theorem Tracks.moves {log : List Record} {s s' : NodeState} (t : Tracks S log s)
    (m : Moves s s') : Tracks S log s' := by
  induction m with
  | refl => exact t
  | step _ m ih => exact ih.move m

theorem Tracks.reached_append {log : List Record} {s : NodeState} (r : Record) {k : Key}
    (h : Reached S log s k) : Reached S (log ++ [r]) s k := by
  obtain ⟨c, kc, h1, h2, h3⟩ := h
  exact ⟨c, kc, h1, h2.append _, h3⟩

theorem Tracks.reached_shrink {log : List Record} {s : NodeState} (t : Tracks S log s) {r : Record}
    {k : Key} (h : Reached S (log ++ [r]) s k) : Reached S log s k := by
  obtain ⟨c, kc, h1, h2, h3⟩ := h
  exact ⟨c, kc, h1, h2.shrink (t.cursors c kc h1) h3, h3⟩

/-- An open instance takes in a message. -/
theorem Tracks.learn {log : List Record} {s : NodeState} (t : Tracks S log s) {k : Key} {m : Msg}
    {a a' : Acceptor} (hs : s.slots k = some a) (h : a.add S.graph S.me m = some a') :
    Tracks S (log ++ [(k, m)]) (s.set k a') where
  acceptors x b hx := by
    simp only [NodeState.set, update] at hx
    split at hx
    · rename_i e
      subst e
      simp only [Option.some.injEq] at hx
      rw [accOf_snoc_eq (t.acceptors x a hs ▸ h), hx]
    · rename_i e
      rw [accOf_snoc_ne (Ne.symm e)]; exact t.acceptors x b hx
  cursors c x hx := (t.cursors c x hx).append _
  chains := t.chains
  opened x hx := by
    rcases t.opened x (t.reached_shrink hx) with h | h
    · refine .inl ?_
      simp only [NodeState.set, update]; split <;> simp [h]
    · exact .inr h
  slots x b hx := by
    refine Tracks.reached_append _ ?_
    simp only [NodeState.set, update] at hx
    split at hx
    · rename_i e; exact t.slots x a (e ▸ hs)
    · exact t.slots x b hx
  records r hr := by
    refine Tracks.reached_append _ ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact t.records r hr
    · simp only [List.mem_singleton] at hr; subst hr; exact t.slots k a hs

/-- A record for a closed instance is ignored. That instance never opens again. -/
theorem Tracks.skip {log : List Record} {s : NodeState} (t : Tracks S log s) {k : Key} {m : Msg}
    (hs : s.slots k = none) (hr : Reached S log s k) : Tracks S (log ++ [(k, m)]) s where
  acceptors x b hx := by
    have e : k ≠ x := fun e => by rw [e] at hs; rw [hs] at hx; cases hx
    rw [accOf_snoc_ne e]; exact t.acceptors x b hx
  cursors c x hx := (t.cursors c x hx).append _
  chains := t.chains
  opened x hx := t.opened x (t.reached_shrink hx)
  slots x b hx := Tracks.reached_append _ (t.slots x b hx)
  records r hr' := by
    refine Tracks.reached_append _ ?_
    rcases List.mem_append.mp hr' with h | h
    · exact t.records r h
    · simp only [List.mem_singleton] at h; subst h; exact hr

/-- What a running node writes: each record is for an instance that was open, and was accepted. -/
def Written (S : Setup) (log : List Record) : Prop := ∀ l k m l', log = l ++ (k, m) :: l' →
  (∃ c, S.graph.mem c S.me = true ∧ OnPath S c l k) ∧
    ((accOf S.graph S.me l k).add S.graph S.me m).isSome = true

theorem Written.take {log : List Record} (h : Written S log) (n : Nat) :
    Written S (log.take n) := by
  intro l k m l' e
  exact h l k m (l' ++ log.drop n) (by
    rw [← List.cons_append, ← List.append_assoc, ← e, List.take_append_drop])

theorem Written.snoc {log : List Record} (h : Written S log) {k : Key} {m : Msg}
    (h1 : ∃ c, S.graph.mem c S.me = true ∧ OnPath S c log k)
    (h2 : ((accOf S.graph S.me log k).add S.graph S.me m).isSome = true) :
    Written S (log ++ [(k, m)]) := by
  intro l k' m' l' e
  rcases List.eq_nil_or_concat l' with rfl | ⟨l'', x, rfl⟩
  · obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact e1 ▸ ⟨h1, h2⟩
  · have e' : log ++ [(k, m)] = (l ++ (k', m') :: l'') ++ [x] := by
      rw [e]; simp [List.concat_eq_append]
    exact h l k' m' l'' (List.append_inj' e' rfl).1

/-- After all moves, each chain is at the end of its path. -/
theorem Tracks.at_end {log : List Record} {s : NodeState} (t : Tracks S log s) (q : Quiet s)
    {c : Chain} {kc : Key} (hc : s.cursor c = some kc) {k : Key} (hk : OnPath S c log k) :
    k.height ≤ kc.height := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hp := t.cursors c kc hc
  obtain ⟨x, hx, e, hd⟩ := hk.decided_below hp.pos hlt
  have := hx.unique hp e
  subst this
  rcases t.opened x ⟨c, x, hc, hx, Nat.le_refl _⟩ with h | h
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
    exact hd (t.acceptors x a ha ▸ q c x a hc ha)
  · exact Nat.lt_irrefl _ (h c x hc)

/-- Replaying a log gives a node that knows, for every open instance, everything in the log. -/
theorem Replay.tracks {log : List Record} {s : NodeState} (h : Replay S log s)
    (hm : S.Member) (w : Written S log) : Tracks S log s ∧ Quiet s := by
  induction h with
  | nil =>
    refine ⟨tracks_init hm, fun c k a _ ha => ?_⟩
    simp only [NodeState.init, update] at ha
    split at ha <;> simp at ha
    subst ha; cases c <;> rfl
  | @record log s s' k m a a' _ hs ha mv hq ih =>
    have w' : Written S log := by simpa using w.take log.length
    exact ⟨((ih w').1.learn hs ha).moves mv, hq⟩
  | @skip log s k m _ hs ih =>
    have w' : Written S log := by simpa using w.take log.length
    obtain ⟨t, q⟩ := ih w'
    obtain ⟨⟨c, hc, hp⟩, _⟩ := w log k m [] rfl
    obtain ⟨kc, hkc⟩ := Option.ne_none_iff_exists'.mp ((t.chains c).mp hc)
    exact ⟨t.skip hs ⟨c, kc, hkc, hp, t.at_end q hkc hp⟩, q⟩

/-- `Node::new` never fails on a log that a node wrote: the message fits where it belongs. -/
theorem Replay.accepts {log : List Record} {s : NodeState} {k : Key} {m : Msg} {a : Acceptor}
    (h : Replay S log s) (hm : S.Member) (w : Written S (log ++ [(k, m)])) (hs : s.slots k = some a) :
    (a.add S.graph S.me m).isSome = true := by
  have w' : Written S log := by simpa using w.take log.length
  rw [(h.tracks hm w').1.acceptors k a hs]
  exact (w log k m [] rfl).2

end Restart
