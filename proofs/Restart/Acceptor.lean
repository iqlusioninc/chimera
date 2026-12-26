import Restart.Model

/-! # What an acceptor knows, as a function of the log -/

namespace Restart
open HPaxos
variable {G : Graph} {me : Nat}

theorem mem_insertTip {x y : Nat} {l : List Nat} : y ∈ insertTip x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertTip]
  | cons z l ih =>
    simp only [insertTip]
    split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

/-- The messages known form a valid history, and every one is in the past of some tip. -/
structure Sound (G : Graph) (a : Acceptor) : Prop where
  built : Built G G.maxDepth a.node.dag
  covered : ∀ e ∈ a.node.dag, ∃ t ∈ a.node.dag, t.msg.id ∈ a.tips ∧ e.msg.id ∈ t.info.history

/-- What `add` does to a message that was not known. -/
theorem add_new {a a' : Acceptor} {m : Msg} (h : a.add G me m = some a')
    (hn : ∀ e ∈ a.node.dag, e.msg.id ≠ m.id) : ∃ info,
    evaluate G G.maxDepth a.node.dag m = some info ∧ a'.node.dag = a.node.dag ++ [⟨m, info⟩] ∧
    a'.tips = insertTip m.id (a.tips.filter fun t => !info.history.contains t) ∧
    a'.last = (if m.signer == me && m.body.isNone then some (m.id, info.ballot, info.depth)
      else a.last) := by
  have hk : a.node.dag.any (·.msg.id == m.id) = false := by simpa using hn
  simp only [Acceptor.add, hk, Bool.false_eq_true, ite_false] at h
  split at h
  · simp at h
  rename_i info he
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨info, he, by simp [Node.insert, hk, he], rfl, rfl⟩

theorem add_known {a : Acceptor} {m : Msg} (h : ∃ e ∈ a.node.dag, e.msg.id = m.id) :
    a.add G me m = some a := by
  have hk : a.node.dag.any (·.msg.id == m.id) = true := by simpa using h
  simp [Acceptor.add, hk]

theorem known_or_new (a : Acceptor) (m : Msg) :
    (∃ e ∈ a.node.dag, e.msg.id = m.id) ∨ ∀ e ∈ a.node.dag, e.msg.id ≠ m.id := by
  by_cases h : ∃ e ∈ a.node.dag, e.msg.id = m.id
  · exact .inl h
  · exact .inr fun e he hid => h ⟨e, he, hid⟩

theorem Sound.add {a a' : Acceptor} {m : Msg} (s : Sound G a) (h : a.add G me m = some a') :
    Sound G a' := by
  rcases known_or_new a m with hk | hn
  · rw [add_known hk] at h; cases h; exact s
  obtain ⟨info, he, hd, ht, _⟩ := add_new h hn
  have b := s.built.snoc hn he
  have i := b.inv
  refine ⟨hd ▸ b, ?_⟩
  rw [hd, ht]
  intro e hed
  have new : (⟨m, info⟩ : Entry) ∈ a.node.dag ++ [⟨m, info⟩] := by simp
  rcases List.mem_append.mp hed with hed' | hed'
  · obtain ⟨t, htd, htt, het⟩ := s.covered e hed'
    by_cases hin : t.msg.id ∈ info.history
    · exact ⟨_, new, mem_insertTip.mpr (.inl rfl),
        i.trans (List.mem_append_left _ htd) new hin _ het⟩
    · exact ⟨t, List.mem_append_left _ htd,
        mem_insertTip.mpr (.inr (by simp [htt, hin])), het⟩
  · simp only [List.mem_singleton] at hed'
    subst hed'
    exact ⟨_, new, mem_insertTip.mpr (.inl rfl), i.refl _ new⟩

theorem sound_new : Sound G .new := ⟨.nil, by simp [Acceptor.new, Node.empty]⟩

/-- A vote always covers the validator's last vote. -/
theorem poll_covers {a : Acceptor} {round : Nat} {refs : List Nat} (s : Sound G a)
    (h : a.poll G me round = some refs) {l : Entry} (hl : l ∈ a.node.dag) {b : Ballot}
    {dp : Both Nat} (hla : a.last = some (l.msg.id, b, dp)) :
    ∃ r ∈ a.node.dag, r.msg.id ∈ refs ∧ l.msg.id ∈ r.info.history := by
  simp only [Acceptor.poll] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
        obtain ⟨t, h1, h2, h3⟩ := s.covered l hl
        exact ⟨t, h1, h2, h3⟩
      · cases h
  · split at h
    · cases h
    split at h
    · cases h
    rename_i p hp
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    have hpd := List.mem_of_find?_eq_some hp
    simp only [Acceptor.firstRefs, hla]
    split
    · rename_i hc
      exact ⟨p, hpd, by simp, by simpa using hc⟩
    · refine ⟨l, hl, ?_, s.built.inv.refl l hl⟩
      split <;> simp

/-- Decisions are final. -/
theorem add_decided {a a' : Acceptor} {m : Msg} (h : a.add G me m = some a') {c : Chain}
    {b : Ballot} (hd : a.node.decided.get c = some b) : a'.node.decided.get c = some b := by
  simp only [Acceptor.add] at h
  split at h
  · cases h; exact hd
  split at h
  · simp at h
  cases h
  simp only [Node.insert]
  split
  · exact hd
  split
  · exact hd
  · simp [decideFor, hd]

/-! ## The acceptor that a log describes -/

variable (G me) in
def record (k : Key) (a : Acceptor) (r : Record) : Acceptor :=
  if r.1 = k then (a.add G me r.2).getD a else a

variable (G me) in
/-- The acceptor of instance `k` after every record of the log for it. -/
def accOf (log : List Record) (k : Key) : Acceptor := log.foldl (record G me k) .new

theorem accOf_snoc (log : List Record) (r : Record) (k : Key) :
    accOf G me (log ++ [r]) k = record G me k (accOf G me log k) r := by
  simp [accOf, List.foldl_append]

theorem accOf_snoc_ne {log : List Record} {k k' : Key} {m : Msg} (h : k ≠ k') :
    accOf G me (log ++ [(k, m)]) k' = accOf G me log k' := by
  rw [accOf_snoc]; simp [record, h]

theorem accOf_snoc_eq {log : List Record} {k : Key} {m : Msg} {a : Acceptor}
    (h : (accOf G me log k).add G me m = some a) : accOf G me (log ++ [(k, m)]) k = a := by
  rw [accOf_snoc]; simp [record, h]

theorem snoc_induction {α : Type} {p : List α → Prop} (nil : p [])
    (snoc : ∀ l x, p l → p (l ++ [x])) (l : List α) : p l := by
  suffices ∀ r : List α, p r.reverse by simpa using this l.reverse
  intro r
  induction r with
  | nil => exact nil
  | cons x r ih => simpa using snoc _ x ih

theorem record_cases (k : Key) (a : Acceptor) (r : Record) :
    record G me k a r = a ∨ (r.1 = k ∧ a.add G me r.2 = some (record G me k a r)) := by
  unfold record
  split
  · rename_i h
    cases ha : a.add G me r.2 with
    | none => exact .inl rfl
    | some b => exact .inr ⟨h, rfl⟩
  · exact .inl rfl

theorem accOf_sound (log : List Record) (k : Key) : Sound G (accOf G me log k) := by
  induction log using snoc_induction with
  | nil => exact sound_new
  | snoc l r ih =>
    rw [accOf_snoc]
    rcases record_cases (G := G) (me := me) k (accOf G me l k) r with h | ⟨_, h⟩
    · rw [h]; exact ih
    · exact ih.add h

theorem record_dag (k : Key) (a : Acceptor) (r : Record) :
    ∃ more, (record G me k a r).node.dag = a.node.dag ++ more ∧ ∀ e ∈ more, r = (k, e.msg) := by
  rcases record_cases (G := G) (me := me) k a r with h | ⟨hk, h⟩
  · exact ⟨[], by simp [h], by simp⟩
  · rcases known_or_new a r.2 with hk' | hn
    · rw [add_known hk'] at h; injection h with h
      exact ⟨[], by rw [← h]; simp, by simp⟩
    · obtain ⟨info, _, hd, _⟩ := add_new h hn
      exact ⟨_, hd, fun e he => by simp at he; subst he; simp [← hk]⟩

/-- Later records only add messages. -/
theorem accOf_append (l l' : List Record) (k : Key) :
    ∃ more, (accOf G me (l ++ l') k).node.dag = (accOf G me l k).node.dag ++ more := by
  induction l' using snoc_induction with
  | nil => exact ⟨[], by simp⟩
  | snoc l' r ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy, _⟩ := record_dag (G := G) (me := me) k (accOf G me (l ++ l') k) r
    exact ⟨x ++ y, by rw [← List.append_assoc, accOf_snoc, hy, hx, List.append_assoc]⟩

theorem accOf_decided (l l' : List Record) {k : Key} {c : Chain} {b : Ballot}
    (h : (accOf G me l k).node.decided.get c = some b) :
    (accOf G me (l ++ l') k).node.decided.get c = some b := by
  induction l' using snoc_induction with
  | nil => simpa using h
  | snoc l' r ih =>
    rw [← List.append_assoc, accOf_snoc]
    rcases record_cases (G := G) (me := me) k (accOf G me (l ++ l') k) r with e | ⟨_, e⟩
    · rw [e]; exact ih
    · exact add_decided e ih

/-- Everything an instance knows is in the log. -/
theorem mem_log {log : List Record} {k : Key} {e : Entry} (h : e ∈ (accOf G me log k).node.dag) :
    (k, e.msg) ∈ log := by
  induction log using snoc_induction with
  | nil => simp [accOf, Acceptor.new, Node.empty] at h
  | snoc l r ih =>
    rw [accOf_snoc] at h
    obtain ⟨more, hd, hm⟩ := record_dag (G := G) (me := me) k (accOf G me l k) r
    rw [hd] at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (ih h)
    · simp [hm e h]

theorem accOf_empty {log : List Record} {k : Key} (h : ∀ r ∈ log, r.1 ≠ k) :
    accOf G me log k = .new := by
  induction log using snoc_induction with
  | nil => rfl
  | snoc l r ih =>
    rw [accOf_snoc, ih fun x hx => h x (by simp [hx])]
    simp [record, h r (by simp)]

end Restart
