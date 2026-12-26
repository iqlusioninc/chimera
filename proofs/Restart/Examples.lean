import Restart.Main

/-! # Concrete restarts -/

namespace Restart.Examples
open HPaxos

/-! ## Ideal digests exist -/

def pair (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simp only [pair] at h; omega
    | succ c => simp only [pair, Nat.pow_succ, Nat.mul_right_comm _ 2] at h; omega
  | succ a ih =>
    cases c with
    | zero => simp only [pair, Nat.pow_succ, Nat.mul_right_comm _ 2] at h; omega
    | succ c =>
      have := ih (c := c) (by
        simp only [pair, Nat.pow_succ, Nat.mul_right_comm _ 2] at h ⊢; omega)
      omega

theorem pair_pos (a b : Nat) : 0 < pair a b := Nat.mul_pos (Nat.two_pow_pos a) (by omega)

def list : List Nat → Nat
  | [] => 0
  | x :: l => pair x (list l)

theorem list_inj : ∀ {l l' : List Nat}, list l = list l' → l = l'
  | [], [], _ => rfl
  | [], y :: l', h => by have := pair_pos y (list l'); simp only [list] at h; omega
  | x :: l, [], h => by have := pair_pos x (list l); simp only [list] at h; omega
  | x :: l, y :: l', h => by obtain ⟨h1, h2⟩ := pair_inj h; rw [h1, list_inj h2]

def body : Option Ballot → Nat
  | none => 0
  | some b => pair b.round b.value

def digest (k : Key) (signer : Nat) (b : Option Ballot) (refs : List Nat) : Nat :=
  list (k.height :: k.parent :: signer :: body b :: refs)

/-- The assumption `IdealDigest` can hold. -/
theorem digest_ideal : IdealDigest digest := by
  intro k s b r k' s' b' r' h
  have h := list_inj h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by cases k; cases k'; simp_all, h3, ?_, h5⟩
  cases b with
  | none => cases b' with
    | none => rfl
    | some b' => have := pair_pos b'.round b'.value; simp only [body] at h4; omega
  | some b => cases b' with
    | none => have := pair_pos b.round b.value; simp only [body] at h4; omega
    | some b' =>
      obtain ⟨h1, h2⟩ := pair_inj h4
      cases b; cases b'; simp_all

/-! ## Losing the log -/

def G : Graph where
  N := 5
  mem
    | .A => fun i => decide (i ≤ 3)
    | .B => fun i => decide (1 ≤ i ∧ i ≤ 4)

def proposal (id value : Nat) : Msg := ⟨id, 0, some ⟨value, value⟩, []⟩

def voteAfter (id : Nat) (p : Msg) : Option Msg :=
  (Acceptor.new.add G 1 p).bind fun a => (a.poll G 1 0).map fun refs => ⟨id, 1, none, refs⟩

/-- **The log matters.** A validator that votes, forgets everything, and votes on another proposal
contradicts itself. Anyone who sees both votes knows it is faulty. -/
theorem forgetting_contradicts : ∃ v w,
    voteAfter 10 (proposal 1 1) = some v ∧ voteAfter 20 (proposal 2 2) = some w ∧
    ((evaluate G G.maxDepth (run G G.maxDepth [proposal 1 1, proposal 2 2, v, w]).dag
      ⟨30, 2, some ⟨3, 3⟩, [10, 20]⟩).map (·.caught)) = some [1] :=
  ⟨⟨10, 1, none, [1]⟩, ⟨20, 1, none, [2]⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## A crash -/

/-- Small numbers instead of digests, so that Lean can run the example. -/
def S : Setup := ⟨G, 1, 0, fun _ signer body refs => match body with
  | some b => b.value
  | none => 10 * (signer + refs.length)⟩

def p : Msg := proposal 1 1
def v : Msg := S.vote S.first [1]

def seen : Acceptor := ((Acceptor.new.add G 1 p).getD .new)
def voted : Acceptor := ((seen.add G 1 v).getD .new)

/-- A validator votes, sends the vote, crashes, and still has it afterwards. So `Reachable` covers
real restarts. -/
theorem vote_survives : ∃ σ, Reachable S σ ∧ (S.first, v) ∈ σ.sent ∧
    σ.node.slots S.first = some voted ∧ σ.log = [(S.first, p), (S.first, v)] ∧ σ.queue = [] := by
  have open' : ∀ (s : NodeState) a, (s.set S.first a).slots S.first = some a := by
    intro s a; simp [NodeState.set, update]
  have hp : Acceptor.new.add S.graph S.me p = some seen := by decide +kernel
  have hv : seen.add S.graph S.me v = some voted := by decide +kernel
  have start : (NodeState.init S).slots S.first = some .new := by simp [NodeState.init, update]
  have r1 := (Reachable.start (S := S)).step (.learn (k := S.first) (m := p) start
    (by simp [Acceptor.new, Node.empty]) rfl (by simp [p, proposal]) hp)
  have r2 := r1.step (.vote (k := S.first) (refs := [1]) (round := 0) (open' _ _) (by decide +kernel) hv)
  have r3 := r2.step .flush
  have hin : ∃ e ∈ voted.node.dag, e.msg = v := by decide +kernel
  obtain ⟨e, he, hev⟩ := hin
  have r4 := r3.step (.send (k := S.first) (e := e) rfl (open' _ _) he (by rw [hev]; rfl)
    (by rw [hev]; rfl))
  have quiet : ∀ (s : NodeState) (a : Acceptor), (∀ c k, s.cursor c = some k → k = S.first) →
      a.node.decided = ⟨none, none⟩ → Quiet (s.set S.first a) := by
    intro s a hc hd c k a' h1 h2
    rw [hc c k h1, open'] at h2
    cases h2; rw [hd]; cases c <;> rfl
  have cursor : ∀ c k, (NodeState.init S).cursor c = some k → k = S.first := by
    intro c k h; simp only [NodeState.init] at h; split at h <;> simp at h; exact h.symm
  have replay : Replay S [(S.first, p), (S.first, v)]
      (((NodeState.init S).set S.first seen).set S.first voted) :=
    .record (log := [(S.first, p)])
      (.record (log := []) .nil start hp .refl (quiet _ _ cursor (by decide +kernel)))
      (open' _ _) hv .refl (quiet _ _ cursor (by decide +kernel))
  have r5 := r4.step (.crash (n := 2) (Nat.le_refl 2) replay)
  exact ⟨_, r5, by simp [hev], open' _ _, rfl, rfl⟩

end Restart.Examples
