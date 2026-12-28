import Progress.Acceptor

/-!
# Leader rounds in a stable network

Time counts in ticks. `state i t` and `round i t` describe validator `i` at the end of tick `t`.
`Stable` lists what the proof needs from the network, the clocks and `Node` in `crates/lane`, from
some moment `start` on. It says nothing about faulty validators, and `H` only covers chain `X`, so
the partner chain can be faulty as a whole.
-/

namespace Progress
open HPaxos Restart

/-- One thing an acceptor does while in `round`. -/
inductive Act (G : Graph) (leader : Nat → Nat) (me round : Nat) : Acceptor → Acceptor → Prop
  /-- Adds a message. Proposals of later rounds wait, and only a round's leader may propose. An own
  vote can only be one that is known already. -/
  | learn {a a' m} : (m.signer = me → m.body = none → ∃ e ∈ a.node.dag, e.msg.id = m.id) →
      (∀ b, m.body = some b → b.round ≤ round ∧ m.signer = leader b.round) →
      a.add G me m = some a' → Act G leader me round a a'
  /-- Casts the vote that `poll` asks for. -/
  | vote {a a' refs id} : a.poll G me round = some refs → (∀ e ∈ a.node.dag, e.msg.id ≠ id) →
      a.add G me ⟨id, me, none, refs⟩ = some a' → Act G leader me round a a'

inductive Acts (G : Graph) (leader : Nat → Nat) (me round : Nat) : Acceptor → Acceptor → Prop
  | refl {a} : Acts G leader me round a a
  | step {a b c} : Acts G leader me round a b → Act G leader me round b c → Acts G leader me round a c

structure Run where
  state : Nat → Nat → Acceptor
  round : Nat → Nat → Nat

/-- The timing of `Node`. -/
structure Timing where
  /-- `Node::leader`, at one height. -/
  leader : Nat → Nat
  /-- The rounds whose leader proposes a value that suits chain `X`. -/
  serves : Nat → Prop
  /-- `Node::round_length`. -/
  length : Nat → Nat
  /-- A bound on the time between sending a message and every correct validator having acted on it
  and its history. Nobody has to know it. -/
  delay : Nat

/-- No honest validator has decided for `X` by time `t`. -/
def Run.Open (R : Run) (H : Validators) (X : Chain) (t : Nat) : Prop :=
  ∀ i, H i = true → (R.state i t).node.decided.get X = none

/-- The leader of round `r` proposes at time `t`, referencing everything it knows and choosing a
value that `X` can support, given what the leader knows. -/
def Run.Proposes (R : Run) (G : Graph) (T : Timing) (X : Chain) (r t : Nat) : Prop :=
  ∃ a a' m v, Acts G T.leader (T.leader r) (R.round (T.leader r) (t + 1))
      (R.state (T.leader r) t) a ∧
    m.signer = T.leader r ∧ m.body = some ⟨r, v⟩ ∧ m.refs = a.tips ∧
    (∀ e ∈ a.node.dag, e.msg.id ≠ m.id) ∧
    (∀ b, binding G X (caughtIn a.node.dag) a.node.dag = some b → v = b.value) ∧
    a.add G (T.leader r) m = some a' ∧
    Acts G T.leader (T.leader r) (R.round (T.leader r) (t + 1)) a' (R.state (T.leader r) (t + 1))

/-- What honest validators of `X`, and the network between them, do from `start` on. -/
structure Stable (G : Graph) (X : Chain) (H : Validators) (T : Timing) (R : Run) (start : Nat) :
    Prop where
  /-- The honest validators of `X` are enough for a quorum, for any value. -/
  quorum : ∀ v, G.isQuorum X v H = true
  members : ∀ i, H i = true → G.mem X i = true ∧ i < G.N
  /-- Validators may start with any log, for example after a crash. -/
  logs : ∀ i, H i = true → ∃ log k, R.state i start = accOf G i log k
  rounds : ∀ i, H i = true → ∀ e ∈ (R.state i start).node.dag, e.info.ballot.round ≤ R.round i start
  acts : ∀ i, H i = true → ∀ t, start ≤ t →
    Acts G T.leader i (R.round i (t + 1)) (R.state i t) (R.state i (t + 1))
  /-- `Node` votes as soon as `poll` asks for it. -/
  prompt : ∀ i, H i = true → ∀ t, start ≤ t → (R.state i t).poll G i (R.round i t) = none
  /-- Ids identify messages. -/
  same : ∀ i j, H i = true → H j = true → ∀ t t', ∀ e ∈ (R.state i t).node.dag,
    ∀ e' ∈ (R.state j t').node.dag, e.msg.id = e'.msg.id → e.msg = e'.msg
  /-- A validator's messages reach the others in time. A proposal waits until its round. -/
  delivered : ∀ i j, H i = true → H j = true → ∀ t, start ≤ t → ∀ e ∈ (R.state i t).node.dag,
    e.msg.signer = i → e.info.ballot.round ≤ R.round j (t + T.delay) →
    ∃ e' ∈ (R.state j (t + T.delay)).node.dag, e'.msg = e.msg
  forward : ∀ i t, H i = true → R.round i t ≤ R.round i (t + 1)
  /-- A round ends once it has lasted its length and everybody else is known to have reached it. -/
  ends : ∀ i, H i = true → ∀ t, start ≤ t → ∀ r, (∀ j, H j = true → r ≤ R.round j t) →
    R.Open H X (t + max (T.length r) T.delay) → r < R.round i (t + max (T.length r) T.delay)
  /-- A validator enters a round because its last one ended, or because an honest validator is there
  (`joint_round`). -/
  enters : ∀ i, H i = true → ∀ t, start ≤ t → R.round i t < R.round i (t + 1) →
    (∃ j, H j = true ∧ R.round i (t + 1) ≤ R.round j t) ∨
    (R.round i (t + 1) = R.round i t + 1 ∧ ∃ s, s ≤ t ∧ s + T.length (R.round i t) ≤ t + 1 ∧
      R.round i s = R.round i t)
  /-- An honest leader proposes after a quarter of its round. -/
  proposes : ∀ r, H (T.leader r) = true → T.serves r → ∀ t, start < t →
    R.round (T.leader r) (t - 1) < r →
    (∀ s, t ≤ s → s ≤ t + T.length r / 4 + 1 → R.round (T.leader r) s = r) →
    R.Open H X (t + T.length r / 4) → R.Proposes G T X r (t + T.length r / 4)
  /-- An honest leader signs one proposal per round. -/
  once : ∀ r, H (T.leader r) = true → ∀ i j, H i = true → H j = true → ∀ t t',
    ∀ e ∈ (R.state i t).node.dag, ∀ e' ∈ (R.state j t').node.dag, ∀ v v',
    e.msg.body = some ⟨r, v⟩ → e'.msg.body = some ⟨r, v'⟩ → e.msg = e'.msg
  /-- Rounds get arbitrarily long. -/
  grows : ∀ n, ∃ r, ∀ r', r ≤ r' → n ≤ T.length r'
  /-- Honest leaders that serve `X` keep coming. -/
  rotates : ∀ n, ∃ r, n ≤ r ∧ H (T.leader r) = true ∧ T.serves r

end Progress
