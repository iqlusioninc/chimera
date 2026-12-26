import HPaxos.Main

/-!
# One validator, its log, and crashes

`Acceptor` transcribes `crates/hpaxos/src/acceptor.rs`. `Move`, `Replay` and `Step` cover what
`Node` and `Engine` in `crates/lane` do with votes. They allow more than the Rust code does: it runs
these steps in a fixed order, and here they may come in any order.
-/

namespace Restart
open HPaxos

/-- `Key` in `wire.rs`: one consensus instance. -/
structure Key where
  height : Nat
  parent : Nat
deriving DecidableEq, Repr

/-- What does not change during a validator's life. -/
structure Setup where
  graph : Graph
  me : Nat
  genesis : Nat
  /-- `Signed::id`: the digest of a message's instance, signer, body and references. -/
  digest : Key → Nat → Option Ballot → List Nat → Nat

/-- `Acceptor`. -/
structure Acceptor where
  node : Node
  tips : List Nat
  last : Option (Nat × Ballot × Both Nat)
deriving DecidableEq

def Acceptor.new : Acceptor := ⟨.empty, [], none⟩

/-- `BTreeSet::insert`. -/
def insertTip (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: insertTip x l

/-- `Acceptor::receive`, except for the draft. `none` is an error. -/
def Acceptor.add (G : Graph) (me : Nat) (a : Acceptor) (m : Msg) : Option Acceptor :=
  if a.node.dag.any (·.msg.id == m.id) then some a
  else match evaluate G G.maxDepth a.node.dag m with
    | none => none
    | some info => some {
        node := a.node.insert G G.maxDepth m
        tips := insertTip m.id (a.tips.filter fun t => !info.history.contains t)
        last := if m.signer == me && m.body.isNone then some (m.id, info.ballot, info.depth) else a.last }

/-- The depths of the last vote, if it was in this ballot. -/
def Acceptor.voted (a : Acceptor) (ballot : Ballot) : Option (Both Nat) :=
  match a.last with
  | some (_, b, depth) => if b = ballot then some depth else none
  | none => none

/-- Whether the last vote was for a ballot of round `r`. -/
def Acceptor.votedIn (a : Acceptor) (r : Nat) : Bool :=
  match a.last with
  | some (_, b, _) => b.round == r
  | none => false

/-- References of the first vote in a ballot, given its proposal: the proposal and the last vote. -/
def Acceptor.firstRefs (a : Acceptor) (p : Entry) : List Nat :=
  match a.last with
  | some (id, _, _) =>
    if p.info.history.contains id then [p.msg.id]
    else if id < p.msg.id then [id, p.msg.id] else [p.msg.id, id]
  | none => [p.msg.id]

/-- `Acceptor::poll`: the references of the vote to cast now, if any. `round` is the round last
passed to `Acceptor::enter`. -/
def Acceptor.poll (G : Graph) (me round : Nat) (a : Acceptor) : Option (List Nat) :=
  match maxBallot (a.node.dag.map (·.info.ballot)) with
  | none => none
  | some ballot =>
    if ballot.round < round then none
    else match a.voted ballot with
    | some depth =>
      match evaluate G G.maxDepth a.node.dag ⟨0, me, none, a.tips⟩ with
      | none => none
      | some info =>
        if depth.a < info.depth.a ∨ depth.b < info.depth.b then some a.tips else none
    | none =>
      if a.votedIn ballot.round then none
      else match a.node.dag.find? (·.msg.body == some ballot) with
      | none => none
      | some p =>
        (evaluate G G.maxDepth a.node.dag ⟨0, me, none, a.firstRefs p⟩).map fun _ => a.firstRefs p

abbrev Record := Key × Msg

def update {α β : Type} [DecidableEq α] (f : α → β) (a : α) (x : β) : α → β :=
  fun i => if i = a then x else f i

/-- The parts of `Node` that decide which instances are open. -/
structure NodeState where
  slots : Key → Option Acceptor
  cursor : Chain → Option Key

variable (S : Setup)

def Setup.first : Key := ⟨1, S.genesis⟩

/-- `Node::new` with an empty log. -/
def NodeState.init : NodeState where
  slots := update (fun _ => none) S.first (some .new)
  cursor c := if S.graph.mem c S.me then some S.first else none

def NodeState.set (s : NodeState) (k : Key) (a : Acceptor) : NodeState :=
  { s with slots := update s.slots k (some a) }

/-- `Node::open`. -/
def NodeState.open (s : NodeState) (k : Key) : NodeState :=
  match s.slots k with
  | some _ => s
  | none => s.set k .new

/-- The parts of `Node::advance`. -/
inductive Move : NodeState → NodeState → Prop
  /-- A chain decided its current instance and goes on to the next. -/
  | advance {s c k a b} : s.cursor c = some k → s.slots k = some a →
      a.node.decided.get c = some b →
      Move s { s.open ⟨k.height + 1, b.value⟩ with
        cursor := update s.cursor c (some ⟨k.height + 1, b.value⟩) }
  /-- An instance below everything the validator works on is forgotten. Rust also waits until
  both chains decided it and `retention` more heights passed. -/
  | drop {s k} : (∀ c k', s.cursor c = some k' → k.height < k'.height) →
      Move s { s with slots := update s.slots k none }

inductive Moves : NodeState → NodeState → Prop
  | refl {s} : Moves s s
  | step {s t u} : Moves s t → Move t u → Moves s u

/-- `Node::advance` returns only when no chain can go on. -/
def Quiet (s : NodeState) : Prop :=
  ∀ c k a, s.cursor c = some k → s.slots k = some a → a.node.decided.get c = none

/-- `Node::new` after reading this log. -/
inductive Replay : List Record → NodeState → Prop
  | nil : Replay [] (.init S)
  | record {log s s' k m a a'} : Replay log s → s.slots k = some a →
      a.add S.graph S.me m = some a' → Moves (s.set k a') s' → Quiet s' →
      Replay (log ++ [(k, m)]) s'
  /-- The instance is not open, so the record is ignored. -/
  | skip {log s k m} : Replay log s → s.slots k = none → Replay (log ++ [(k, m)]) s

/-- A validator with its disk. -/
structure Machine where
  node : NodeState
  /-- `Output::records`: messages not yet written. -/
  queue : List Record
  /-- What was written to the log. -/
  log : List Record
  /-- How many of those entries survive a power loss for certain. -/
  durable : Nat
  /-- Own votes that ever left the machine. Only used to state the result. -/
  sent : List Record

def Machine.start : Machine := ⟨.init S, [], [], 0, []⟩

/-- The vote that `Node::vote` signs. -/
def Setup.vote (k : Key) (refs : List Nat) : Msg := ⟨S.digest k S.me none refs, S.me, none, refs⟩

def Setup.isOwnVote (m : Msg) : Bool := m.signer == S.me && m.body.isNone

inductive Step : Machine → Machine → Prop
  /-- `Node::settle` accepts a message, or `Node::propose` adds a proposal of its own. Others cannot
  sign for this validator, so its own votes only come back if it sent them. -/
  | learn {σ : Machine} {k m a a'} : σ.node.slots k = some a →
      (∀ e ∈ a.node.dag, e.msg.id ≠ m.id) →
      m.id = S.digest k m.signer m.body m.refs →
      (m.signer = S.me → m.body = none → (k, m) ∈ σ.sent) →
      a.add S.graph S.me m = some a' →
      Step σ { σ with node := σ.node.set k a', queue := σ.queue ++ [(k, m)] }
  /-- `Node::vote`, in any round. -/
  | vote {σ : Machine} {k a a' refs round} : σ.node.slots k = some a →
      a.poll S.graph S.me round = some refs →
      a.add S.graph S.me (S.vote k refs) = some a' →
      Step σ { σ with node := σ.node.set k a', queue := σ.queue ++ [(k, S.vote k refs)] }
  | move {σ : Machine} {s} : Move σ.node s → Step σ { σ with node := s }
  /-- `Engine` writes the queue, and syncs if it holds a vote of its own. Rust also syncs for its
  own proposals. -/
  | flush {σ : Machine} : Step σ { σ with
      queue := []
      log := σ.log ++ σ.queue
      durable := if σ.queue.any (S.isOwnVote ·.2) then (σ.log ++ σ.queue).length
        else σ.durable }
  /-- `Engine` sends only once everything is written. This covers new votes and answers to
  requests, which can contain any vote in memory. -/
  | send {σ : Machine} {k a e} : σ.queue = [] → σ.node.slots k = some a → e ∈ a.node.dag →
      e.msg.signer = S.me → e.msg.body = none → Step σ { σ with sent := (k, e.msg) :: σ.sent }
  /-- The process or the machine stops at any moment, even while writing, and starts again. Entries
  that were not durable may be lost, from some point on. What is read back at the start is durable,
  as `commonware_runtime::Storage` guarantees. -/
  | crash {σ : Machine} {n s} : σ.durable ≤ n → Replay S ((σ.log ++ σ.queue).take n) s →
      Step σ { σ with
        node := s
        queue := []
        log := (σ.log ++ σ.queue).take n
        durable := ((σ.log ++ σ.queue).take n).length }

/-- Everything that can happen to a validator, including any number of crashes. -/
inductive Reachable : Machine → Prop
  | start : Reachable (.start S)
  | step {σ σ'} : Reachable σ → Step S σ σ' → Reachable σ'

/-- Digests identify what they are computed from. -/
def IdealDigest (digest : Key → Nat → Option Ballot → List Nat → Nat) : Prop :=
  ∀ k s b r k' s' b' r', digest k s b r = digest k' s' b' r' → k = k' ∧ s = s' ∧ b = b' ∧ r = r'

end Restart
