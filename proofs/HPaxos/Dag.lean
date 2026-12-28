import HPaxos.Safety

/-!
# The algorithm

A transcription of `Dag` in `crates/hpaxos/src/dag.rs`. Function names match. Entries are kept in
insertion order, as in Rust, and a history lists message ids instead of positions.
-/

namespace HPaxos

/-- One value per chain, like the `[T; 2]` arrays in Rust. -/
structure Both (α : Type) where
  a : α
  b : α
deriving DecidableEq, Repr

def Both.get {α : Type} (x : Both α) : Chain → α
  | .A => x.a
  | .B => x.b

def Both.of {α : Type} (f : Chain → α) : Both α := ⟨f .A, f .B⟩

@[simp] theorem Both.get_of {α : Type} (f : Chain → α) (c : Chain) : (Both.of f).get c = f c := by
  cases c <;> rfl

/-- `Message`. A body of `none` is a vote and `some ballot` is a proposal. -/
structure Msg where
  id : Nat
  signer : Nat
  body : Option Ballot
  refs : List Nat
deriving DecidableEq, Repr

/-- `Info`. The history includes the message itself. -/
structure Info where
  history : List Nat
  ballot : Ballot
  caught : List Nat
  fresh : Both Bool
  depth : Both Nat
deriving DecidableEq, Repr

structure Entry where
  msg : Msg
  info : Info
deriving DecidableEq, Repr

abbrev DagState := List Entry

namespace Entry
def isVote (e : Entry) : Bool := e.msg.body.isNone
def attests (e : Entry) (c : Chain) : Bool := decide (0 < e.info.depth.get c)
end Entry

def maxStep (best : Option Ballot) (b : Ballot) : Option Ballot :=
  match best with
  | none => some b
  | some a => some (if a.lt b then b else a)

/-- `Iterator::max` over ballots. -/
def maxBallot (l : List Ballot) : Option Ballot := l.foldl maxStep none

/-- Entries in the union of the histories of `refs`, in insertion order. -/
def pastOf (d : DagState) (refs : List Nat) : List Entry :=
  d.filter fun e => d.any fun r => refs.contains r.msg.id && r.info.history.contains e.msg.id

/-- One step of the loop in `caught`. The first component lists the votes seen so far, newest
first, so that `find?` returns what the Rust map stores as the signer's last vote. -/
def caughtStep (state : List Entry × List Nat) (e : Entry) : List Entry × List Nat :=
  if e.isVote then
    (e :: state.1, match state.1.find? (fun p => p.msg.signer == e.msg.signer) with
      | some previous =>
        if e.info.history.contains previous.msg.id then state.2 else e.msg.signer :: state.2
      | none => state.2)
  else state

/-- `Dag::caught`. -/
def caughtIn (set : List Entry) : List Nat := (set.foldl caughtStep ([], [])).2

/-- `Dag::binding`. -/
def binding (G : Graph) (c : Chain) (caught : List Nat) (past : List Entry) : Option Ballot :=
  maxBallot ((past.filter fun x =>
    (x.attests .A && G.connected c .A caught.contains)
      || (x.attests .B && G.connected c .B caught.contains)).map (·.info.ballot))

/-- `Dag::is_fresh`. -/
def isFresh (G : Graph) (c : Chain) (ballot : Ballot) (caught : List Nat) (past : List Entry) :
    Bool :=
  match binding G c caught past with
  | none => true
  | some b => b.value == ballot.value

/-- Whether an entry counts toward quorum round `d` in `Dag::depth`. -/
def counts (c : Chain) (d : Nat) (x : Entry) : Bool :=
  if d = 1 then x.info.fresh.get c else decide (d - 1 ≤ x.info.depth.get c)

def signersOf (l : List Entry) : Validators := fun i => l.any (·.msg.signer == i)

/-- `Dag::depth`. `D` is the number of rounds needed, which is `max_depth` in Rust. -/
def depthIn (G : Graph) (D : Chain → Nat) (c : Chain) (value : Nat) (current : List Entry) : Nat :=
  ((((List.range (D c)).map (· + 1)).takeWhile fun d =>
    G.isQuorum c value (signersOf (current.filter (counts c d)))).getLast?).getD 0

/-- `Dag::evaluate`. Every reason to reject a message is `none`. -/
def evaluate (G : Graph) (D : Chain → Nat) (d : DagState) (m : Msg) : Option Info :=
  if !(G.mem .A m.signer || G.mem .B m.signer) then none
  else if !decide (m.refs.Pairwise (· < ·)) then none
  else if !(m.refs.all fun r => d.any (·.msg.id == r)) then none
  else
    let past := pastOf d m.refs
    let highest := maxBallot (past.map (·.info.ballot))
    let caught := caughtIn past
    let history := past.map (·.msg.id) ++ [m.id]
    match m.body with
    | some ballot =>
      if highest.any (fun h => !h.lt ballot) then none
      else some ⟨history, ballot, caught, ⟨false, false⟩, ⟨0, 0⟩⟩
    | none =>
      match highest with
      | none => none
      | some ballot =>
        let current := past.filter (·.info.ballot == ballot)
        let first := current.length == 1
        let fresh := Both.of fun c => first && isFresh G c ballot caught past
        let depth := Both.of fun c => depthIn G D c ballot.value current
        if !first && depth == ⟨0, 0⟩ then none
        else some ⟨history, ballot, caught, fresh, depth⟩

/-- `Dag`: the known messages and each chain's first decision. -/
structure Node where
  dag : DagState
  decided : Both (Option Ballot)
deriving DecidableEq, Repr

def Node.empty : Node := ⟨[], ⟨none, none⟩⟩

/-- `Dag::decide`, for one chain. -/
def decideFor (G : Graph) (D : Chain → Nat) (dag : DagState) (new : Info) (c : Chain)
    (old : Option Ballot) : Option Ballot :=
  if old.isSome || decide (new.depth.get c < D c) then old
  else if G.isQuorum c new.ballot.value (signersOf (dag.filter fun e =>
      e.info.ballot == new.ballot && decide (D c ≤ e.info.depth.get c))) then some new.ballot
  else none

/-- `Dag::insert`. Rejected messages change nothing. -/
def Node.insert (G : Graph) (D : Chain → Nat) (n : Node) (m : Msg) : Node :=
  if n.dag.any (·.msg.id == m.id) then n
  else match evaluate G D n.dag m with
    | none => n
    | some info =>
      let dag := n.dag ++ [⟨m, info⟩]
      ⟨dag, Both.of fun c => decideFor G D dag info c (n.decided.get c)⟩

/-- A node that received these messages in this order. -/
def run (G : Graph) (D : Chain → Nat) (messages : List Msg) : Node :=
  messages.foldl (Node.insert G D) Node.empty

end HPaxos
