import HPaxos.Graph

/-!
# Merged blocks

A transcription of how `crates/merge` joins, executes and aborts merges: `Request` in `tx.rs`,
`State` in `state.rs`, `resolve` and `Merger::decided` in `merger.rs`. Names match.

Accounts are `Fin n` for any `n`. A request is identified by its program and nonce, like the digest
in Rust. Signatures are modeled by who validly signed.
-/

namespace Merge
open HPaxos (Chain)

/-- `u64::MAX`, where checked additions fail. -/
def maxU64 : Nat := 2 ^ 64 - 1

variable {n : Nat}

/-- `Op` in `tx.rs`. -/
inductive Op (n : Nat) where
  | move (asset : Chain) (src dst : Fin n) (amount : Nat)
  | require (asset : Chain) (account : Fin n) (atLeast : Nat)
deriving DecidableEq

/-- `Request::id`. -/
abbrev Id (n : Nat) := List (Op n) × Nat

structure Request (n : Nat) where
  ops : List (Op n)
  nonce : Nat
  signers : List (Fin n)
deriving DecidableEq

def Request.id (r : Request n) : Id n := (r.ops, r.nonce)

def Op.touches (c : Chain) (a : Fin n) : Op n → Bool
  | .move x s d _ => x == c && (s == a || d == a)
  | .require x y _ => x == c && y == a

def touches (ops : List (Op n)) (c : Chain) (a : Fin n) : Bool := ops.any (Op.touches c a)

/-- One chain's side of `Request::footprint`. -/
def footprint (ops : List (Op n)) (c : Chain) : List (Fin n) :=
  (List.finRange n).filter (touches ops c)

/-- `Request::verify`. -/
def Request.verify (r : Request n) : Bool :=
  !(footprint r.ops .A).isEmpty && !(footprint r.ops .B).isEmpty
    && (List.finRange n).all fun a =>
      !(touches r.ops .A a || touches r.ops .B a) || r.signers.contains a

/-- `View` in `tx.rs`: balances of some accounts on both chains. -/
abbrev View (n : Nat) := Chain → Fin n → Option Nat

def View.set (v : View n) (c : Chain) (a : Fin n) (x : Nat) : View n :=
  fun c' a' => if c' = c ∧ a' = a then some x else v c' a'

def Op.run (v : View n) : Op n → Option (View n)
  | .move x s d m =>
    match v x s with
    | none => none
    | some p =>
      if p < m then none
      else
        let v := v.set x s (p - m)
        match v x d with
        | none => none
        | some q => if maxU64 < q + m then none else some (v.set x d (q + m))
  | .require x a k =>
    match v x a with
    | none => none
    | some b => if b < k then none else some v

/-- `Request::execute`. -/
def execute : List (Op n) → View n → Option (View n)
  | [], v => some v
  | op :: ops, v =>
    match op.run v with
    | none => none
    | some v => execute ops v

/-- `Join`. -/
structure Join (n : Nat) where
  request : Request n
  locked : List (Fin n × Nat)
deriving DecidableEq

def Join.id (j : Join n) : Id n := j.request.id

/-- The balance a join promises for an account. -/
def Join.lookup (j : Join n) (a : Fin n) : Option Nat :=
  (j.locked.find? (·.1 == a)).map (·.2)

/-- `Merge` in `tx.rs`. A claim is reduced to the join it proves. What its certificate proves is
the assumption `Genuine` below. -/
inductive Merged (n : Nat) where
  | execute (a b : Join n)
  | abort (chain : Chain) (join : Join n)

/-- The part of `verify_claim` that does not concern certificates. -/
def verifyJoin (c : Chain) (j : Join n) : Bool :=
  j.request.verify && j.locked.map (·.1) == footprint j.request.ops c

/-- `verify_merge`. -/
def Merged.verify : Merged n → Bool
  | .execute a b => a.id == b.id && verifyJoin .A a && verifyJoin .B b
  | .abort c j => verifyJoin c j

/-- `Resolution`. -/
structure Resolution (n : Nat) where
  request : Id n
  writes : Option (View n)

def joinedView (a b : Join n) : View n
  | .A => a.lookup
  | .B => b.lookup

/-- `resolve`. -/
def resolve : Merged n → Resolution n
  | .execute a b => ⟨a.id, execute a.request.ops (joinedView a b)⟩
  | .abort _ j => ⟨j.id, none⟩

/-- `History`. -/
structure History (n : Nat) where
  height : Nat
  resolutions : List (Nat × Resolution n)
  settled : List (Id n × Nat)

def History.empty : History n := ⟨0, [], []⟩

/-- `Merger::decided`. -/
def History.decided (h : History n) (m : Merged n) : History n :=
  let r := resolve m
  if h.settled.any (·.1 == r.request) then { h with height := h.height + 1 }
  else ⟨h.height + 1, h.resolutions ++ [(h.height + 1, r)], h.settled ++ [(r.request, h.height + 1)]⟩

/-- The history after these merged blocks were decided, in order. -/
def ofLane (lane : List (Merged n)) : History n := lane.foldl History.decided .empty

/-- `History::settled`. -/
def History.isSettled (h : History n) (id : Id n) (height : Nat) : Bool :=
  h.settled.any fun p => p.1 == id && decide (p.2 ≤ height)

/-- `Transfer`. -/
structure Transfer (n : Nat) where
  asset : Chain
  src : Fin n
  dst : Fin n
  amount : Nat
  nonce : Nat
  signed : Bool

/-- `Block`, without its parent. -/
structure Block (n : Nat) where
  chain : Chain
  laneHeight : Nat
  transfers : List (Transfer n)
  joins : List (Join n)

/-- `State`. Rust remembers the ids of past joins. Here the whole joins are kept, but only their ids
are read. -/
structure State (n : Nat) where
  balance : Fin n → Nat
  lock : Fin n → Option (Id n)
  laneHeight : Nat
  height : Nat
  joined : List (Join n)
  nonce : Fin n → Nat

/-- `State::new`. -/
def State.new (balance : Fin n → Nat) : State n := ⟨balance, fun _ => none, 0, 0, [], fun _ => 0⟩

def update {α : Type} (f : Fin n → α) (a : Fin n) (x : α) : Fin n → α :=
  fun i => if i = a then x else f i

/-- `State::transfer`. -/
def State.transfer (c : Chain) (s : State n) (t : Transfer n) : Option (State n) :=
  if t.asset != c || t.nonce != s.nonce t.src || (s.lock t.src).isSome || (s.lock t.dst).isSome
      || decide (s.balance t.src < t.amount) || !t.signed then none
  else if maxU64 < s.balance t.dst + t.amount then none
  else
    let s' := { s with nonce := update s.nonce t.src (s.nonce t.src + 1) }
    if t.src = t.dst then some s'
    else some { s' with
      balance := update (update s.balance t.src (s.balance t.src - t.amount)) t.dst
        (s.balance t.dst + t.amount) }

/-- `State::join`. -/
def State.join (c : Chain) (s : State n) (r : Request n) : Option (State n × Join n) :=
  let own := footprint r.ops c
  if s.joined.any (·.id == r.id) || own.any (fun a => (s.lock a).isSome) || !r.verify then none
  else
    let j : Join n := ⟨r, own.map fun a => (a, s.balance a)⟩
    some ({ s with
      joined := j :: s.joined
      lock := fun a => if own.contains a then some r.id else s.lock a }, j)

/-- The loop body in `State::settle`. -/
def State.apply (c : Chain) (s : State n) (r : Resolution n) : State n :=
  { s with
    balance := fun a =>
      if s.lock a = some r.request then
        match r.writes with
        | some w => (w c a).getD 0
        | none => s.balance a
      else s.balance a
    lock := fun a =>
      let old := s.lock a -- Read once, or running the model takes exponential time.
      if old = some r.request then none else old }

def History.between (h : History n) (above upTo : Nat) : List (Nat × Resolution n) :=
  h.resolutions.filter fun p => decide (above < p.1) && decide (p.1 ≤ upTo)

/-- `State::settle`. -/
def State.settle (c : Chain) (h : History n) (s : State n) (upTo : Nat) : Option (State n) :=
  if upTo < s.laneHeight || h.height < upTo then none
  else some { ((h.between s.laneHeight upTo).foldl (fun s p => s.apply c p.2) s) with
    laneHeight := upTo }

/-- One step of the loop over joins in `State::execute`. -/
def joinStep (c : Chain) (h : History n) (upTo : Nat) (s : State n) (j : Join n) :
    Option (State n) :=
  if h.isSettled j.id upTo then none
  else match s.join c j.request with
    | none => none
    | some (s, j') => if j' = j then some s else none

/-- `State::execute`. -/
def State.execute (c : Chain) (h : History n) (s : State n) (b : Block n) : Option (State n) :=
  if b.chain != c then none
  else do
    let s ← s.settle c h b.laneHeight
    let s ← b.transfers.foldlM (State.transfer c) { s with height := s.height + 1 }
    b.joins.foldlM (joinStep c h b.laneHeight) s

/-- Accounts after a list of blocks, or `none` if one of them is invalid. -/
def run (c : Chain) (h : History n) (s : State n) (blocks : List (Block n)) : Option (State n) :=
  blocks.foldlM (State.execute c h) s

/-- The claim a merge carries for a chain. -/
def own (c : Chain) (a b : Join n) : Join n :=
  match c with
  | .A => a
  | .B => b

/-- What finality certificates give a chain within its fault limit: every executed merge carries a
join from that chain's own finalized blocks. -/
def Genuine (c : Chain) (blocks : List (Block n)) (lane : List (Merged n)) : Prop :=
  ∀ a b, .execute a b ∈ lane → ∃ x ∈ blocks, own c a b ∈ x.joins

/-- Units of the chain's asset in existence. -/
def total (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

end Merge
