import HPaxos.Dag
import Merge.Model
import Exit.Model
import Restart.Model
import Rollup.Exec

/-!
# Does the Rust code behave like the model?

Replays traces written by the `trace` tests in `crates/hpaxos` and `crates/merge`. Each line is a
tag, the input as numbers, `=`, and what the Rust code computed. The proofs do not use this file.
-/

open HPaxos (Chain Ballot)

/-- Reads numbers off the front of a line. -/
abbrev Parse := StateT (List Nat) Option

def next : Parse Nat := do
  match ← get with
  | [] => failure
  | x :: rest => set rest; return x

def times {α : Type} (p : Parse α) : Nat → Parse (List α)
  | 0 => return []
  | k + 1 => do return (← p) :: (← times p k)

/-- A length followed by that many items. -/
def many {α : Type} (p : Parse α) : Parse (List α) := do times p (← next)

def chain : Parse Chain := do return if (← next) == 0 then .A else .B

def flag (b : Bool) : Nat := if b then 1 else 0

def counted (l : List Nat) : List Nat := l.length :: l

/-! ## Voting rules -/

/-- `Graph::new`, or `Graph::with_few_shared` if values need `r` shared validators. -/
def build (n : Nat) (a b : Nat × Nat) (abort r : Nat) : HPaxos.Graph :=
  let mem : Chain → HPaxos.Validators
    | .A => fun i => decide (a.1 ≤ i ∧ i < a.2)
    | .B => fun i => decide (b.1 ≤ i ∧ i < b.2)
  if r = 0 then .plain n mem else .lowOverlap n mem abort r

structure Voting where
  graph : HPaxos.Graph
  depth : Chain → Nat
  node : HPaxos.Node

def showBallot : Option Ballot → List Nat
  | none => [0]
  | some b => [1, b.round, b.value]

def message : Parse HPaxos.Msg := do
  let id ← next
  let signer ← next
  let proposal := (← next) == 1
  let ballot : Ballot := ⟨← next, ← next⟩
  return ⟨id, signer, if proposal then some ballot else none, ← many next⟩

def stepVoting (s : Voting) (tag : String) : Parse (Voting × List Nat) := do
  if tag == "G" then
    let n ← next
    let a := (← next, ← next)
    let b := (← next, ← next)
    let graph := build n a b (← next) (← next)
    -- Computed once, because it is needed for every message.
    let real := (graph.maxDepth .A, graph.maxDepth .B)
    let real := if (← next) == 1 then (1, 1) else real
    let depth : Chain → Nat := fun | .A => real.1 | .B => real.2
    return (⟨graph, depth, .empty⟩, [real.1, real.2])
  else
    let m ← message
    let known := s.node.dag.any (·.msg.id == m.id)
    let node := s.node.insert s.graph s.depth m
    let decided := showBallot node.decided.a ++ showBallot node.decided.b
    let result := if known then [2] else
      match node.dag.getLast? with
      | some e =>
        if node.dag.length == s.node.dag.length then [0] else
        [1] ++ counted e.info.history.mergeSort ++ [e.info.ballot.round, e.info.ballot.value]
          ++ counted e.info.caught.eraseDups.mergeSort
          ++ [flag e.info.fresh.a, flag e.info.fresh.b, e.info.depth.a, e.info.depth.b]
      | none => [0]
    return ({ s with node }, result ++ decided)

/-! ## Acceptors -/

structure Voter where
  graph : HPaxos.Graph
  me : Nat
  round : Nat
  acceptor : Restart.Acceptor

def stepVoter (s : Voter) (tag : String) : Parse (Voter × List Nat) := do
  if tag == "A" then
    let n ← next
    let a := (← next, ← next)
    let b := (← next, ← next)
    let graph := build n a b (← next) (← next)
    return (⟨graph, ← next, 0, .new⟩, [])
  else
    let m ← message
    let known := s.acceptor.node.dag.any (·.msg.id == m.id)
    let (result, acceptor) := match s.acceptor.add s.graph s.me m with
      | none => (0, s.acceptor)
      | some a => (if known then 2 else 1, a)
    let round ← next
    let vote := match acceptor.poll s.graph s.me round with
      | none => [0]
      | some refs => 1 :: counted refs
    return ({ s with acceptor, round }, result :: counted acceptor.tips ++ vote)

/-! ## Merges -/

structure Chains where
  n : Nat
  state : Chain → Merge.State n
  history : Chain → Merge.History n

variable {n : Nat}

def account : Parse (Fin n) := do
  let i ← next
  if h : i < n then return ⟨i, h⟩ else failure

def op : Parse (Merge.Op n) := do
  if (← next) == 0 then return .move (← chain) (← account) (← account) (← next)
  else return .require (← chain) (← account) (← next)

def request : Parse (Merge.Request n) := do
  let ops ← many op
  let nonce ← next
  let (payer, bidA, bidB) ← if (← next) == 0 then pure (none, 0, 0)
    else pure (some (← account), ← next, ← next)
  let expires ← next
  let room ← next
  return ⟨ops, nonce, payer, bidA, bidB, expires, room, ← many account⟩

def join : Parse (Merge.Join n) := do
  return ⟨← next, ← many (do return ⟨← request, (← next) == 1⟩),
    ← many (do return (← account, ← next)), ← next, ← next⟩

def merged : Parse (Merge.Merged n) := do
  match ← next with
  | 0 => return .execute (← join) (← join)
  | 1 => return .abort (← chain) (← join)
  | _ => return .skip

def transfer : Parse (Merge.Transfer n) := do
  return ⟨← chain, ← account, ← account, ← next, ← next, ← next, (← next) == 1⟩

/-- What a chain starts with, in period 0. -/
def demand : Parse Merge.Demand := do
  return ⟨← next, ← next, 0, ← next, ← next⟩

def put {α : Type} (f : Chain → α) (c : Chain) (x : α) : Chain → α := fun c' =>
  if c' = c then x else f c'

/-- Requests per world, as in `trace.rs`. Their nonces are the numbers below this. -/
def requests : Nat := 24

def showState (c : Chain) (s : Merge.State n) : List Nat :=
  let all := List.finRange n
  let tries := s.tries.map (·.2.1)
  let spent := s.spent.map (·.2.1)
  all.map s.balance ++ all.map (fun a => flag (s.locks c a)) ++ [s.laneHeight, s.height, s.time]
    ++ all.map s.nonce ++ all.map (fun a => flag (s.known a)) ++ [s.joined, s.closed .A, s.closed .B, s.fees]
    ++ [s.demand.bid, s.demand.before, s.demand.period, s.demand.joins, s.demand.bytes]
    ++ (List.range requests).flatMap fun i => [tries.count i, flag (spent.contains i)]

def showJoin (j : Merge.Join n) : List Nat :=
  let request (r : Merge.Request n) :=
    counted' (r.ops.map fun
      | .move c a b x => [0, if c = .A then 0 else 1, a.val, b.val, x]
      | .require c a x => [1, if c = .A then 0 else 1, a.val, x])
    ++ [r.nonce] ++ (match r.payer with | none => [0] | some p => [1, p.val, r.bidA, r.bidB])
    ++ [r.expires, r.room]
    ++ counted (r.signers.map (·.val))
  j.seq :: counted' (j.programs.map fun p => request p.request ++ [flag p.last])
    ++ counted' (j.locked.map fun p => [p.1.val, p.2]) ++ [j.asks, j.period]
where counted' (l : List (List Nat)) : List Nat := l.length :: l.flatten

def showView (v : Merge.View n) : List Nat :=
  [Chain.A, .B].flatMap fun c => (List.finRange n).flatMap fun a =>
    match v c a with | none => [0] | some x => [1, x]

def stepMerge (s : Chains) (tag : String) : Parse (Chains × List Nat) := do
  match tag with
  | "S" =>
    let n ← next
    let bidA ← next
    let feeA ← next
    let keyA ← next
    let demandA ← demand
    let a := (← times next n).toArray
    let bidB ← next
    let feeB ← next
    let keyB ← next
    let demandB ← demand
    let b := (← times next n).toArray
    let state : Chain → Merge.State n
      | .A => { Merge.State.new (fun i => a[i]!) bidA feeA keyA with demand := demandA }
      | .B => { Merge.State.new (fun i => b[i]!) bidB feeB keyB with demand := demandB }
    return (⟨n, state, fun _ => .empty⟩, [])
  | "J" =>
    let c ← chain
    let rs ← many request
    return (s, match (s.state c).join c rs with
      | none => [0]
      | some (_, j) => 1 :: showJoin j)
  | "V" => return (s, [flag (← merged (n := s.n)).verify])
  | "D" =>
    let c ← chain
    let m ← merged
    let h := (s.history c).decided m
    let closed := (h.closed .A, h.closed .B)
    let h := { h with closed := fun | .A => closed.1 | .B => closed.2 }
    let result := match h.effects.getLast? with
      | some (some r) =>
        [1, flag (r.closes .A), flag (r.closes .B)]
          ++ counted (r.outcomes.map fun (id, ran) => 2 * id.2.1 + flag ran).mergeSort
          ++ showView r.writes
      | _ => [0]
    return ({ s with history := put s.history c h },
      [h.effects.length, closed.1, closed.2] ++ result)
  | "B" =>
    let c ← chain
    let b : Merge.Block s.n := ⟨← chain, ← next, ← next, ← many transfer,
      ← if (← next) == 0 then pure none else some <$> join⟩
    return match (s.state c).execute c (s.history c) b with
      | none => (s, [0])
      | some t =>
        -- Look everything up once, so that long runs stay fast.
        let balance := Array.ofFn t.balance
        let nonce := Array.ofFn t.nonce
        let known := Array.ofFn t.known
        let closed := (t.closed .A, t.closed .B)
        let t := { t with
          balance := fun i => balance[i]!, nonce := fun i => nonce[i]!
          known := fun i => known[i]!
          closed := fun | .A => closed.1 | .B => closed.2 }
        ({ s with state := put s.state c t }, 1 :: showState c t)
  | _ => failure

/-! ## Exits -/

/-- Merged blocks are numbers here, newest first. `Merge::Skip` is 0. -/
def lane : Parse (Exit.Lane Nat) := do return ⟨← many next, (← next) == 1⟩

def stepExit (_ : Unit) (tag : String) : Parse (Unit × List Nat) := do
  if tag ≠ "E" then failure
  let giveUp ← next
  let c ← chain
  let opened ← if (← next) == 0 then pure none else some <$> next
  let time ← next
  let state ← lane
  let history ← many next
  let exit ← match ← next with
    | 0 => pure none
    | 1 => pure (some .yield)
    | 2 => some <$> .abort <$> lane
    | _ => pure (some (.follow (← lane) (← many next)))
  let block : Exit.Block Nat := ⟨exit, ← lane⟩
  return ((), match Exit.execute (Exit.exit 0) giveUp c opened time state history block with
    | none => [0]
    | some s => [1, s.applied.length, flag s.yielded])

/-! ## Rollups -/

/-- A merge with what it does to one asset. -/
structure Moved where
  id : Nat
  old : Nat × Nat
  new : Nat × Nat
deriving DecidableEq

def side (p : Nat × Nat) : Chain → Nat
  | .A => p.1
  | .B => p.2

def moves : Rollup.Moves Moved := ⟨fun v c => side v.old c, fun v c => side v.new c⟩

def moved : Parse Moved := do
  return ⟨← next, (← next, ← next), (← next, ← next)⟩

def act : Parse (Rollup.Act Moved) := do
  match ← next with
  | 0 => return .apply none
  | 1 => return .apply (some (← moved))
  | 2 => return .join (← next)
  | _ => return .withdraw (← next)

structure Settling where
  wait : Nat
  world : Rollup.World Moved
  /-- The contract at the start of every L1 block so far, the newest first. -/
  past : List (Rollup.World Moved)

/-- Looks everything up once, so that long runs stay fast. -/
def flat (w : Rollup.World Moved) (used : Nat) : Rollup.World Moved :=
  let both {α : Type} (f : Chain → α) : Chain → α :=
    let (a, b) := (f .A, f .B)
    fun | .A => a | .B => b
  let slots := (Array.range (used + 2)).map w.slots
  { w with
    slots := fun i => slots[i]?.getD ⟨none, none, false⟩
    posted := both w.posted, proven := both w.proven, bridge := both w.bridge
    paid := both w.paid, left := both w.left }

def showSettling (w : Rollup.World Moved) (decided : Nat) : List Nat :=
  let state (r : Rollup.State Moved) := [r.closed.length]
    ++ (match r.held with | none => [0] | some h => [1, h]) ++ [r.free, r.out]
  let outcome (k : Nat) := match (w.slots k).outcome w.time with
    | none => 0
    | some none => 1
    | some (some v) => v.id + 2
  (List.range (decided + 1)).map outcome
    ++ (match (w.slots decided).deadline with | none => [0] | some d => [1, d])
    ++ [Chain.A, .B].flatMap fun c =>
      [w.bridge c, w.paid c, flag (w.left c)] ++ state (w.proven c) ++ counted' (w.posted c |>.map state)
where counted' (l : List (List Nat)) : List Nat := l.length :: l.flatten

def stepSettling (s : Settling) (tag : String) : Parse (Settling × List Nat) := do
  if tag == "S" then
    let wait ← next
    let tokens := (← next, ← next)
    let world := .start (side tokens)
    return (⟨wait, world, [world]⟩, [])
  let decided ← next
  if tag == "R" then
    -- The L1 drops its last blocks, and this one starts instead.
    let past := s.past.drop (← next)
    let some world := past.head? | failure
    return ({ s with world, past }, showSettling world decided)
  let call : Rollup.Call Moved ← match tag with
    | "N" => pure (.block (← next))
    | "P" => pure (.batch (← chain) (← many act))
    | "Q" => pure (.prove (← chain) (← next))
    | "V" => pure (.revert (← chain) (← next))
    | "U" => pure (.run (← next) (← moved))
    | "K" => pure (.skip (← next))
    | "Y" => pure (.pay (← chain) (← next))
    | "L" => pure (.leave (← chain) (← many act))
    | _ => failure
  match Rollup.exec moves s.wait s.world call with
  | none => return (s, [0])
  | some w =>
    let world := flat w decided
    let past := if tag == "N" then world :: s.past else s.past
    return ({ s with world, past }, 1 :: showSettling world decided)

/-- Replays one file. Returns the number of lines, or fails at the first difference. -/
def replay {σ : Type} (path : String) (start : σ)
    (step : σ → String → Parse (σ × List Nat)) : IO Nat := do
  let mut state := start
  let mut count := 0
  for line in ← IO.FS.lines path do
    count := count + 1
    let bad {α : Type} (why : String) : IO α :=
      throw <| IO.userError s!"{path}:{count}: {why}\n  {line}"
    let [input, expected] := line.splitOn " =" | bad "malformed line"
    let numbers (words : List String) := (words.filter (· ≠ "")).mapM String.toNat?
    let tag :: words := input.splitOn " " | bad "no tag"
    let some input := numbers words | bad "not a number"
    let some expected := numbers (expected.splitOn " ") | bad "not a number"
    let some ((state', result), []) := (step state tag).run input | bad "cannot parse"
    unless result == expected do bad s!"the model computes {result}"
    state := state'
  return count

def main (args : List String) : IO UInt32 := do
  let [voting, acceptors, merges, exits, rollups] := args
    | throw <| IO.userError "usage: conform VOTING_TRACE ACCEPTOR_TRACE MERGE_TRACE EXIT_TRACE ROLLUP_TRACE"
  let a ← IO.asTask (prio := .dedicated)
    (replay voting ⟨.plain 0 fun _ _ => false, fun _ => 1, .empty⟩ stepVoting)
  let c ← IO.asTask (prio := .dedicated)
    (replay acceptors ⟨.plain 0 fun _ _ => false, 0, 0, .new⟩ stepVoter)
  let b ← replay merges ⟨0, fun _ => .new (fun _ => 0) 0 0 0, fun _ => .empty⟩ stepMerge
  let e ← replay exits () stepExit
  let r ← replay rollups ⟨1, .start fun _ => 0, []⟩ stepSettling
  let a ← IO.ofExcept a.get
  let c ← IO.ofExcept c.get
  if a < 1000 || b < 1000 || c < 1000 || e < 1000 || r < 1000 then
    throw <| IO.userError s!"traces are too short: {a}, {c}, {b}, {e} and {r} lines"
  IO.println s!"The model matches the Rust code on {a} voting steps, {c} acceptor steps, {b} \
    merge steps, {e} exits and {r} steps of rollups."
  return 0
