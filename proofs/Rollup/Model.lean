import HPaxos.Graph

/-!
# Merges between rollups that settle on the same L1

The rules of the contract in `docs/rollups.md`, with sequencers that confirm merges early. Nothing in Rust
implements them yet.

A rollup is reduced to the merges it has applied and to how many tokens it has: those that its open join
locked, those withdrawn to the L1, and the rest. What merges do to accounts is in `Merge`.

This has no reorgs, and needs none. `Reach` is about any L1 chain that follows the rules. After a reorg
there is another one, and batches of the old one only count if the contract accepts them there, too.
-/

namespace Rollup
open HPaxos (Chain)

/-- What a merge does to the tokens on each rollup: how many the joins locked, and what becomes of them. -/
structure Moves (V : Type) where
  old : V → Chain → Nat
  new : V → Chain → Nat

/-- What the contract knows of one merge. -/
structure Slot (V : Type) where
  deadline : Option Nat
  ran : Option V
  /-- Whether it was skipped before the deadline. -/
  skipped : Bool

/-- What became of a merge, if that is settled at this time. `some none` means that it was skipped. -/
def Slot.outcome {V : Type} (s : Slot V) (time : Nat) : Option (Option V) :=
  match s.ran with
  | some v => some (some v)
  | none => if s.skipped then some none else
    match s.deadline with
    | some d => if d ≤ time then some none else none
    | none => none

/-- The state of a rollup after a batch. -/
structure State (V : Type) where
  /-- What became of the merges that it has applied, the oldest first. -/
  closed : List (Option V)
  /-- Tokens that its open join locked. -/
  held : Option Nat
  free : Nat
  /-- Tokens that were ever withdrawn to the L1. -/
  out : Nat

variable {V : Type}

/-- What a rollup gets back for its open join. -/
def gain (moves : Moves V) (c : Chain) : Option Nat → Option V → Nat
  | none, _ => 0
  | some h, none => h
  | some _, some v => moves.new v c

/-- What transactions in a rollup can do. Payments between its users change nothing here. A rollup may
apply **any** outcome of a merge, for example one that was only confirmed. The contract checks it later. -/
inductive Acts (moves : Moves V) (c : Chain) (r : State V) : State V → Prop where
  | done : Acts moves c r r
  | apply {s : State V} (o : Option V) : Acts moves c r s → Acts moves c r
      { s with closed := s.closed ++ [o], held := none, free := s.free + gain moves c s.held o }
  | join {s : State V} (h : Nat) : Acts moves c r s → s.held = none → h ≤ s.free →
    Acts moves c r { s with held := some h, free := s.free - h }
  | withdraw {s : State V} (x : Nat) : Acts moves c r s → x ≤ s.free →
    Acts moves c r { s with free := s.free - x, out := s.out + x }

/-- Everything that this state has applied is what the contract decided. -/
def Settled (slots : Nat → Slot V) (time : Nat) (r : State V) : Prop :=
  ∀ k o, r.closed[k]? = some o → (slots k).outcome time = some o

/-- The L1. -/
structure World (V : Type) where
  time : Nat
  slots : Nat → Slot V
  /-- Batches that are posted but not proven, the newest first. -/
  posted : Chain → List (State V)
  proven : Chain → State V
  /-- Tokens in the bridge of each rollup, and what it has paid out. -/
  bridge : Chain → Nat
  paid : Chain → Nat
  /-- Whether the rollup is dead, so that its users leave it. -/
  left : Chain → Bool

/-- `f`, except for one chain. -/
def put {α : Type} (f : Chain → α) (c : Chain) (x : α) : Chain → α := fun c' =>
  if c' = c then x else f c'

/-- All states of a rollup that can still count, the newest first. -/
def World.line (w : World V) (c : Chain) : List (State V) := w.posted c ++ [w.proven c]

/-- The state that the next batch goes on from. -/
def World.top (w : World V) (c : Chain) : State V := (w.posted c).headD (w.proven c)

/-- The first proven join starts the clock. -/
def note (wait time : Nat) (slots : Nat → Slot V) (r : State V) : Nat → Slot V := fun k =>
  if k = r.closed.length ∧ r.held.isSome ∧ (slots k).deadline = none then
    { slots k with deadline := some (time + wait) }
  else slots k

/-- What the contract checks. `Examples` shows what each of them is for. -/
structure Rules where
  /-- It runs a merge only before the deadline. -/
  punctual : Bool := true
  /-- It accepts a proof only if the batch applied what the contract decided. -/
  checked : Bool := true
  /-- It runs a merge only if both joins are proven, not just posted. -/
  proven : Bool := true
  /-- Running a merge moves the tokens from one bridge to the other. -/
  backing : Bool := true
  /-- Users who leave a dead rollup get what the merges made of it. -/
  careful : Bool := true
  /-- Running a merge needs a certificate of the committees. -/
  certified : Bool := true

/-- What happens on the L1. -/
inductive Event where
  | block
  | batch (c : Chain)
  | prove (c : Chain)
  | revert (c : Chain)
  | run
  | skip
  | pay (c : Chain)
  | leave (c : Chain)

/-- What the contract accepts. Anybody can do any of it at any time.

`cert k (some v)` means that the committees of sequencers certified that merge `k` runs `v`, and `cert k none`
that they certified that it is skipped. Nothing is assumed about them here.

* `prove`: any posted batch, with all before it.
* `revert`: a rollup can give up batches that are not proven, from any one on.
* `run`: the merge has to fit what the joins locked, and must not create tokens.
* `skip`: with a certificate, nobody has to wait for the deadline.
* `leave`: users of a dead rollup act for it. This allows more than withdrawals. -/
inductive Step (rules : Rules) (moves : Moves V) (cert : Nat → Option V → Prop) (wait : Nat)
    (w : World V) : Event → World V → Prop where
  | block (time : Nat) : w.time < time → Step rules moves cert wait w .block { w with time }
  | batch (c : Chain) (after : State V) : w.left c = false → Acts moves c (w.top c) after →
    Step rules moves cert wait w (.batch c)
      { w with posted := put w.posted c (after :: w.posted c) }
  | prove (c : Chain) (newer older : List (State V)) (r : State V) :
    w.left c = false → w.posted c = newer ++ r :: older →
    (rules.checked = true → Settled w.slots w.time r) →
    Step rules moves cert wait w (.prove c)
      { w with posted := put w.posted c newer, proven := put w.proven c r
               slots := note wait w.time w.slots r }
  | revert (c : Chain) (gone kept : List (State V)) : w.posted c = gone ++ kept →
    Step rules moves cert wait w (.revert c) { w with posted := put w.posted c kept }
  | run (k d : Nat) (v : V) : (rules.certified = true → cert k (some v)) →
    (w.slots k).ran = none → (w.slots k).skipped = false →
    (w.slots k).deadline = some d → (rules.punctual = true → w.time < d) →
    (∀ c, let r := if rules.proven then w.proven c else w.top c
      r.closed.length = k ∧ r.held = some (moves.old v c)) →
    moves.new v .A + moves.new v .B = moves.old v .A + moves.old v .B →
    Step rules moves cert wait w .run
      { w with slots := fun i => if i = k then { w.slots k with ran := some v } else w.slots i
               bridge := fun c =>
                if rules.backing then w.bridge c + moves.new v c - moves.old v c else w.bridge c }
  | skip (k : Nat) : cert k none → (w.slots k).ran = none →
    Step rules moves cert wait w .skip
      { w with slots := fun i => if i = k then { w.slots k with skipped := true } else w.slots i }
  | pay (c : Chain) (x : Nat) : w.paid c + x ≤ (w.proven c).out → x ≤ w.bridge c →
    Step rules moves cert wait w (.pay c)
      { w with bridge := put w.bridge c (w.bridge c - x), paid := put w.paid c (w.paid c + x) }
  | leave (c : Chain) (after : State V) : Acts moves c (w.proven c) after →
    (rules.careful = true → Settled w.slots w.time after) →
    Step rules moves cert wait w (.leave c)
      { w with posted := put w.posted c [], proven := put w.proven c after, left := put w.left c true }

/-- What can happen from `w` on, and in which order. -/
inductive Reach (rules : Rules) (moves : Moves V) (cert : Nat → Option V → Prop) (wait : Nat)
    (w : World V) : List Event → World V → Prop where
  | refl : Reach rules moves cert wait w [] w
  | step {es : List Event} {e : Event} {w' w'' : World V} : Reach rules moves cert wait w es w' →
    Step rules moves cert wait w' e w'' → Reach rules moves cert wait w (es ++ [e]) w''

/-- Two new rollups with these tokens. -/
def World.start (tokens : Chain → Nat) : World V where
  time := 0
  slots := fun _ => ⟨none, none, false⟩
  posted := fun _ => []
  proven := fun c => ⟨[], none, tokens c, 0⟩
  bridge := tokens
  paid := fun _ => 0
  left := fun _ => false

end Rollup
