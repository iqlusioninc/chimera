import HPaxos.Graph

/-!
# How chains settle merges themselves

A transcription of `State::settle`, `State::exit` and the lane part of `State::execute` in
`crates/merge/src/state.rs`, for chains that share few validators. See `docs/low-overlap.md`.

A chain is reduced to the merged blocks that it has applied, newest first. In Rust, that list is a
height and a digest that commits to all of it. What merged blocks do to accounts is in `Merge`.
-/

namespace Exit
open HPaxos (Chain)

/-- What a block header says: `lane_height` and `lane_tip`, and `yielded`. -/
structure Lane (V : Type) where
  applied : List V
  yielded : Bool
deriving DecidableEq

/-- `Exit` in `tx.rs`. A mark is what a finalized header of the partner says. -/
inductive Exit (V : Type) where
  | yield
  | abort (mark : Lane V)
  | follow (mark : Lane V) (merges : List V)

def Exit.mark? {V : Type} : Exit V → Option (Lane V)
  | .yield => none
  | .abort m => some m
  | .follow m _ => some m

/-- The part of a block that is about merges. `claims` is what its header says. -/
structure Block (V : Type) where
  exit : Option (Exit V)
  claims : Lane V

variable {V : Type} [DecidableEq V]

/-- `State::settle`. `history` is what this validator's lane has decided. -/
def Lane.settle (s : Lane V) (history : List V) (height : Nat) : Option (Lane V) :=
  if height = s.applied.length then some s
  else if height < s.applied.length ∨ history.length < height ∨ s.yielded
    ∨ history.drop (history.length - s.applied.length) ≠ s.applied then none
  else some { s with applied := history.drop (history.length - height) }

/-- How a chain may settle merges itself, given `give_up`, when it made its open join, and the time. -/
abbrev Rule (V : Type) :=
  Nat → Chain → Option Nat → Nat → Lane V → Exit V → Option (Lane V)

/-- `State::exit`. `skip` is `Merge::Skip`, and `merges` in `follow` has the newest one first. -/
def exit (skip : V) : Rule V := fun giveUp c opened time s e =>
  if giveUp = 0 then none else
  match e with
  | .yield => match opened with
    | none => none
    | some t =>
      if c = .B ∧ s.yielded = false ∧ t + giveUp ≤ time then some { s with yielded := true } else none
  | .abort mark =>
    if c = .A ∧ mark.yielded = true ∧ mark.applied = s.applied then some ⟨skip :: s.applied, false⟩
    else none
  | .follow mark merges =>
    if merges ≠ [] ∧ mark.applied = merges ++ s.applied then some ⟨mark.applied, false⟩ else none

/-- What `State::execute` does with that part of a block. -/
def execute (rule : Rule V) (giveUp : Nat) (c : Chain) (opened : Option Nat) (time : Nat)
    (s : Lane V) (history : List V) (b : Block V) : Option (Lane V) :=
  let next := match b.exit with
    | some e => rule giveUp c opened time s e
    | none => s.settle history b.claims.applied.length
  if next = some b.claims then next else none

/-! ## Both chains -/

/-- `other` chain. -/
def other : Chain → Chain
  | .A => .B
  | .B => .A

/-- Where both chains are, and everything that their finalized headers ever said. -/
structure World (V : Type) where
  now : Chain → Lane V
  past : Chain → List (Lane V)

def World.start : World V := ⟨fun _ => ⟨[], false⟩, fun _ => [⟨[], false⟩]⟩

def World.put (w : World V) (c : Chain) (s : Lane V) : World V :=
  ⟨fun c' => if c' = c then s else w.now c', fun c' => if c' = c then s :: w.past c else w.past c'⟩

/-- One chain finalizes a block. `lane c below v` means that some honest validator's lane decided `v`
for chain `c` on top of `below`.

* `lanes`: a history that contains what the chain has applied goes on with what the lane decided.
* `genuine`: a certificate only exists for what the partner has finalized before. -/
inductive Step (rule : Rule V) (giveUp : Nat) (lane : Chain → List V → V → Prop)
    (opened : Option Nat) (time : Nat) (w : World V) : World V → Prop where
  | block (c : Chain) (history : List V) (b : Block V) (s : Lane V)
    (lanes : ∀ xs v below, history = xs ++ v :: below → (w.now c).applied <:+ below → lane c below v)
    (genuine : ∀ e m, b.exit = some e → e.mark? = some m → m ∈ w.past (other c))
    (valid : execute rule giveUp c opened time (w.now c) history b = some s) :
    Step rule giveUp lane opened time w (w.put c s)

/-- What can happen from `w` on, at any times. -/
inductive Reach (rule : Rule V) (giveUp : Nat) (lane : Chain → List V → V → Prop) (w : World V) :
    World V → Prop where
  | refl : Reach rule giveUp lane w w
  | step {w' w'' : World V} {opened : Option Nat} {time : Nat} :
    Reach rule giveUp lane w w' → Step rule giveUp lane opened time w' w'' →
    Reach rule giveUp lane w w''

/-- What a number of blocks can do while chain B's open join is from `opened` and it is `time`. -/
inductive Path (rule : Rule V) (giveUp : Nat) (lane : Chain → List V → V → Prop)
    (opened time : Nat) (w : World V) : Nat → World V → Prop where
  | refl : Path rule giveUp lane opened time w 0 w
  | step {k : Nat} {w' w'' : World V} : Path rule giveUp lane opened time w k w' →
    Step rule giveUp lane (some opened) time w' w'' → Path rule giveUp lane opened time w (k + 1) w''

end Exit
