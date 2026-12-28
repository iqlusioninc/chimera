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

/-- `Request::id`: the program, the nonce, the payer, both bids and when it expires. -/
abbrev Id (n : Nat) := List (Op n) × Nat × Option (Fin n) × Nat × Nat × Nat

instance : DecidableEq (Id n) :=
  have : DecidableEq (Option (Fin n) × Nat × Nat × Nat) := inferInstance
  have : DecidableEq (Nat × Option (Fin n) × Nat × Nat × Nat) := inferInstance
  instDecidableEqProd

/-- `Request`, with its `Fee`. Without a payer, Rust counts the bids as zero. `room` is `Request::room`,
which the model cannot compute. -/
structure Request (n : Nat) where
  ops : List (Op n)
  nonce : Nat
  payer : Option (Fin n)
  bidA : Nat
  bidB : Nat
  expires : Nat
  room : Nat
  signers : List (Fin n)
deriving DecidableEq

def Request.id (r : Request n) : Id n := (r.ops, r.nonce, r.payer, r.bidA, r.bidB, r.expires)

/-- `Request::expired`, which only depends on the id. -/
def Id.expired (time : Nat) (id : Id n) : Bool := decide (id.2.2.2.2.2 < time)

/-- `MAX_EXPIRY`. -/
def maxExpiry : Nat := 86400000

/-- `Request::early`, which only depends on the id. -/
def Id.early (time : Nat) (id : Id n) : Bool := decide (time + maxExpiry < id.2.2.2.2.2)

def Op.touches (c : Chain) (a : Fin n) : Op n → Bool
  | .move x s d _ => x == c && (s == a || d == a)
  | .require x y _ => x == c && y == a

def touches (ops : List (Op n)) (c : Chain) (a : Fin n) : Bool := ops.any (Op.touches c a)

/-- One chain's side of `Request::footprint`. -/
def footprint (ops : List (Op n)) (c : Chain) : List (Fin n) :=
  (List.finRange n).filter (touches ops c)

/-- `Request::bid`. -/
def Request.bid (r : Request n) (c : Chain) : Nat :=
  if r.payer.isNone then 0 else match c with | .A => r.bidA | .B => r.bidB

/-- `Request::cost`: the bid for every slot that the program uses on the chain. -/
def Request.cost (r : Request n) (c : Chain) : Nat := r.bid c * (footprint r.ops c).length

/-- `Request::owners`. -/
def Request.owns (r : Request n) (a : Fin n) : Bool :=
  touches r.ops .A a || touches r.ops .B a || r.payer == some a

/-- `Request::verify`. -/
def Request.verify (r : Request n) : Bool :=
  !(footprint r.ops .A).isEmpty && !(footprint r.ops .B).isEmpty
    && (List.finRange n).all fun a => !r.owns a || r.signers.contains a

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

/-- `Request::execute`. If a step fails, the whole program does. -/
def execute : List (Op n) → View n → Option (View n)
  | [], v => some v
  | op :: ops, v =>
    match op.run v with
    | none => none
    | some v => execute ops v

/-- `Program` in `tx.rs`. -/
structure Program (n : Nat) where
  request : Request n
  last : Bool
deriving DecidableEq

def ids (ps : List (Program n)) : List (Id n) := ps.map (·.request.id)

/-- Whether one of the programs touches the account on this chain. -/
def used (ps : List (Program n)) (c : Chain) (a : Fin n) : Bool :=
  ps.any fun p => touches p.request.ops c a

/-- `Join`. -/
structure Join (n : Nat) where
  seq : Nat
  programs : List (Program n)
  locked : List (Fin n × Nat)
  asks : Nat
  period : Nat
deriving DecidableEq

/-- The balance a join promises for an account. -/
def Join.lookup (j : Join n) (a : Fin n) : Option Nat :=
  (j.locked.find? (·.1 == a)).map (·.2)

/-- `Merge` in `tx.rs`. A claim is reduced to the join it proves. What its certificate proves is
the assumption `Genuine` below. -/
inductive Merged (n : Nat) where
  | execute (a b : Join n)
  | abort (chain : Chain) (join : Join n)
  | skip
deriving DecidableEq

/-- `Join::verify`. Rust also demands that programs are sorted by their bids, which implies that they
differ. The order does not matter here. -/
def verifyJoin (c : Chain) (j : Join n) : Bool :=
  !j.programs.isEmpty && decide (ids j.programs).Nodup && j.programs.all (·.request.verify)
    && j.locked.map (·.1) == (List.finRange n).filter (used j.programs c)

/-- `verify_merge`. -/
def Merged.verify : Merged n → Bool
  | .execute a b => verifyJoin .A a && verifyJoin .B b
  | .abort c j => verifyJoin c j
  | .skip => true

/-- The join of a chain that a merged block closes. -/
def Merged.claim (c : Chain) : Merged n → Option (Join n)
  | .execute a b => some (match c with | .A => a | .B => b)
  | .abort c' j => if c' = c then some j else none
  | .skip => none

/-- `Resolution`. -/
structure Resolution (n : Nat) where
  closes : Chain → Bool
  outcomes : List (Id n × Bool)
  writes : View n
  skips : Bool

def joinedView (a b : Join n) : View n
  | .A => a.lookup
  | .B => b.lookup

/-- The programs that both joins contain. -/
def shared (a b : Join n) : List (Request n) :=
  (a.programs.filter fun p => (ids b.programs).contains p.request.id).map (·.request)

/-- Runs programs one after the other. One that fails changes nothing. -/
def runAll : List (Request n) → View n → View n
  | [], v => v
  | r :: rs, v => runAll rs ((execute r.ops v).getD v)

/-- Which of them take effect. -/
def results : List (Request n) → View n → List (Id n × Bool)
  | [], _ => []
  | r :: rs, v => (r.id, (execute r.ops v).isSome) :: results rs ((execute r.ops v).getD v)

/-- Programs that only `a` contains, and that its chain gives up on. -/
def dropped (a b : Join n) : List (Id n × Bool) :=
  ((ids (a.programs.filter (·.last))).filter fun id => !(ids b.programs).contains id).map (·, false)

/-- `resolve`. -/
def resolve : Merged n → Resolution n
  | .execute a b =>
    let view := joinedView a b
    ⟨fun _ => true, results (shared a b) view ++ dropped a b ++ dropped b a,
      runAll (shared a b) view, false⟩
  | .abort c j =>
    ⟨fun c' => c == c', (ids (j.programs.filter (·.last))).map (·, false), fun _ _ => none, false⟩
  | .skip => ⟨fun _ => true, [], fun _ _ => none, true⟩

/-- `History`. `effects` has an entry for every merged block, which is `none` if the block has no
effect. -/
structure History (n : Nat) where
  closed : Chain → Nat
  effects : List (Option (Resolution n))

def History.empty : History n := ⟨fun _ => 0, []⟩

/-- `History::fits`. -/
def History.fits (h : History n) (m : Merged n) : Bool :=
  [Chain.A, .B].all fun c => match m.claim c with
    | some j => j.seq == h.closed c + 1
    | none => true

/-- `Merger::decided`. -/
def History.decided (h : History n) (m : Merged n) : History n :=
  if h.fits m then
    ⟨fun c => h.closed c + if (resolve m).closes c then 1 else 0, h.effects ++ [some (resolve m)]⟩
  else { h with effects := h.effects ++ [none] }

/-- The history after these merged blocks were decided, in order. -/
def ofLane (lane : List (Merged n)) : History n := lane.foldl History.decided .empty

/-- `Transfer`. -/
structure Transfer (n : Nat) where
  asset : Chain
  src : Fin n
  dst : Fin n
  amount : Nat
  fee : Nat
  nonce : Nat
  signed : Bool

/-- `Block`, without its parent, and without programs that only concern one chain. -/
structure Block (n : Nat) where
  chain : Chain
  time : Nat
  laneHeight : Nat
  transfers : List (Transfer n)
  join : Option (Join n)

/-- `Demand`. -/
structure Demand where
  bid : Nat
  before : Nat
  period : Nat
  joins : Nat
  bytes : Nat

/-- `PERIOD`. -/
def period : Nat := 10000

/-- `BUSY`. -/
def busy : Nat := 393216

/-- `Demand::step`. -/
def Demand.step (least : Nat) (d : Demand) : Demand :=
  let bid := max d.bid least
  let change := (bid + 7) / 8
  ⟨if d.joins * busy < d.bytes then min maxU64 (bid + change) else max least (bid - change),
    bid, d.period + 1, 0, 0⟩

/-- `Demand::advance`, for a number of periods. Rust stops early if nothing changes any more. -/
def Demand.advance (least : Nat) (d : Demand) : Nat → Demand
  | 0 => d
  | k + 1 => (d.step least).advance least k

/-- `State`. Rust only keeps the locked slots of the open join, and counts `tries`. -/
structure State (n : Nat) where
  balance : Fin n → Nat
  openJoin : Option (Join n)
  laneHeight : Nat
  height : Nat
  joined : Nat
  closed : Chain → Nat
  tries : List (Id n)
  spent : List (Id n)
  nonce : Fin n → Nat
  fees : Nat
  minBid : Nat
  minFee : Nat
  keyFee : Nat
  known : Fin n → Bool
  time : Nat
  demand : Demand

/-- `State::new`. -/
def State.new (balance : Fin n → Nat) (minBid minFee keyFee : Nat) : State n :=
  ⟨balance, none, 0, 0, 0, fun _ => 0, [], [], fun _ => 0, 0, minBid, minFee, keyFee, fun _ => false, 0,
    ⟨0, 0, 0, 0, 0⟩⟩

def update {α : Type} (f : Fin n → α) (a : Fin n) (x : α) : Fin n → α :=
  fun i => if i = a then x else f i

/-- Whether the open join has locked an account. -/
def State.locks (c : Chain) (s : State n) (a : Fin n) : Bool :=
  match s.openJoin with
  | some j => used j.programs c a
  | none => false

/-- `State::key_fees`. -/
def State.keyFees (s : State n) (who : Fin n → Bool) : Nat :=
  s.keyFee * (List.finRange n).countP fun a => who a && !s.known a

/-- `Keys::learn`. -/
def State.learn (s : State n) (who : Fin n → Bool) : State n :=
  { s with known := fun a => s.known a || who a }

/-- `State::transfer`. -/
def State.transfer (c : Chain) (s : State n) (t : Transfer n) : Option (State n) :=
  let fee := t.fee + s.keyFees (· == t.src)
  let paid := update s.balance t.src (s.balance t.src - (t.amount + fee))
  if t.asset != c || t.nonce != s.nonce t.src || s.locks c t.src || s.locks c t.dst
      || decide (t.fee < s.minFee) || decide (s.balance t.src < t.amount + fee) || !t.signed
  then none
  else if maxU64 < paid t.dst + t.amount || maxU64 < s.fees + fee then none
  else some { s.learn (· == t.src) with
    nonce := update s.nonce t.src (s.nonce t.src + 1)
    balance := update paid t.dst (paid t.dst + t.amount)
    fees := s.fees + fee }

/-- `State::price`. -/
def State.price (c : Chain) (s : State n) (r : Request n) : Nat := r.cost c + s.keyFees r.owns

/-- `State::current_bid`. -/
def State.currentBid (s : State n) : Nat := max s.demand.bid s.minBid

/-- `State::accepted_bid`. -/
def State.acceptedBid (s : State n) : Nat := max (min s.currentBid s.demand.before) s.minBid

/-- `State::pay` for a join, and learning the keys. -/
def State.pay (c : Chain) (s : State n) (r : Request n) : Option (State n) :=
  if r.bid c < s.acceptedBid || maxU64 < s.price c r then none
  else if s.price c r = 0 then some (s.learn r.owns)
  else match r.payer with
    | none => none
    | some p =>
      if s.balance p < s.price c r || maxU64 < s.fees + s.price c r then none
      else some { s.learn r.owns with
        balance := update s.balance p (s.balance p - s.price c r)
        fees := s.fees + s.price c r }

/-- `MAX_TRIES`. -/
def maxTries : Nat := 3

/-- `State::admit`. -/
def State.admit (c : Chain) (s : State n) (r : Request n) : Option (State n × Program n) :=
  if s.spent.contains r.id || !r.verify || r.id.expired s.time || r.id.early s.time then none
  else
    let tries := s.tries.count r.id
    match if tries = 0 then s.pay c r else some s with
    | none => none
    | some s => some ({ s with tries := r.id :: s.tries }, ⟨r, decide (maxTries ≤ tries + 1)⟩)

def State.admitAll (c : Chain) (s : State n) : List (Request n) → Option (State n × List (Program n))
  | [] => some (s, [])
  | r :: rs =>
    match s.admit c r with
    | none => none
    | some (s, p) =>
      match s.admitAll c rs with
      | none => none
      | some (s, ps) => some (s, p :: ps)

/-- `State::join`. -/
def State.join (c : Chain) (s : State n) (rs : List (Request n)) : Option (State n × Join n) :=
  if s.joined != s.closed c || rs.isEmpty || !decide (rs.map (·.id)).Nodup then none
  else match s.admitAll c rs with
    | none => none
    | some (s, ps) =>
      let locked := ((List.finRange n).filter (used ps c)).map fun a => (a, s.balance a)
      let j : Join n := ⟨s.joined + 1, ps, locked, s.currentBid, s.demand.period⟩
      some ({ s with
        openJoin := some j
        joined := s.joined + 1
        demand := { s.demand with
          joins := s.demand.joins + 1
          bytes := s.demand.bytes + (rs.map (·.room)).sum } }, j)

/-- The programs of the open join that a skipped merge gives up, because this was their last try. -/
def State.givesUp (c : Chain) (s : State n) (r : Resolution n) (id : Id n) : Bool :=
  r.skips && s.joined != s.closed c && decide (maxTries ≤ s.tries.count id)

/-- `State::apply`, with `State::skip`. -/
def State.apply (c : Chain) (s : State n) (r : Resolution n) : State n :=
  { s with
    balance := fun a =>
      if r.closes c && s.locks c a then (r.writes c a).getD (s.balance a) else s.balance a
    openJoin := if r.closes c then none else s.openJoin
    joined := if r.skips && s.joined == s.closed c then s.joined + 1 else s.joined
    closed := fun c' => s.closed c' + if r.closes c' then 1 else 0
    tries := s.tries.filter fun id => !(r.outcomes.map (·.1)).contains id && !s.givesUp c r id
    spent := r.outcomes.map (·.1) ++ s.tries.filter (s.givesUp c r) ++ s.spent }

/-- The loop in `State::settle`: applies `d` merged blocks after the first `k`. -/
def State.advance (c : Chain) (h : History n) (s : State n) (k : Nat) : Nat → State n
  | 0 => s
  | d + 1 =>
    match h.effects[k + d]? with
    | some (some r) => (s.advance c h k d).apply c r
    | _ => s.advance c h k d

/-- `State::settle`. -/
def State.settle (c : Chain) (h : History n) (s : State n) (upTo : Nat) : Option (State n) :=
  if upTo < s.laneHeight || h.effects.length < upTo then none
  else some { s.advance c h s.laneHeight (upTo - s.laneHeight) with laneHeight := upTo }

/-- How `State::execute` checks the join in a block. -/
def joinStep (c : Chain) (s : State n) : Option (Join n) → Option (State n)
  | none => some s
  | some j =>
    match s.join c (j.programs.map (·.request)) with
    | none => none
    | some (s, j') => if j' = j then some s else none

/-- `KEEP_SPENT`. -/
def keepSpent : Nat := 60000

/-- `State::begin`, for a time that is not before the last block's. -/
def State.begin (c : Chain) (s : State n) (time : Nat) : State n :=
  { s with
    height := s.height + 1
    time
    demand := s.demand.advance s.minBid (time / period - s.demand.period)
    tries := if s.joined = s.closed c then s.tries.filter (!Id.expired time ·) else s.tries
    spent := s.spent.filter (!Id.expired (time - keepSpent) ·) }

/-- `State::execute`. -/
def State.execute (c : Chain) (h : History n) (s : State n) (b : Block n) : Option (State n) :=
  if b.chain != c then none
  else do
    let s ← s.settle c h b.laneHeight
    if b.time < s.time then none
    else do
      let s ← b.transfers.foldlM (State.transfer c) (s.begin c b.time)
      joinStep c s b.join

/-- Accounts after a list of blocks, or `none` if one of them is invalid. -/
def run (c : Chain) (h : History n) (s : State n) (blocks : List (Block n)) : Option (State n) :=
  blocks.foldlM (State.execute c h) s

/-- What finality certificates give a chain within its fault limit: every merged block only carries
joins from that chain's own finalized blocks. -/
def Genuine (c : Chain) (blocks : List (Block n)) (lane : List (Merged n)) : Prop :=
  ∀ m ∈ lane, ∀ j, m.claim c = some j → ∃ x ∈ blocks, x.join = some j

/-- Units of the chain's asset in existence. -/
def total (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

end Merge
