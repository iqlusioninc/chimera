# Merges between rollups

**Status:** a design. Nothing of it is built. The rules of the L1 contract are [model-checked](#what-was-checked) on short runs.

Two rollups with their own sequencers settle on the same L1. Can a program run on both, or on neither, without a bridge that
sends messages back and forth?

**Yes, and they need no shared validators.** Chimera's chains need them because nobody else can decide for both. Rollups already
follow somebody who can:

> Each rollup joins a merge in its own batches, as chains do today. A contract on the L1 runs the merge if both joins are proven before a deadline.
> If not, it is skipped. Both rollups read that from the L1.

It fits **ZK rollups on one L1 that want to keep their own sequencers**. See [below](#when-to-use-something-else) for the others.

## How a merge works

1. **Request.** A user sends a signed program to both sequencers, as today.
2. **Join.** Each rollup checks the program, charges for it, locks the accounts it needs, and writes their values into its batch.
3. **Prove.** Each rollup proves that batch to the L1, as it does anyway. The first proven join starts the clock of this merge.
4. **Run.** Anybody sends the merge to the contract, with a proof of what it does to both sides, and the new values of all locked accounts. The
   contract checks that both joins are proven and open, and that it is before the deadline.
5. **Apply.** Each rollup reads the L1. If the merge ran, it writes the new values. If the deadline passed first, it changes nothing.
   Either way it unlocks.

Merges between two rollups are numbered, and each has one outcome. A rollup has one open join per partner at most. **Nobody has to send a skip**:
if nothing ran before the deadline, everybody can see that on the L1.

## The rules

Each of them is needed. [Without it](#what-was-checked), something breaks even if nobody cheats, or a rollup only loses batches that it had not proven.

| Rule | Without it |
| --- | --- |
| **A merge has a deadline.** | If the partner never joins, the locks stay forever. |
| **The contract runs nothing at the deadline or later.** | One rollup has skipped the merge when the other one runs it. |
| **A rollup tells the time by the L1 block that it has read,** never by its own clock. | It skips a merge that ran in an L1 block that it has not read yet. |
| **The contract only takes batches that read an L1 block which is still on the chain.** | After a reorg, a rollup keeps what it got from a merge that never happened. |
| **Joins have to be proven,** not just posted. | A rollup drops the join, spends the tokens, and the partner has them, too. |
| **Running a merge also moves the tokens behind it** from one rollup's bridge to the other's. | The receiving rollup cannot pay out. |
| **Who leaves a dead rollup gets what the merges on the L1 made of the accounts,** and waits for the deadline if one is open. | They withdraw tokens that a merge already moved. |

The last two are easy to miss, because they are not about the merge itself. Rollups often let users leave with their last
proven state if the sequencer is gone. That code has to know about merges.

A rollup that joined can always unlock without its partner: it proves its join, waits for the deadline, and reads the L1. Chains with few
[shared validators](low-overlap.md#what-it-costs) cannot do that. The difference is that here both sides always hear the same
decision, so there is no point of no return.

### Reorgs

Neither rollup has to wait until an L1 block is final. If the L1 drops the block in which a merge ran, it also drops all batches that
read it, on both rollups. Then the merge can run again, or not, but the rollups still agree. Users who rely on it before the L1 is final
take the same risk as with any deposit.

## What changes from Chimera today

| Part | For rollups |
| --- | --- |
| Joins, locks, bids, fees per key, expiry | Same. |
| `resolve`, which runs programs on the values in both joins | Same idea, but it runs in a proof and not on every validator. |
| Merges without effect, `Merge::Skip` | Same effect, but nobody has to propose it. |
| Heterogeneous Paxos, the lane, the point of no return, `Exit` | Gone. The L1 decides. |
| Certificates of the partner's quorum | Replaced by validity proofs. |
| Limits on faulty shared validators | Gone. Whoever trusts the L1 and both proof systems trusts this. |
| Merge theorems in [`proofs`](../proofs/README.md#merges-merge) | Should carry over, since they only ask that both sides agree on the list of merges. `Finalized` would have to follow from the proofs of a rollup. |
| The voting proofs | Not needed. |

**The two rollups can have different VMs.** Neither runs the other's code. It only writes the new values of accounts that it had locked, which the proof covers. But
both need the interface: lock accounts for a join, say what is in them, and write values from outside.

### Why the new values have to be on the L1

A rollup that only sees a commitment to them could not go on if whoever ran the merge kept them secret. So the contract has to check that they
are published, for example in a blob that the proof refers to. The joins need not be published again, since the proof covers them.
Chimera's merged blocks can have up to 3 MiB. A blob has 128 KiB, so programs would have to be charged for what they write.

### Assets that cross over

Tokens on a rollup are backed by a bridge on the L1. If a merge moves 5 tokens from A to B, B's users can withdraw them there. So the
contract moves 5 tokens from A's bridge to B's when the merge runs, and the proof has to say how many. This needs a shared bridge, or
bridges that trust the contract. **It is the hardest part to add to a rollup that exists.** Merges that keep each asset on its rollup, such as swapping
tokens of A for tokens of B between two users with accounts on both, do not need it.

## What it costs

- **Time.** Accounts are locked from the join until the rollup reads the outcome: the time to prove both joins and put them on the L1, then to prove the
  merge, and one more L1 block. If the partner does not come, it is until the deadline. On Ethereum, a block takes 12 seconds, and
  how long proofs take depends on the rollups. That is fine for liquidations and large trades, and too slow to compete for small ones.
- **The deadline is a compromise.** It has to leave time to prove the second join and the merge. Longer than that only helps partners who make
  others wait.
- **L1 fees.** For checking one more proof, and for the data. Many programs can share a merge.
- **Trust.** A bug in one rollup's proof system can now take tokens from the other rollup's bridge, up to what merges can move. The contract should
  limit how much that is in a day.

## Making it faster

Both of these are left for later, and **neither is model-checked**.

**Run merges on joins that are posted but not proven.** Each rollup's next proof then depends on the other's join being proven. This saves the
time of the proofs, but if one rollup cannot prove its join, the other one has to undo everything since. That only makes sense for rollups that
run each other's nodes, and even then one can stop the other.

**Sequencers who confirm early.** If both rollups have committees of sequencers that share enough members, they can use today's protocol to agree on
a merge within seconds. The L1 still decides. So what they confirm only holds if it gets to the contract before the deadline, and users should know that
the committee's word can be broken. A committee that breaks it can be punished, because its signatures contradict the L1.

## When to use something else

| Case | Better |
| --- | --- |
| One operator sequences both rollups | It can build both blocks together, and needs no locks. The L1 still has to accept both or neither. |
| Optimistic rollups | Joins count as proven only after days. Without waiting, both can be rolled back together. |
| Different L1s | Nobody decides for both. Use shared validators, as Chimera does today, or a bridge. |
| Rollups on a chain that only stores data | The same rules work without a contract, if both rollups' nodes check each other's proofs and run the rules themselves. The tokens would need another solution. |
| Payments from one rollup to another | A message is enough. Nothing has to be locked. |

## What was checked

[`rollup.rs`](../crates/merge/examples/rollup.rs) tries every order of events:

```sh
cargo run --release -p chimera-merge --example rollup         # half a minute
cargo run --release -p chimera-merge --example rollup deep    # longer runs, takes minutes
```

Alice has a token on rollup A. A merge moves it to Bob on rollup B. They have two tries, and either may withdraw to the L1. Anybody
can do anything that the contract accepts, or nothing: batches can read old L1 blocks, come late, be reverted before they are proven, and a rollup
can die. The L1 can drop its last one or two blocks, and batches from there can come back later. The deadline is two blocks after the first proven join.

After every step, it checks that:

- both rollups have applied the same merges, and agree which of them ran,
- each bridge can pay all that is proven,
- there is one token in total, whenever both have applied the same merges,
- and each rollup that has joined can unlock by itself.

| Rules | Result |
| --- | --- |
| The proposal, 10 L1 blocks | Nothing wrong |
| The proposal, 8 blocks and a revert | Nothing wrong |
| The proposal, 6 blocks and a reorg | Nothing wrong, in 19.8 million states |
| The proposal, 4 blocks, a reorg and a revert | Nothing wrong, in 8.9 million states |
| No deadline | **A rollup cannot unlock without its partner** |
| Merges may run late | **One rollup runs the merge, the other skips it** |
| A rollup uses its own clock | **One rollup runs the merge, the other skips it** |
| Batches from before a reorg count | **A bridge cannot pay what it owes** |
| Joins need no proof | **A bridge cannot pay what it owes** |
| The tokens stay in the first bridge | **A bridge cannot pay what it owes** |
| Leaving a dead rollup ignores merges | **A bridge cannot pay what it owes** |

The program prints the shortest way to break each. For example, with its own clock:

> A joins and proves. In the next L1 block, B joins and proves, and the merge runs. In the one after that, the deadline is over. A has not read the block with the merge, and
> skips it. B has, and runs it.

What this does not show:

- **Only short runs,** with one token and two merges. There is at most one reorg, and one time that a rollup reverts batches. Rollups never read
  an L1 block older than the last three.
- **It leaves out what cannot matter,** such as when exactly the L1 pays. We compared it with a search that does not, in 7 short runs, also with
  broken rules. Both could reach the same outcomes. With reorgs, that search is too slow for more than 2 blocks.
- **It assumes that proofs are right,** and that a rollup's proof covers which L1 block it has read.
- **It does not model the program itself.** That both sides get the values they should is what the [merge theorems](../proofs/README.md#merges-merge) are about.
- **It is about what can happen, not about when.** Fees, how long proofs take, and sequencers that leave out programs are not in it.

## Building it

1. **A model of the contract in Lean.** For runs of any length: both rollups agree on the list of merges, and bridges can pay. The checks above show which
   rules it needs.
2. **The contract,** with a stand-in for the proofs, and two small rollups that run the present state machine. Tests replay random runs against
   the model.
3. **`resolve` in a zkVM.** It is a pure function already, but the EVM adapter would run in there, too. This decides how large merges can be.
4. **A real rollup.** Joins and outcomes can be a predeployed contract for a start, like today's [system contract](contract-calls.md). Locks have to be in
   the state transition.
5. **The bridge,** and leaving a dead rollup.

Steps 1 and 2 show whether this is worth it, and need no partner. Step 4 does.

## Open questions

1. **How long should the deadline be?** Proposed: fixed for each pair, twice what the slower rollup usually takes to prove a batch. Measure first.
2. **Who pays for running a merge?** Proposed: the bids that programs pay already. The contract gives them to whoever ran it, so nobody has to be
   appointed.
3. **More than two rollups in a merge?** The contract can wait for any number of joins, and the rules stay the same. Proposed: not at first. Each
   one more has to be on time.
4. **What if a rollup's operators can replace its state?** Many can, for emergencies. Proposed: a pair only merges if both have a delay on that which is longer than
   the deadline.
