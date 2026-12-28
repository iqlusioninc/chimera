# Merges between rollups

**Status:** a design. Nothing of it is built. The rules of the L1 contract are [proven in Lean](#what-was-checked) for runs of any length.

Two rollups with their own sequencers settle on the same L1. Can a program run on both, or on neither, without a bridge that
sends messages back and forth, and can users know the result before the L1 does?

**Yes.** Two parts do different jobs:

> **The committees of sequencers confirm** a merge with heterogeneous Paxos, as Chimera's validators do today. Both rollups go on from there at once.
>
> **A contract on the L1 decides.** It runs the merge if both joins are proven before a deadline. If not, it is skipped.

The tokens in the bridges never depend on the committees, only on the L1 and the proofs. If the committees fail, users lose time and what
they were told early, but no bridge owes more than it has.

It fits **ZK rollups on one L1 that want to keep their own sequencers**. See [below](#when-to-use-something-else) for the others.

## How a merge works

1. **Request.** A user sends a signed program to both sequencer committees, as today.
2. **Join.** Each rollup checks the program, charges for it, locks the accounts it needs, and writes their values into its batch. Its committee
   certifies the batch.
3. **Confirm.** Both committees vote on the merge together. The certificate says what it does to both sides, or that it is skipped.
4. **Go on.** Each rollup applies that in its next batch and unlocks. **Users see the result here,** before anything is proven.
5. **Prove.** Each rollup proves its join to the L1, as it does with all batches anyway. The first proven join starts the clock of this merge.
6. **Run.** Anybody sends the certificate to the contract, with a proof of what the merge does, and the new values of all locked accounts. The
   contract checks that both joins are proven and open, and that it is before the deadline.
7. **Settle.** Now the contract accepts proofs of the batches from step 4, because they applied what it decided.

Merges between two rollups are numbered, and each has one outcome. A rollup has one open join per partner at most. **Nobody has to send a skip**:
if nothing ran before the deadline, everybody can see that on the L1. With a certificate for a skip, nobody has to wait for the deadline either.

Nobody has to wait for the L1 between these steps. All proofs can be made ahead, and steps 5 to 7 fit into one L1 block,
also for several merges in a row.

## Fast confirmations

**How fast?** Once both joins are certified, it takes four message delays without failures: a proposal and three rounds of votes. That is the same
[protocol](../README.md) that Chimera's chains use, and the committees have to share enough members for it, like chains do today.

**What does a confirmation promise?** As long as no more sequencers are faulty than the committees tolerate:

- There is one outcome per merge. Nobody can get a certificate for another one.
- A confirmed skip is certain, even if nobody tells the L1.
- A confirmed merge runs, **unless a join is not proven before the deadline**, or nobody sends the certificate by then. Anybody who has it can send it.

**What if a confirmed merge misses the deadline?** Then it is skipped on both rollups. Both have to give up the batches that they built on it, and make new
ones. That undoes what users did since, also those who had nothing to do with the merge. So this is the price: **for unproven batches, each rollup now depends on the
other one to prove in time.** The committees should only confirm merges while there is plenty of time left, and rollups should limit how much they build on
merges that the L1 has not run.

**What if a committee stalls?** Then nothing is confirmed. After the deadline, the merge is skipped, and each rollup unlocks by itself. Chimera's chains with
few [shared validators](low-overlap.md#what-it-costs) have a point of no return, where one has to hear from the other. Here there is none, because both can ask the L1.

**What if too many sequencers are faulty?** They can confirm two outcomes, but the contract still runs only one. Whoever relied on the other one was lied to, and can prove it with the
two certificates, so these sequencers can be punished. The contract still keeps the rollups in step and the bridges backed.

A rollup may also wait for the L1 instead of using confirmations. The other one does not have to know.

## The rules

Each of them is needed. [Without it](#what-was-checked), something breaks.

| Rule | Without it |
| --- | --- |
| **A merge has a deadline.** | If the partner never joins, the locks stay forever. |
| **The contract runs nothing at the deadline or later.** | A merge that everybody saw skipped still runs. |
| **The contract accepts a proof only if the batch applied what the contract decided.** | A rollup can prove that it skipped a merge that ran, and the tokens are on both. |
| **Joins have to be proven,** not just posted. | A rollup drops the join, spends the tokens, and the partner has them, too. |
| **Running a merge needs a certificate of the committees.** | Anybody can run a merge that was confirmed as skipped, or one with other joins than the confirmed ones. |
| **Running a merge also moves the tokens behind it** from one rollup's bridge to the other's. | The receiving rollup cannot pay out. |
| **Who leaves a dead rollup gets what the merges on the L1 made of the accounts,** and waits for the deadline if one is open. | They withdraw tokens that a merge already moved. |

The last two are easy to miss, because they are not about the merge itself. Rollups often let users leave with their last
proven state if the sequencer is gone. That code has to know about merges.

For the third rule, the proof of a batch has to say which outcomes it applied, and the contract compares them with its own. A rollup that waits for the L1
passes this if it goes by an L1 block that is still on the chain, and never by its own clock.

A rollup that joined can always unlock without its partner: it proves its join, waits for the deadline, and proves one more batch.

### Reorgs

Neither rollup has to wait until an L1 block is final. If the L1 drops the block in which a merge ran, it also drops the proofs that came after it, on
both rollups. The contract on the new chain checks them again. The certificate is still valid, so anybody can run the same merge again. If
that comes too late, it counts as a missed deadline.

## What changes from Chimera today

| Part | For rollups |
| --- | --- |
| Joins, locks, bids, fees per key, expiry | Same. |
| `resolve`, which runs programs on the values in both joins | Same idea, but it runs in a proof and not on every validator. |
| Heterogeneous Paxos and the lane | Same, run by the committees of sequencers. They confirm, and the L1 decides. |
| Merges without effect, `Merge::Skip` | Same effect, but if nobody proposes one, the deadline does it. |
| The point of no return, `Exit` | Gone. If the committees are stuck, the L1 settles the merge. |
| Certificates of the partner's quorum | For confirmations only. The L1 goes by validity proofs. |
| Limits on faulty shared validators | They only protect confirmations. For the tokens, it is enough to trust the L1 and both proof systems. |
| Merge theorems in [`proofs`](../proofs/README.md#rollups-rollup) | Carry over. The contract provides the agreement that they ask for. `Finalized` would have to follow from the proofs of a rollup. |
| The voting proofs | Carry over. They show that each merge has one certified outcome. |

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

- **Time.** With confirmations, accounts are locked from the join until the committees agree. Without them, until the L1 ran the merge: the time to prove
  both joins and the merge, and to put them on the L1. If the partner does not come, it is until the deadline. Withdrawals to the L1 wait for proofs, as they do today.
- **Shared fate.** If one rollup does not prove a confirmed join in time, both undo what they built on it.
- **Overlapping committees.** A rollup with one sequencer needs a committee first. Without one, everything else still works, but only as fast as the L1.
  The contract then needs another rule for who may run a merge.
- **The deadline is a compromise.** It has to leave time to prove the second join and the merge. A longer one makes confirmations safer, and
  makes everybody wait longer for a partner who does not come.
- **L1 fees.** For checking one more proof and the certificate, and for the data. Chimera's post-quantum certificates are large, so a proof should cover them. Many programs can share a merge.
- **Trust.** A bug in one rollup's proof system can now take tokens from the other rollup's bridge, up to what merges can move. The contract should
  limit how much that is in a day.

## When to use something else

| Case | Better |
| --- | --- |
| One operator sequences both rollups | It can build both blocks together, and needs no locks. The L1 still has to accept both or neither. |
| Optimistic rollups | Joins count as proven only after days. Without waiting, both can be rolled back together. |
| Different L1s | Nobody decides for both. Use shared validators, as Chimera does today, or a bridge. |
| Rollups on a chain that only stores data | The same rules work without a contract, if both rollups' nodes check each other's proofs and run the rules themselves. The tokens would need another solution. |
| Payments from one rollup to another | A message is enough. Nothing has to be locked. |

## What was checked

### Proofs

[`proofs/Rollup`](../proofs/README.md#rollups-rollup) has a model of the contract in Lean. Both rollups can do anything that it accepts, in any
order, with any number of merges and tokens. For runs of any length:

| Whatever the committees do | If they never certify two outcomes for one merge |
| --- | --- |
| Outcomes never change. | A confirmed merge runs, or its deadline passes first. |
| Both rollups have the same outcome for every merge that they have proven. | A confirmed skip is never run. |
| Each bridge can pay all that is proven. | If both joins are proven in time, whoever has the certificate can run the merge. |
| Tokens never appear or disappear. | What a rollup built on confirmations can be proven, unless a deadline was missed. |
| A rollup with an open join can unlock without its partner. | |

The right column rests on the voting rules, and those are [proven, too](../proofs/README.md#voting-rules-hpaxos). For six of the seven rules above, there is a run that breaks something without it. The deadline itself is only in the
model check below.

This assumes:

- **Proofs are right,** and say which outcomes a batch applied.
- **The committees run Chimera's voting rules,** with no more faulty members than those allow. Only the right column needs this.
- **Tokens only cross between the rollups in merges.** New deposits are not in the model.

It does not say how long anything takes, or that rollups prove in time. The program itself is covered by the [merge theorems](../proofs/README.md#merges-merge). Nothing compares this
model with the one below, or with real code, since there is none.

### Model check

[`rollup.rs`](../crates/merge/examples/rollup.rs) tries every order of events in short runs. It was written before confirmations were part of the
design: rollups always wait for the L1, and batches name the L1 block that they have read, instead of the contract comparing outcomes.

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

It only covers one token and two merges, at most one reorg, and one time that a rollup reverts batches. Rollups never read an L1 block older than the last
three. It leaves out what cannot matter, such as when exactly the L1 pays. We compared it with a search that does not, in 7 short runs, also with
broken rules. Both could reach the same outcomes. With reorgs, that search is too slow for more than 2 blocks.

## Building it

1. **A model of the contract in Lean.** Done.
2. **The contract,** with a stand-in for the proofs, and two small rollups that run the present state machine. Their committees run the present
   lane. Tests replay random runs against the model.
3. **`resolve` in a zkVM.** It is a pure function already, but the EVM adapter would run in there, too. This decides how large merges can be.
4. **A real rollup.** Joins and outcomes can be a predeployed contract for a start, like today's [system contract](contract-calls.md). Locks have to be in
   the state transition.
5. **The bridge,** and leaving a dead rollup.

Step 2 shows whether this is worth it, and needs no partner. Step 4 does.

## Open questions

1. **How long should the deadline be?** Proposed: fixed for each pair, several times what the slower rollup usually takes to prove a batch, because a missed one now undoes confirmed
   merges. Measure first.
2. **Who pays for running a merge?** Proposed: the bids that programs pay already. The contract gives them to whoever ran it, so nobody has to be
   appointed.
3. **More than two rollups in a merge?** The contract can wait for any number of joins, and the rules stay the same. Proposed: not at first. Each
   one more has to be on time.
4. **What if a rollup's operators can replace its state?** Many can, for emergencies. Proposed: a pair only merges if both have a delay on that which is longer than
   the deadline.
5. **How much may a rollup build on merges that the L1 has not run?** Proposed: stop confirming new merges if the oldest one is not settled within
   half of the deadline.
6. **Who pays if a rollup misses a deadline?** The other one did nothing wrong, but has to undo batches. Proposed: a deposit of each committee, once there is
   something to measure.
