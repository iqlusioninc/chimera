# Merges between rollups

**Status:** a prototype. Two rollups and the L1 contract [run in a simulation](#what-is-built), with a stand-in for the validity proofs. There is no
real L1 yet. The rules of the contract are [proven in Lean](#what-was-checked) for runs of any length.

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
ones. What other users did since can go into the new ones, as far as it does not depend on the merge. But everybody who relied on the old batches was wrong. So this is the price: **for unproven batches, each rollup now depends on the
other one to prove in time.** The committees should only confirm merges while there is plenty of time left, and rollups [limit](#undoing-blocks) how much they build on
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

For the third rule, the proof of a batch has to say which outcomes it applied, and the contract compares them with its own. Each outcome is in a hash chain, so
that is one comparison, however many there are. It matters for batches without any merge, too: the first outcome has to follow the right start of the chain,
or else someone who leaves a dead rollup can make it one that no merge fits to. A rollup that waits for the L1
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

It does not say how long anything takes, or that rollups prove in time. The program itself is covered by the [merge theorems](../proofs/README.md#merges-merge).

CI compares the model with the contract that is [built](#what-is-built): 160 random runs of two rollups, with about 41,000 calls. Some have reorgs, faulty committees that
confirm two outcomes, missed deadlines, or a rollup that dies. After every call, both have to agree on all outcomes, bridges, payments and
proven accounts. Nothing compares this model with the one below.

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

## What is built

[`rollup.rs`](../crates/merge/src/rollup.rs) has the contract, and an operator that posts and proves the blocks of a rollup. The validators in `crates/merge` run
as sequencers of a rollup if their setup names an L1.

```sh
cargo run --release -p chimera-merge --example settle
```

Alice sends tokens to Bob on the other rollup, who withdraws them. The committees have four members each and share two. The L1 makes a block every 12 seconds:

| Seconds after the request | Both shared sequencers vote | One of them does not | Both vote, but rollup B proves nothing |
| --- | --- | --- | --- |
| 0.4 | Alice's tokens are locked. | Alice's tokens are locked. | Alice's tokens are locked. |
| 0.9 | **Bob has them on rollup B.** | | Bob has them on rollup B. |
| 1.1 | Bob withdraws them. | | Bob withdraws them. |
| 12.0 | The L1 runs the merge and pays Bob. | The L1 has a proof of the join. | The L1 has a proof of A's join. |
| 72.0 | | The deadline passes. | The deadline passes. |
| 72.3 to 72.4 | | **Alice can use them again.** | **Both rollups undo their blocks. Alice has the tokens, and Bob has nothing.** |

These are times on a simulated network with 40 ms between any two sequencers. **Proofs take no time here,** and real ones would add to everything from 12.0 on.

- **A proof** is a value that only this module can make, by running the blocks or the merge that it is about. The contract gets commitments, and never sees an account.
- **A certificate** for an outcome is a finalized block of either rollup that went on from it. So a committee that is faulty beyond its limits can also
  break what the other one confirmed, but not the bridges. Blocks say whether an outcome came from the lane or from the L1, because the latter shows nothing about the committees.
- **To withdraw,** a user pays a reserved account, and the L1 pays them once that is proven.
- **If the L1 decides first,** the next block applies that, and validators do not vote for blocks that contradict it.

### Undoing blocks

If the L1 skips a merge that the committees confirmed, each rollup goes back by itself, in its next block:

- **That block builds on an earlier one:** the last one before the merge. It settles the merge as the L1 decided. For the consensus of the committee, it is a block like any other, so it
  needs a quorum, and it comes after the ones that it replaces. The contract accepts it in their place, because its certificate is newer.
- **Validators only vote for it if the L1 decided so,** and if it goes back exactly that far. Whoever has not heard from the L1 yet waits.
- **What users sent waits again.** Payments, programs and merges from the undone blocks go into the next ones, if they still can run. What needed tokens
  from the merge cannot, unless they arrive in another way. Who does not want that should let programs expire. The programs in the skipped merge itself have to be sent again. A validator that restarts in that moment may forget them, but the others have them.
- **The lane goes back, too.** Later merges that were confirmed on top of the skipped one are gone. Validators remember their old votes. A join only counts for a merge that
  directly follows the last one that its rollup had applied. Otherwise, one from an undone block could take the place of the new one.
- **Validators keep what they may need:** the state before each merge that the L1 has not decided, and all blocks since the first of them. They only save states, and only send them to
  others, once the L1 agrees with them.

**This has a limit** (`max_open`), since no deadline runs if nobody proves anything. A rollup only makes so many blocks on top of the first merge that the L1 has not decided:

- After half of them, it joins no more merges. Everything else goes on.
- After all of them, it makes no more blocks until the L1 decides. It cannot get stuck that way: its join is final by then, so anybody who has the blocks can prove it, and that starts
  the clock. Users can leave, as with any rollup that proves nothing.

Validators wait with their votes for blocks beyond the limit, in case the leader has heard from the L1 before them. The limit should be much higher than what a rollup makes until
the deadline, or else it stops for no reason. For consensus, the views without a block add a little to the log while it waits.

What is missing:

- **Reorgs of the L1** for running validators. They believe the first decision that they see, so they should only read L1 blocks that are final. Only the random runs, which
  have no network, have reorgs.
- **Deposits.** All tokens are there from the start.
- **Rollups with an EVM** were not tried. Withdrawing from contracts, and Ethereum transactions that withdraw, do not exist.
- **Real proofs in the contract.** It still takes the stand-in. A merge can be [proven](#proving-a-merge), but a rollup's own blocks cannot yet.
- **Publishing the data.** The contract has all merges, as if from blobs, but nobody checks that batches are published.
- Fees for whoever runs a merge, and limits on how much one can move.

## Proving a merge

`resolve` runs in a zkVM, with the EVM and everything else that a merge can do. It is the same code that validators run, in [`joint.rs`](../crates/merge/src/joint.rs), and
[`zk`](../zk/README.md) has the program around it. The proof makes 160 bytes public:

- the digests of both joins,
- the heights and times of the blocks that have them, because contracts can ask for these,
- how much of each asset was locked on each rollup before and after.

The contract compares these with the merge that the committees agreed on. **The proof does not check signatures.** It does not have to: the contract only accepts joins that the
rollups have proven, and a join is only valid if everybody signed. Post-quantum signatures are most of the work otherwise.

Millions of cycles in two zkVMs:

| Merge | SP1 6.10 | RISC Zero 3.2 | SP1, if it checked signatures |
|---|---|---|---|
| 1 payment to the other rollup, with a swap | 0.26 | 0.23 | 3.1 |
| 8 of them | 2.0 | 1.9 | 24.8 |
| 32 of them | 8.2 | 7.4 | 99.3 |
| 1 with a small contract call | 0.92 | 1.7 | 3.8 |

Seconds for a proof of constant size, with 8 cores of a server from 2021 and no GPU:

| Merge | SP1 | RISC Zero |
|---|---|---|
| 1 payment | 126 | 96 |
| 1 contract call | 139 | 391 |
| 8 payments | 177 | more than 400 |
| 32 payments | 330 | not measured |

These are single runs, on a machine with other work. SP1 needed 17 GB of memory for the smallest and 40 GB for the largest, RISC Zero 5 to 9 GB. Only SP1 is in the repo, because RISC Zero was much slower
with anything but the smallest merge. **So a merge takes two to six minutes even without a GPU, and 32 payments take less than three times as long as one.** How long a rollup takes to prove its own blocks, with their signatures, is not known yet, and probably decides the deadline.

**An L1 like Ethereum cannot check such a proof directly.** It has 1.3 MB. Wrapping it in a small one is usual, but not tried here, and those that are cheap
on Ethereum (Groth16 and PLONK over a pairing curve) are not safe against quantum computers. The rest of Chimera is meant to be.

## Building it

1. **A model of the contract in Lean.** Done.
2. **The contract,** with a stand-in for the proofs, and two small rollups that run the present state machine. Their committees run the present
   lane. Tests replay random runs against the model. Done, except for what is [missing](#what-is-built).
3. **`resolve` in a zkVM,** with the EVM. [Done](#proving-a-merge). The blocks of a rollup, and proofs that the contract can check, are next.
4. **A real rollup.** Joins and outcomes can be a predeployed contract for a start, like today's [system contract](contract-calls.md). Locks have to be in
   the state transition.
5. **The bridge,** and leaving a dead rollup.

Proofs of whole blocks will show how long a deadline has to be. Step 4 needs a partner.

## Open questions

1. **How long should the deadline be?** Proposed: fixed for each pair, several times what the slower rollup usually takes to prove a batch, because a missed one now undoes confirmed
   merges. Measure first.
2. **Who pays for running a merge?** Proposed: the bids that programs pay already. The contract gives them to whoever ran it, so nobody has to be
   appointed.
3. **More than two rollups in a merge?** The contract can wait for any number of joins, and the rules stay the same. Proposed: not at first. Each
   one more has to be on time.
4. **What if a rollup's operators can replace its state?** Many can, for emergencies. Proposed: a pair only merges if both have a delay on that which is longer than
   the deadline.
5. **How much may a rollup build on merges that the L1 has not run?** So many blocks, and no new merges after
   half of them. [Done](#undoing-blocks). How many depends on how long proofs take.
6. **Who pays if a rollup misses a deadline?** The other one did nothing wrong, but has to undo batches. Proposed: a deposit of each committee, once there is
   something to measure.
