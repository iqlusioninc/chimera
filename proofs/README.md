# Proofs

Machine-checked proofs, in Lean 4, that the voting rules in `crates/hpaxos` are safe and that merges
in `crates/merge` are atomic. They also show that crashes and restarts never make a validator
contradict itself, that a chain keeps deciding once the network is stable, and that chains with few
shared validators can always settle a merge themselves. One more model is about the contract between two rollups.

## Check them

Install [elan](https://github.com/leanprover/elan), then run this here:

```
./check.sh
```

It takes a few seconds once elan has fetched the Lean version in `lean-toolchain`. There are no
other dependencies. The build prints the axioms behind each result. Only Lean's standard `propext`,
`Classical.choice` and `Quot.sound` may appear, and the script fails on anything else.

To compare the models with the Rust code, run `./compare.sh`. It records random runs of the Rust
code, including invalid messages and blocks, and fails if a model computes anything different.

## Voting rules (`HPaxos`)

Take any two nodes, each fed any list of messages in any order. Let `F` be the set of faulty
validators.

| Theorem | Statement |
| --- | --- |
| `self_agreement` | If at most `f` of a chain's validators are faulty, two decisions for that chain have the same value. The partner's validators can all be faulty. |
| `cross_agreement` | If each chain has at most `f` faulty validators, and at most `cross_faults` shared validators are faulty, a decision for A and a decision for B have the same value. |
| `Graph.quorums_intersect`, `Graph.cross_quorums_intersect` | Two quorums share a validator outside any fault set within those limits. |
| `Graph.plain_valid` | The rule in Rust satisfies `Graph.Valid`, if `Graph::new` accepts the chains. |
| `Graph.lowOverlap_valid` | So does the rule of the [design for fewer shared validators](../docs/low-overlap.md). So both agreement theorems hold for it. |
| `Graph.connected_of_maxDepth_one`, `Graph.separable_of_maxDepth_two` | `max_depth` is 2 exactly when faults a chain tolerates can separate it from its partner. |
| `Examples.depth_one_forks` | If chains always decided at depth 1, one faulty validator in chain A, plus a captured partner, could make A decide two values. |
| `Examples.good_decides` | Both chains decide in a run without faults, so the agreement theorems are not vacuous. |
| `Examples.low_commits`, `Examples.low_aborts_alone` | With half of the validators shared, chains can commit under that design. A chain's usual quorum can abort alone, but not commit. |
| `Examples.two_aborts_fork` | If that design had two different values for aborts, one chain could decide both without any faulty validator. |

`Graph` is more general than the Rust code: a quorum may need more shared validators, depending on the value (`need`). The Rust code
needs none, which is `Graph.plain`. `compare.sh` only tests that case, because the design is not built. For it, `Graph.lowOverlap` says:

- every value except one, for aborts, needs `r` shared validators,
- `r` is more than the faults that either chain tolerates, and at most the number of shared validators,
- and `cross_faults` is `r - max(fA, fB) - 1`.

Both agreement theorems assume:

- `Graph.Valid`: quorums of the two chains for different values share more than `cross_faults` validators.
- `CollisionFree`: equal ids mean equal messages, across both nodes.
- `Honest F`: of any two votes signed by the same validator outside `F`, one references the other,
  directly or not. Nothing is assumed about faulty validators, or about who sends which proposal.
  The next section proves this for validators that run this code.

## Restarts (`Restart`)

A validator votes, writes its log, sends, and can stop at any moment, even while writing. A crash
may erase any end of the log that was not yet synced. Then it reads the log back and goes on. This
can happen any number of times.

| Theorem | Statement |
| --- | --- |
| `votes_stay_ordered` | Of any two votes a validator ever sent in one instance, one references the other, directly or not. |
| `honest_across_restarts` | So `Honest F` and `CollisionFree` hold if every validator outside `F` runs this code. |
| `self_agreement_across_restarts`, `cross_agreement_across_restarts` | The agreement theorems, without assuming either of those. |
| `log_is_readable` | `Node::new` accepts every message in whatever part of its log a crash leaves. |
| `Examples.vote_survives` | A validator votes, sends the vote, crashes, and still has it, so the theorems cover real restarts. |
| `Examples.forgetting_contradicts` | A validator that loses its log can contradict itself, and others then treat it as faulty. |
| `Examples.digest_ideal` | The first assumption below can hold. |

These assume:

- `IdealDigest`: different messages have different digests.
- `Authentic`: nobody else can sign a validator's vote.
- Synced data survives. Whatever a node reads when it starts is synced too. Commonware's `Storage`
  promises this, and its Tokio runtime calls `syncfs` on Linux before anything else runs.
- One key runs on one machine, with one log. `chimera-node` locks its data directory, but nothing
  detects a copy elsewhere. **Restoring an old backup of the log breaks this**, like losing the log.

The steps of `Node` and `Engine` may come in any order in the model, so it allows more than the Rust
code does.

## Progress (`Progress`)

Take a chain within its fault limit. Its partner can be faulty as a whole.

| Theorem | Statement |
| --- | --- |
| `Stable.decides` | Once the network is stable, some honest validator of the chain decides the current block. |
| `Stable.everyone_decides` | If validators that are behind catch up, every honest validator of the chain does. |
| `Stable.good_round` | Honest validators spend some round with an honest leader together, for as long as needed. |
| `leaders_rotate` | Every validator leads rounds that serve either chain, again and again. |
| `Examples.stable` | All assumptions hold in a concrete run with a dead validator. |
| `Examples.revealing_spoils_votes` | If first votes referenced everything, a faulty validator could spoil them. |

`Stable` lists the assumptions, from some moment on:

- **Validators.** The honest ones are a quorum for any value, act without delay, and do not crash any more.
- **Network.** There is a bound on the time an honest message takes to arrive **with its whole
  history**. Validators need not know it. The Rust code refuses some messages of faulty validators
  to keep histories small (see Flooding in the top-level README). That it never refuses an honest
  message, nor anything in its history, is tested but not proven.
- **Work.** Honest leaders have something to propose.
- **Rounds** get arbitrarily long. The Rust code stops at one year.
- The rest describes what `Node` does: when rounds start and end, and when leaders propose. This was
  transcribed by hand.

## Merges (`Merge`)

| Theorem | Statement |
| --- | --- |
| `merge_is_atomic` | An executed merge changes both chains exactly as running the programs that both joins contain, one after the other, over both chains' real balances would. A program with a failing step changes neither. Both joins are closed, and these programs are spent. |
| `skip_only_unlocks` | A skipped merge releases what the chain's open join locked, whatever that is, and changes no balance. Then the chain can join again. |
| `abort_only_unlocks` | An abort releases the accounts and changes no balance. It only settles programs that were on their last try. |
| `supply_conserved` | Payments, fees and merges never create or destroy a chain's asset, whatever the partner claims. |
| `locks_are_live` | An account is only ever locked by the chain's one open join, for a program that its owner signed. |
| `accepted_bid_bounds` | A chain never accepts bids below its fixed minimum, nor demands more than the current one. |
| `asked_is_enough` | Until a chain joins again, it accepts every bid that is at least what its last join asked for. |
| `bid_follows_demand` | From one period to the next, the minimum bid changes by at most an eighth, rounded up. It rises if joins were more than half full on average, and falls otherwise, but not below the fixed minimum. |
| `bid_returns` | Without joins, the minimum bid returns to the fixed one. |
| `locks_are_paid` | When a chain joins, each program that it did not join before pays its bid for every account it uses, at no less than the bid that the chain accepts then, and for new keys. |
| `payments_are_paid` | A chain collects the fee of every payment in a block, and none is below its minimum. |
| `keys_are_paid` | In every state that a chain can reach, it has collected the price of every key it keeps. |
| `never_again` | Once a chain has applied the merged block that settles a request, it never joins it again, although it forgets it some time after it expired. |
| `expired_never_joins` | Once a block of a chain is later than a program allows, neither that block nor a later one joins it. |
| `joins_expire_soon` | Every program that a chain joins expires at most 24 hours after the block. |
| `only_recent_kept` | A chain only remembers finished requests that expired at most a minute before its last block, or did not yet. |
| `can_abort_alone` | A chain's own open join is all it needs for a valid abort. |
| `lagging_agrees` | Learning more merged blocks never changes accounts already computed. |
| `lanes_agree` | `cross_agreement` provides the agreement that `merge_is_atomic` assumes. |
| `Examples.good_merge` | The assumptions of `merge_is_atomic` hold in a concrete merge of three programs. One takes effect, one fails, and one waits because only one chain joined it. |
| `Examples.forged_claim_mints` | Without the last assumption below, a merge could create assets. |

`merge_is_atomic` assumes that the chains agree on every merged block they both decided. Beyond the
cross-chain fault limit that can fail, and then one chain may execute a merge that the other aborts.
`supply_conserved` does not need this.

For each chain concerned, the theorems also assume `Finalized`:

- `valid`: its finalized blocks form one sequence, and each executes.
- `verified`: the merged blocks it decided pass `verify_merge`.
- `genuine`: a certificate for the chain only exists for its finalized blocks, so a merge only
  carries joins the chain really made.

These hold if the chain is within its fault limit, because honest validators check blocks before
voting. That step, and the base chain's own consensus (Simplex), are assumed here and not proven.

## Exits (`Exit`)

Chains that share few validators cannot always abort alone, because the partner may have committed. If the lane is stuck,
they settle the merge [in their own blocks](../docs/low-overlap.md#a-way-out-without-the-shared-validators): chain B gives up its
say after a while, then chain A decides, and a chain can always follow what its partner applied.

| Theorem | Statement |
| --- | --- |
| `chains_agree` | Of everything the two chains ever finalized, one has applied all that the other has, in the same order. It does not matter which merged blocks the lane decided, when a chain heard of them, or which it settled itself. |
| `way_out` | Whatever has happened, once chain B's join is `give_up` old, the chains can settle the next merge with at most three blocks, even if the lane never decides anything again. Then they have applied the same, and chain B has its say again. |
| `nothing_is_undone` | A chain never takes back what it has applied. |
| `voting_agrees` | The voting rules provide the only assumption of these theorems about the lane: whatever nodes decide on top of the same merged blocks is the same. |
| `merge_is_atomic` | `Merge.merge_is_atomic` holds for chains that settle merges themselves, without assuming that they agree. |
| `Examples.commit_survives` | Chain B gives up its say on a merge that chain A has applied already. Chain A cannot abort it any more, and chain B follows. |
| `Examples.impatient_forks` | If chain A aborted after a while without asking, the chains could disagree without any faulty validator. |
| `Examples.careless_forks` | So they could if chain A accepted that chain B gave up its say on an earlier merge. |

These assume:

- `genuine`: a certificate for a header of the partner only exists if the partner finalized it. So **both** chains have to be within their
  fault limits. A captured partner can show each chain something else, and then no rule helps.
- `lanes`: what a validator's lane has decided on top of the merged blocks that its chain applied, some honest node decided
  by the voting rules, on top of the same.
- Different merged blocks have different digests, so a height and a digest stand for the whole list.

`way_out` says that such blocks are valid, not that validators propose them. That each chain hears from its
partner, that a leader then makes the block, and that the base chain finalizes it, is tested but not proven.

## Rollups (`Rollup`)

A model of [rollups](../docs/rollups.md) on the same L1. Committees of sequencers certify what becomes of a merge, rollups build on that at once, and
a contract on the L1 decides. `Rollup.Exec` has the contract as a program, and `exec_sound` shows
that it only does what the model allows. `compare.sh` runs it next to the Rust contract.

These hold for any certificates, so also if all sequencers are faulty:

| Theorem | Statement |
| --- | --- |
| `outcomes_are_final` | Once a merge ran, or was skipped, or its deadline passed, that never changes. |
| `rollups_agree` | Whatever merge both rollups have applied in what they have proven, at any two times, ran on both or was skipped by both. |
| `bridges_can_pay` | Each bridge has all that its rollup has proven and that is not paid yet. |
| `tokens_conserved` | When no proven join is open, both rollups together have as many tokens as at the start, with those withdrawn. |
| `can_unlock_alone` | From any state that the contract would accept, a rollup with an open join can close it without its partner and without a certificate, once at most `wait` has passed. |
| `merge_is_atomic` | `Merge.merge_is_atomic` holds for what both rollups have proven, without assuming that they agree. |

These assume that there are never certificates for two outcomes of the same merge:

| Theorem | Statement |
| --- | --- |
| `confirmed_run` | A certified merge runs, or its deadline passes first. |
| `confirmed_skip` | A merge with a certified skip never runs. |
| `can_run` | If both joins are proven and the deadline has not passed, whoever has the certificate can run the merge, unless it ran already. |
| `fast_batches_hold` | The contract accepts a batch that only applied certified merges once it has decided them, unless one missed its deadline. |
| `committees_agree` | The voting rules provide that assumption, within their limits on faulty validators. |

| Example | Statement |
| --- | --- |
| `Examples.confirmed_early` | A user withdraws tokens that a merge brought, in a batch that is posted before the L1 has any proof. Later the L1 pays. |
| `Examples.unchecked_cannot_pay`, `careless_cannot_pay`, `unbacked_cannot_pay`, `unproven_cannot_pay` | A bridge cannot pay if the contract does not compare outcomes, also when users leave a dead rollup, if merges do not move tokens between the bridges, or if joins need no proof. |
| `Examples.late_changes_outcome` | If merges may run late, one that was skipped can still run. |
| `Examples.uncertified_breaks_confirmation` | If running a merge needs no certificate, another one than the confirmed one can run in time. |

These assume that validity proofs are right, and say which outcomes a batch applied. Reorgs of the L1 are not in the model. The theorems hold for every
chain that the L1 can end up on. The comparison has reorgs: both sides go back to an earlier block. It looks at one asset at a time. New deposits are left out.

## How the models map to the Rust

| Lean | Rust |
| --- | --- |
| `Graph.plain`, `faults`, `quorum`, `plain_valid` | `Graph::new` |
| `Graph.common`, `isQuorum`, `connected` | `Bits::common`, `Graph::is_quorum`, `Graph::connected` |
| `Graph.maxDepth` | `Graph::compute_max_depth` |
| `Msg`, `Info`, `Ballot` | `Message`, `Info`, `Ballot` |
| `pastOf`, `caughtIn` | the history union in `Dag::evaluate`, `Dag::caught` |
| `binding`, `isFresh`, `depthIn` | `Dag::binding`, `Dag::is_fresh`, `Dag::depth` |
| `evaluate`, `Node.insert`, `decideFor` | `Dag::evaluate`, `Dag::insert`, `Dag::decide` |
| `Acceptor.add`, `Acceptor.poll` | `Acceptor::add`, `Acceptor::poll` and `Acceptor::enter` |
| `Move`, `Replay` | `Node::advance`, `Node::new` |
| `Step` | `Node::settle`, `propose` and `vote`, and the loop in `engine.rs` |
| `Lane.settle`, `exit`, `execute` in `Exit` | `State::settle`, `State::exit`, and the checks of the lane in `State::execute` |
| `exec` in `Rollup` | `Contract` in `rollup.rs`. A `batch` is one block of `Contract::post`, and `revert` is a post that replaces others |
| `Timing`, `Stable` | `Node::leader`, `turn`, `round_length`, `tick`, `enter`, `on_have`, `propose` |

`Dag.lean` transcribes the algorithm. `Rules.lean` proves what its output means. `Main.lean` shows
that two nodes always agree on what a message proves, then applies the argument in `Safety.lean`.

In `Merge/Model.lean`, names match `tx.rs`, `state.rs` and `merger.rs`. A claim is reduced to the
join it proves, a digest to what it identifies, and a signature list to who validly signed.

## What is not covered

- The Rust code itself. The models were transcribed by hand, and `compare.sh` only tests that they
  match. Whoever changes these rules in Rust has to change them here too.
- Contracts and calls to them, assets on the other chain, and programs that run on one chain, such as
  withdrawals of fees. Programs in the model only
  pay a chain's own asset and check balances. So `supply_conserved` says nothing about `Cross`, `Swap` or
  loans. The tests in `crates/merge/src/market.rs` check that random programs conserve both assets.
- The order of programs. The model runs them in the order of chain A's join. That joins of both chains
  follow the bids is tested.
- The size of a program, which the minimum bid depends on. The comparison takes it from the Rust code.
- Integer overflow, except where the Rust code checks for it. Models use natural numbers.
- In `Exit`, what merged blocks do to accounts. `Merge` covers that for a list of merged blocks, wherever they come from. That a
  block with an exit runs them like any other block is tested.
- In `Rollup`, when a rollup counts as dead, who signed a certificate or a batch, and whether a merge runs exactly the joins that are open, instead of
  others with the same amounts. That the Rust contract checks this is tested.
- How chains tell each other what they applied, and how the lane goes on after an exit. That a validator still knows its
  votes when the lane goes back is tested.
- `Move`, `Replay`, `Step` and `Stable` are not part of the comparison, only `Acceptor` is. The tests
  in `crates/lane` cover crashes and rounds of the Rust code.
- `partner_bound`, `required_value`, and error reporting.
- State sync and pruning. In the models every validator learns all blocks and keeps its whole log.
  The Rust code can skip old blocks or remove them, but then never votes on them again. It logs where
  it continues before it votes on later blocks or removes anything.
- Users who agree on chain instead of signing, and the transit account. In the models every owner signs.
- Signatures, digests, certificate checks, networking, and the storage library.
- Clocks. The proofs only use that the time in a chain's blocks never goes back.
- Choosing what goes into blocks and when to abort. A faulty leader can delay a merge that would have
  succeeded.
- How long a decision takes, and progress of merges beyond the lane's blocks: that the base chains
  finalize, or that a leader includes a given request.
- More than two chains.
