# Proofs

Machine-checked proofs, in Lean 4, that the voting rules in `crates/hpaxos` are safe and that merges
in `crates/merge` are atomic.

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
| `Graph.connected_of_maxDepth_one`, `Graph.separable_of_maxDepth_two` | `max_depth` is 2 exactly when faults a chain tolerates can separate it from its partner. |
| `Examples.depth_one_forks` | If chains always decided at depth 1, one faulty validator in chain A, plus a captured partner, could make A decide two values. |
| `Examples.good_decides` | Both chains decide in a run without faults, so the agreement theorems are not vacuous. |

Both agreement theorems assume:

- `Graph.Valid`: the checks in `Graph::new` passed.
- `CollisionFree`: equal ids mean equal messages, across both nodes.
- `Honest F`: of any two votes signed by the same validator outside `F`, one references the other,
  directly or not. Nothing is assumed about faulty validators, or about who sends which proposal.

## Merges (`Merge`)

| Theorem | Statement |
| --- | --- |
| `merge_is_atomic` | An executed merge changes both chains exactly as running its program once over both chains' real balances would. If a step fails, neither changes. All its accounts are unlocked. |
| `abort_only_unlocks` | An abort releases the accounts and changes no balance. |
| `supply_conserved` | Payments and merges never create or destroy a chain's asset, whatever the partner claims. |
| `locks_are_live` | An account is only ever locked by an unsettled request that its owner signed. |
| `can_abort_alone` | A chain's own join is all it needs for a valid abort. |
| `lagging_agrees` | Learning more merged blocks never changes accounts already computed. |
| `lanes_agree` | `cross_agreement` provides the agreement that `merge_is_atomic` assumes. |
| `Examples.good_merge` | The assumptions of `merge_is_atomic` hold in a concrete merge. |
| `Examples.forged_claim_mints` | Without the last assumption below, a merge could create assets. |

`merge_is_atomic` assumes that the chains agree on every merged block they both decided. Beyond the
cross-chain fault limit that can fail, and then one chain may execute a merge that the other aborts.
`supply_conserved` does not need this.

For each chain concerned, the theorems also assume `Finalized`:

- `valid`: its finalized blocks form one sequence, and each executes.
- `verified`: the merged blocks it decided pass `verify_merge`.
- `genuine`: a certificate for the chain only exists for its finalized blocks, so an executed merge
  carries a join the chain really made.

These hold if the chain is within its fault limit, because honest validators check blocks before
voting. That step, and the base chain's own consensus (Simplex), are assumed here and not proven.

## How the models map to the Rust

| Lean | Rust |
| --- | --- |
| `Graph.faults`, `quorum`, `crossFaults`, `Valid` | `Graph::new` |
| `Graph.common`, `isQuorum`, `connected` | `Bits::common`, `Graph::is_quorum`, `Graph::connected` |
| `Graph.maxDepth` | `Graph::compute_max_depth` |
| `Msg`, `Info`, `Ballot` | `Message`, `Info`, `Ballot` |
| `pastOf`, `caughtIn` | the history union in `Dag::evaluate`, `Dag::caught` |
| `binding`, `isFresh`, `depthIn` | `Dag::binding`, `Dag::is_fresh`, `Dag::depth` |
| `evaluate`, `Node.insert`, `decideFor` | `Dag::evaluate`, `Dag::insert`, `Dag::decide` |

`Dag.lean` transcribes the algorithm. `Rules.lean` proves what its output means. `Main.lean` shows
that two nodes always agree on what a message proves, then applies the argument in `Safety.lean`.

In `Merge/Model.lean`, names match `tx.rs`, `state.rs` and `merger.rs`. A claim is reduced to the
join it proves, a digest to what it identifies, and a signature list to who validly signed.

## What is not covered

- The Rust code itself. The models were transcribed by hand, and `compare.sh` only tests that they
  match. Whoever changes these rules in Rust has to change them here too.
- Integer overflow, except where the Rust code checks for it. Models use natural numbers.
- That `Acceptor` keeps an honest validator honest, including across restarts. The theorems assume it.
- `partner_bound`, `required_value`, and error reporting.
- Signatures, digests, certificate checks, networking, storage and the lane engine.
- Choosing what goes into blocks and when to abort. A faulty leader can abort a merge that would have
  succeeded.
- Progress. Nothing here shows that a decision is ever reached, apart from the example run.
- More than two chains.
