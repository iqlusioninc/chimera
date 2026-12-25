# Proofs

Machine-checked proofs, in Lean 4, that the voting rules in `crates/hpaxos` are safe.

## Check them

Install [elan](https://github.com/leanprover/elan), then run this here:

```
./check.sh
```

It takes a few seconds once elan has fetched the Lean version in `lean-toolchain`. There are no
other dependencies. The build prints the axioms behind each result. Only Lean's standard `propext`,
`Classical.choice` and `Quot.sound` may appear, and the script fails on anything else.

## What is proven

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

## How the model maps to the Rust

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

## What is not covered

- The Rust code itself. The transcription was made by hand, so a change to `dag.rs` or `graph.rs`
  has to be repeated here. Ids and values are natural numbers, and integers do not overflow.
- That `Acceptor` keeps an honest validator honest, including across restarts. The theorems assume it.
- `partner_bound`, `required_value`, and error reporting.
- Signatures, networking, storage, the lane engine and block execution.
- Progress. Nothing here shows that a decision is ever reached, apart from the example run.
- More than two chains.
