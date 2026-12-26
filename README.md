# Chimera

Two independent blockchains that produce a **merged block** when an application asks for one,
built on [Commonware](https://github.com/commonwarexyz/monorepo).

> **Experimental and unaudited.** Do not use it to secure anything of value.

Most of the time the chains have nothing to do with each other. Each has its own validators,
consensus and state. When a user requests a merge, the validators of both chains connect and
decide a single block with heterogeneous Paxos. That block runs one program over the state of both
chains, so it can make state transitions that would fail on either chain alone. Every step takes
effect on both chains or none does. The idea comes from Anoma's
[chimera chains](https://blog.anoma.net/chimera-chains/) and
[Heterogeneous Paxos](https://arxiv.org/abs/2011.08253).

## Try it

```sh
cargo run -p chimera-node -- demo
```

This starts eight validator processes that talk over authenticated, encrypted TCP on this machine.
Carol owns nothing. In one merged block she borrows on chain A, sells for chain B's asset, and
repays on chain B. The demo then kills three processes so that chain B loses its quorum, and chain
A releases its accounts by itself. Chain B restarts and agrees. Finally it kills every process at
once and merges again after the restart.

`cargo run -p chimera-merge` plays a similar scenario on a simulated network and clock.

### Run your own network

```sh
cargo install --path crates/node
chimera-node init --dir net              # keys, network.json, four example users
chimera-node run --dir net --index 0     # one terminal per validator, 0 to 7

chimera-node status --dir net
chimera-node transfer --dir net A 5 dave carol
chimera-node merge --dir net \
  "move A 100 pool maker" "move B 90 maker pool" "require B 50 pool"
```

`init` chooses the overlap with `--only-a`, `--shared` and `--only-b`. To use several machines,
edit the addresses in `net/network.json`, then give each machine that file and only its own
`validator-N` directory. This has only been tested on one machine. The HTTP API has no access
control, so keep it on a private address.

## How a merged block happens

```text
 chain A  ──▢──▢──[join]──▢──▢──────▢──[apply + unlock]──▢──
                     │                  ▲
          request    ├─► merged block ──┤   heterogeneous Paxos,
                     │   (runs once)    │   both validator sets
                     │                  ▼
 chain B  ──▢──▢──[join]──▢──▢──────▢──[apply + unlock]──▢──
```

1. **Join.** The application sends the request to both chains. Each finalizes a join that locks the
   accounts the program touches and records their balances. Other accounts are unaffected.
2. **Connect.** A finalized join makes validators connect to the other chain's validators. Shared
   validators already link both chains, so the merge does not wait for the new connections.
3. **Merge.** They decide one block containing both joins and their finalization certificates.
   Any validator can check and run it without holding the other chain's state.
4. **Apply.** Each chain writes its half, unlocks, and disconnects.

If one chain never joins, the merged block is an **abort** that unlocks the other. A chain needs
only its own quorum to decide this.

## Guarantees

For chains of `nA` and `nB` validators, each tolerates `f = (n - 1) / 3` faults of its own.

| Property | Holds while |
| --- | --- |
| A chain never contradicts itself | at most `f` of its own validators are faulty |
| A chain keeps deciding, even if its partner is down or captured | same, and the network is stable |
| Both chains decide the same merged block | also, at most `shared - fA - fB - 1` *shared* validators are faulty |

The last row sets how much the validator sets must overlap. With 100 validators per chain:

| Shared validators | Faulty shared validators tolerated |
| ---: | ---: |
| 100 | 33 |
| 80 | 13 |
| 67 | 0 |
| 66 or fewer | not supported |

Beyond that limit the chains can disagree about whether a merge happened, although neither forks.
A captured chain can also lie about its own accounts, so a counterparty can be paid in worthless
units of the captured chain's asset. It cannot create the other chain's asset.

Without failures a merged block takes four message delays: a proposal and three rounds of votes.

## Crates

| Crate | Contents |
| --- | --- |
| [`chimera-hpaxos`](crates/hpaxos) | Heterogeneous Paxos for two chains, as a pure state machine |
| [`chimera-lane`](crates/lane) | The networked engine: signatures, leader rounds, catch-up, write-ahead log |
| [`chimera-merge`](crates/merge) | Example application: joins, merged programs, aborts, on Simplex chains |
| [`chimera-node`](crates/node) | Validator process with TCP networking, an HTTP API, and a command line |

Any base consensus works if it produces finality certificates that the partner can check.

## Testing

`cargo test --workspace` covers:

- **Consensus core:** randomized schedules with equivocating leaders and voters, dead validators and
  a captured partner that keep interfering after the network is stable, plus scripted attacks that
  forge a partner quorum or reveal hidden quorums at the worst moment.
- **Engine:** a dead partner that returns, a validator that returns while blocks keep coming and a
  faulty one lies to it, 30% message loss, rolling restarts, floods of 5000
  competing or 3000 chained proposals, conflicting messages during restarts, a validator that ran
  ahead alone, an equivocating leader, and simultaneous power loss that discards everything not yet
  durable.
- **State sync:** a validator that was away or is new, crashes at 24 points of a sync, peers that offer
  forged or outdated states or send wrong chunks, and blocks that commit to a wrong state.
- **Pruning:** power loss on every machine at 24 points while old blocks are removed, a restart from
  every possible point of a pruned log, a merge that waits while the blocks that prove its join are
  removed, and a chain that returns after the other one has moved on.
- **Application:** forged joins, failing programs, aborts, overlapping requests, and power loss on
  every machine at twelve points around a merge.
- **Processes:** the demo above, with real sockets, disks and `SIGKILL`.

Removing the freshness rule, the cross-chain check, a quorum member or either log sync each makes a
test fail.

## Proofs

[`proofs`](proofs) contains machine-checked Lean 4 proofs about models of the voting rules, of
validator restarts, of leader rounds and of merges:

- A chain within its own fault limit never decides two values, even if every validator that belongs
  only to the partner, and every tolerated shared one, is faulty.
- If both chains are within their limits and the cross-chain limit above also holds, both decide the
  same value.
- A validator that runs this code never contradicts an earlier vote, however often it crashes, even
  if it loses everything not yet synced to disk. The two results above rely on this.
- A chain within its limit keeps deciding once the network is stable, whatever its partner does.
- A merge then has exactly the effect of running its program once over the real balances of both
  chains. If a step fails, neither chain changes.
- A chain's asset is never created or destroyed by payments or merges, even if the partner lies.
- Only accounts whose owners signed are locked, and settling a request always unlocks them.

CI also replays random runs of the Rust code through the models and fails on any difference. The
[proof README](proofs/README.md) lists the assumptions and what is not covered.

## Flooding

Validators cannot just drop messages above some rate: once a correct validator has referenced a
message, all others need it. So the lane limits what gets that far.

- Every message must follow rules that correct validators always follow, for example one ballot per
  round and no direct references to conflicting messages. Others are refused, along with everything
  that builds on them.
- When a validator sends conflicting messages, the others take in the first one they see. They take
  in another only if a third validator's message references it.
- Messages that wait for missing history are stored separately for each signer, so a faulty one
  cannot use up the space of the others.
- Every second, a validator accepts 1000 items and 1000 summaries from each peer, and sends it at
  most 4 MiB of answers. A peer that sends a forged signature or an invalid item is ignored until
  the next restart.

`cargo run --release -p chimera-merge --example load` measures these limits with eight validators in
real time. Their network is simulated, with 20 ms delays, and they share one 32-core machine:

| Per peer and second | Limit | Most that correct validators needed |
| --- | --- | --- |
| Submissions | 1000 | 333, with 128 merges at once and a validator returning |
| Summaries | 1000 | 190, with a validator returning |
| Answers | 4 MiB | under 1 MiB, with 128 merges at once and a validator returning |

One faulty validator that floods at 10,000 packets a second did not slow merges down measurably. It
made each other validator send it about 4.5 MB/s.

## Catching up

A validator that is more than one merged block behind asks one peer at a time for everything from
its height on. The peer reads the messages from its log, so it does not matter how long the
validator was away. It checks them like any others. If a peer does not help within one round
length, the next one gets its turn.

If a validator misses more than 512 blocks of a base chain, which takes a few minutes, it syncs the
state instead:

1. Every 256th block commits to all accounts after it. A certificate for that block or a later one
   proves them, so nobody has to be trusted.
2. The validator collects offers and picks the state that most peers have. It downloads chunks from
   several of them, checking each one.
3. It records the state on disk, then tells the lane to continue after the merged blocks that the
   state includes. The lane logs this before it votes again.

A validator that starts for the first time does the same. `checkpoint_blocks` in `network.json` sets
the interval, and `/status` shows the height of the last sync. A validator that makes no progress
for five seconds also tries a state sync.

In the load test above, a validator was offline for 10 seconds, too short for a state sync:

| Merges at once | Others | Blocks missed | Caught up after |
| ---: | --- | ---: | ---: |
| 16 | all correct | 148 | 1.6 s |
| 128 | all correct | 118 | 2.6 s |
| 16 | one silent | 80 | 0.6 s |
| 128 | one silent | 72 | 2.0 s |

## Old blocks

Validators remove blocks that they no longer need, so their logs do not grow with the chains.

- **Base chains:** a validator saves the state at a checkpoint in its log, along with the proofs of
  joins that are not settled yet. It then drops all blocks more than two checkpoints older. After a
  restart it continues from the saved state.
- **Lane:** a merged block goes once the saved states of all chains the validator belongs to include
  it, except for the last 100. If one chain is down, its validators keep everything it missed, so it
  can still catch up later.

A validator never votes again on a merged block that it removed. Everything it signed for later ones
stays in the log.

Eight validator processes ran with 5 ms block time and 64 blocks per checkpoint for about 5300 blocks
per chain, then all were killed. One validator's data was 0.6 MB instead of 5.0 MB, and all were back
after 0.3 s instead of 1.8 s.

## Limitations

- The proofs are about Lean models, not the Rust code itself. CI compares the two on random inputs,
  which can miss differences. The engine's crash, replay and round steps are modeled but not compared.
  Storage is assumed to keep what it synced, and networking is not modeled.
- Progress is proven for the blocks that both chains decide together, not for a whole merge, and with
  no bound on the time. It assumes that messages arrive with their history in bounded time.
- Floods are limited, not free. What faulty validators can add per round is finite, but several of
  them together can still build large branching histories, which the others must fetch one step per
  round trip. A validator that is missing over 32 MiB of one signer's history for a block cannot
  catch up on that block.
- Exactly two chains with fixed validator sets and one vote per validator.
- Votes are individual Ed25519 signatures, with no aggregation.
- Merged blocks run one at a time, and a request locks its accounts until it is settled. While a
  partner is down, that takes several rounds.
- The leader chooses when to abort, so a faulty leader can abort a merge that would have succeeded.
- Logs and memory grow while a partner is down. A faulty validator can also grow them by sending many
  valid messages.
- Every validator keeps the whole state in memory and hashes all of it at each checkpoint, which takes
  about 50 ms for a million accounts. States over 1 GiB cannot be synced. The state includes the ids
  of all merge requests so far, so it only grows.
- A state download that takes longer than about two checkpoint intervals starts over, because peers
  only keep the last two states.
- A state sync does not bring back what a validator signed. One that lost its data must not return
  with the same key.
- Validators forget the results of old merges. After a restart or a state sync, they only know those
  that came after the state they continue from. They still know which requests are settled.
- Only the lane limits floods. The base chains answer every request for blocks or states.
- Never run a validator from an old backup of its data, or on two machines at once. It could
  contradict its earlier votes, and others would then treat it as faulty.
- After a restart, a validator checks the format of every account's key, which takes about 4 s for a
  million accounts.

## License

[Apache-2.0](LICENSE)
