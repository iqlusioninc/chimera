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
cargo run -p chimera-merge
```

This runs eight validators and two real Simplex chains on a simulated network. Carol owns nothing.
In one merged block she borrows on chain A, sells for chain B's asset, and repays on chain B. Then
chain B loses its quorum, chain A releases its accounts by itself, and chain B returns and agrees.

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
2. **Connect.** A finalized join makes validators connect to the other chain's validators.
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

Any base consensus works if it produces finality certificates that the partner can check.

## Testing

`cargo test --workspace` covers:

- **Consensus core:** randomized schedules with equivocating leaders and voters, dead validators and
  a captured partner, plus a scripted attack that forges a partner quorum.
- **Engine:** a dead partner that returns, 30% message loss, rolling restarts, an equivocating
  leader, and simultaneous power loss that discards everything not yet durable.
- **Application:** forged joins, failing programs, aborts, and overlapping requests.

Removing the freshness rule, the cross-chain check, a quorum member or the log sync each makes a
test fail.

## Limitations

- The protocol rules are tested but not formally verified.
- Exactly two chains with fixed validator sets and one vote per validator.
- Votes are individual Ed25519 signatures, with no aggregation.
- Merged blocks run one at a time, and a request locks its accounts until it is settled. While a
  partner is down, that takes several rounds.
- The leader chooses when to abort, so a faulty leader can abort a merge that would have succeeded.
- Memory and the log grow while a partner is down, and the log is never pruned. A faulty validator
  can also grow them by sending many valid messages.
- A validator offline for longer than the retention window cannot catch up without a state sync,
  which does not exist yet.
- In the example, base chain block bodies travel through process memory instead of the network.

## License

[Apache-2.0](LICENSE)
