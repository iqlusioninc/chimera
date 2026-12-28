# Merges with fewer shared validators

**Status:** the voting rule, the single abort and the [way out](#a-way-out-without-the-shared-validators) are built, for networks that set
`faulty_shared`. [An `r` for each merge](#choosing-r-for-each-merge) is not. That chains agree is [proven](../proofs/README.md#voting-rules-hpaxos) for networks of any size, also after the [way out](../proofs/README.md#exits-exit). The rest is
[model-checked](#what-was-checked) on small ones. "Today" means networks without `faulty_shared`.

Two chains can only merge today if they share about two thirds of their validators: 67 of 100. Could the shared ones get
more voting power for a merged block, so that fewer are enough?

**Yes, fewer can be enough: a bit more than one third.** But more voting power is not the best way. It is better to ask for more
signatures of shared validators before a merge **commits**, and not before it **aborts**:

> To commit, a merged block needs the usual quorum of each chain, and also `r` of the shared validators.
> To abort, it needs only the usual quorum.

`r` can be different for each merge. The price is that a merge sometimes has to wait, see [below](#what-it-costs).

## Why not more voting power

Say half of each chain's validators are shared, and their votes count three times in merged blocks. Any two quorums then have shared
validators in common, so both chains decide the same. But:

- **Fewer faulty validators can break a chain's own decision.** With 10 validators, 5 of them shared, 3 faulty shared validators have 9 of
  20 votes. That is more than a third, so chain A alone can decide two things. Today it tolerates any 3 faulty
  validators.
- **It is easier to keep a chain from aborting.** With 4 validators, 2 of them shared, both shared ones have to agree. Today any 3 of
  the 4 can abort.

Extra signatures give merges the same protection, and leave each chain's own quorum as it is. Every validator still has one
vote.

## How many signatures

Each chain has `n` validators and tolerates `f` faulty ones. They share `s`. A quorum that aborts can miss `f` shared
validators, and one that commits can miss `s - r`. Whoever is in both has signed both, so is faulty. So the chains agree as long as at
most this many shared validators are faulty:

```text
x = s - f - (s - r) - 1 = r - f - 1        if s - r <= f, and at most f of each chain's validators are faulty
```

With 100 validators in each chain, so `f = 33`:

| Shared | `r` | Faulty shared validators that merges survive | Shared validators that can be away when committing |
| ---: | ---: | ---: | ---: |
| 34 | 34 | 0 | 0 |
| 40 | 37 | 3 | 3 |
| 50 | 42 | 8 | 8 |
| 50 | 48 | 14 | 2 |
| 67 (today's limit) | 34 (today's rule) | 0 | 33 |
| 67 | 50 | 16 | 17 |
| 80 | 47 (today's rule) | 13 | 33 |
| 80 | 57 | 23 | 23 |

- **Below 34 shared validators this does not work.** A chain could then abort without asking any of them.
- **It also helps chains that share more.** With 80 shared validators, merges survive 23 faulty ones and not 13.

### An abort may not say what it aborts

Two quorums for the **same** value need not share anybody. So there has to be a single value for all aborts. Today there are two, since an
abort names the join that it releases, of chain A or of chain B. With few shared validators, the chains could then abort differently.
Worse, chain A could decide both aborts, [without any faulty validator](../proofs/HPaxos/Examples.lean): its validators follow the newest
quorum of either chain, and a quorum of B for the other abort need not know what A decided.

So here a merged block just says "abort", and that skips the next join of both chains. A chain that already joined releases its locks, and
one that did not may not use that join number any more.

## What it costs

Today a chain can always abort by itself. With fewer shared validators that is impossible, for any rule:

> If two quorums, one of each chain, can have nobody in common, then no protocol has all three of these: a merge can commit, the chains
> always agree, and each chain's quorum can always finish by itself, whatever happened before.

*Why:* take two such quorums, and a run without faults that commits. After each step of that run, ask what each quorum would decide if everybody
else fell silent, also the other quorum. At the start both abort, since neither knows if the other chain wants the merge. At
the end both commit. Every step reaches one validator, so it can change the answer of only one of the quorums. So at some point the
answers differ. If both quorums are cut off right then, the chains disagree. No voting power changes that, because the quorums here
are those that a chain needs to be independent.

So a merge has a **point of no return**, when a quorum has shown that it may commit:

| When | What chain A can do if chain B and the other shared validators are silent |
| --- | --- |
| Before | Abort with its usual quorum, as today |
| After, and `r` shared validators answer | Commit |
| After, and fewer answer | Wait. Chain B may have committed. |

While chain A waits, only what the merge locked stays locked. Everything else on the chain goes on, and it joins no other merge. Without
faults, that window is as long as two rounds of votes.

`s - r + 1` faulty shared validators can also cause it on purpose: they let the merge come this far, and then stop. With 50 shared
validators and `r = 48`, that is 3 of them. So waiting needs a way out.

## A way out without the shared validators

If the shared validators do not answer, but both chains work, the chains can settle it in their own blocks:

1. **Chain B gives up its say.** It finalizes a block which says so, if it has not applied the merge yet. From then on it ignores votes on
   the merge, and only does what chain A finalizes.
2. **Chain A decides.** When it has seen that block, it finalizes that it aborts. If it had committed before, that stands.
3. **Chain B does the same.**

If one chain already applied the merge, the other one can always follow the block that says so.

- **It is always chain B that gives up its say.** If both could, both might wait for each other.
- **Chain B may not abort by itself after step 1.** Chain A may have committed just before it saw that.
- **After step 1, chain B depends on chain A.** So it should wait some time before, such as a minute.
- **Aborting after a while without asking is wrong,** however long the time is. If the other chain had committed, one chain would release what
  the other already used.

**How it is built.** Every block header says which merged block the chain applied last, and whether it gave up its say on the next one. So one
finalized header proves either to the partner. Chains tell each other after every merge, and validators stay connected until both have applied it. A block can
then have an [`Exit`](../crates/merge/src/tx.rs): give up the say, abort with proof that chain B did, or apply what the partner applied, with
proof and the merged blocks themselves. What a chain finalizes this way counts more than what its validators decide together, which
continue from there. They may have decided otherwise by then, and go back. That the chains
still agree, and that there always is a way out, is [proven](../proofs/README.md#exits-exit).

Then a chain only waits if too many shared validators are silent **and** its partner is down or captured, **and** the merge had come to the point
of no return, or chain B gave up its say.

## Choosing `r` for each merge

`r = max(f of A, f of B) + x + 1`, where `x` is how many faulty shared validators a merge has to survive. If that is more than the chains
share, no merge starts, and programs can use messages, such as IBC.

**Everyone has to know `x` before they vote on a merged block.** The voting rules use it to tell when to stop listening to the partner. So it
cannot come from the joins in that block, since validators may see different ones. Instead, each merged block that commits sets `x` for the next
one, from what its joins ask for.

- **More at stake, more signatures.** A program names the `x` it needs, and chains only join it when the next merged block has at least that.
- **More signatures, more aborts.** If shared validators are often away, merges with a high `r` abort. Nothing is lost then
  except time and the fee.
- **More overlap is the real fix.** A high `r` does not make anybody more honest. Fees of merges could go to validators who work for both chains,
  and rise when a merge needs more of them than there are. This needs validator sets that change, which this project does not have.
- **`r`, `x` and both validator sets stay fixed** from the first vote on a merged block until it is decided.

## Whom to trust

| Who is faulty | What can go wrong |
| --- | --- |
| At most `f` in each chain, at most `x` shared | Nothing. At worst a merge aborts or waits. |
| More than `x` shared ones | One chain can commit and the other abort. Neither forks, runs a wrong program, or loses more than what was locked. |
| Chain B is captured, at most `f` in chain A | Chain A does not contradict itself. It may have to wait if the merge came to the point of no return. |
| More than `f` in chain A | Chain A is captured, as today. |

Two votes that contradict each other show who is faulty. So with stake, more than `x` validators could be punished whenever the chains
disagree. This project has no stake.

## What was checked

[`low_overlap.rs`](../crates/hpaxos/examples/low_overlap.rs) visits every state of small networks, in every order of events:

```sh
cargo run --release -p chimera-hpaxos --example low_overlap
```

| Validators (A alone + shared + B alone) | Rule | Result |
| --- | --- | --- |
| 1 + 3 + 1 | today's | Chains agree, and either can always finish alone |
| 2 + 2 + 2 | today's | **One commits, the other aborts** |
| 2 + 2 + 2 | `r = 2` | Chains agree, and may have to wait after the point of no return |
| 2 + 2 + 2 | `r = 1`, or `r = 2` and a faulty shared validator | **One commits, the other aborts** |
| 3 + 4 + 3, one of each kind faulty | `r = 4` | Chains agree, may have to wait |
| 3 + 4 + 3, one of each kind faulty | `r = 3` | **One commits, the other aborts** |
| 2 + 2 + 2 | `r = 2`, but an abort says what it aborts | **The chains abort differently** |
| 1 + 3 + 1, a shared one faulty | `r = 3` | Chains agree, may have to wait. With today's rule they do not agree. |
| 2 + 2 + 2, B captured, a shared one faulty | `r = 2` | A does not contradict itself, may have to wait |
| 5 + 5 + 5, B captured, 3 shared ones faulty | `r = 5` | A does not contradict itself, may have to wait |
| 5 + 5 + 5, B captured, 3 shared ones faulty | three votes for each shared one | **A contradicts itself** |

For the way out, with 2 + 2 + 2 validators and `r = 2`:

| Rule | Result |
| --- | --- |
| Chain B gives up its say, then chain A decides | Chains agree, and can always close the merge without the shared validators |
| No way out | Chains agree, but can wait forever |
| A chain aborts after a while without asking | **One commits, the other aborts** |
| Chain B gives up its say, and aborts at once | **One commits, the other aborts** |

What this does not show:

- **Only small networks with 2 or 3 ballots.** For agreement and the way out, the proofs cover all others. What a chain can do alone is
  only checked here.
- **It leaves out orders of events that cannot matter.** To test that, we compared it with a search that leaves out nothing, in 46 runs
  with 2 or 3 ballots. The chains could decide the same in both. That search is too slow for the larger networks.
- **It is about what can happen, not about when.** It does not model time, leaders, or what validators send each other.
- **Captured chains and the way out are checked separately.** A captured chain B can always claim that it gave up its say, and then
  chain A decides. What chain A writes is up to its own quorum.

## Building it

**Built:** steps 1, 2 and 5, with tests like in step 6, except for a captured partner that stops at the point of no return on purpose. `x` is
the same for all merges of a network. Chain B gives up its say `give_up_ms` after its join, by default a minute. A chain follows its partner once it
has known for `patience_ms` that the partner is ahead. A leader proposes to skip if the partner does not join in time, or if both joined and the merge is not
decided within that time. The Lean model of votes has the new rule, and is compared with the Rust code.

1. **Voting:** `Graph` gets `r`, and the voting rules need to know which values commit. Everything that asks for a quorum then depends on
   the value: first votes, later votes, and decisions. If more than `x` shared validators are caught contradicting themselves, a
   validator ignores votes for the partner from then on, as today. That has to include those it cast itself: the model breaks
   otherwise.
2. **Aborts** become a single value that names no join, and skips the next join of both chains.
3. **Merged blocks** that commit set `x` for the next one.
4. **Proofs:** agreement is proven for these rules already. `Progress` assumes that a chain's honest validators can decide any value. It
   needs the new case in which they can only abort, or wait. The way out is proven.
5. **The way out:** a new entry in the blocks of the base chains to give up the say, one to abort after it, and following the partner's
   block.
6. **Tests** like for the present rules: runs of the Rust code compared with the model, and a captured partner that stops at the point of no return.

## Open questions

1. **What should happen if chain A waits and chain B never comes back?** Proposed: nothing by itself. People can then decide to release what is
   locked, and know that chain B may have committed.
2. **Should programs choose `x` themselves?** Proposed: they can ask for more than the chains' minimum, and never for less. If they ask for too much,
   others have to wait for the shared validators more often, so it should cost something.
3. **Use it for chains with much overlap, too?** Proposed: no by default. They can always abort alone today, which is worth more
   than surviving more faulty validators.
