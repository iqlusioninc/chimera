# Design: contract calls in merged blocks

**Status:** stages 1 and 2 are built, see the [README](../README.md#calls-to-contracts-in-merges) for how to use them. Stages 3
and 4 are not. [What changed](#what-changed-while-building-it) lists where they differ from the first version of this document.

Today a merged program has a fixed set of steps, such as payments and swaps in the built-in pool. This design lets it
call any contract that opts in, on either chain, and use the results on the other one. Either all of it takes
effect, or none.

## Example

A contract `Vault` on chain A wants to sell ether of A in a pool on chain B that this project knows nothing about:

| Step | Chain | What happens |
| --- | --- | --- |
| 1. `cross A 1000 to B` | A → B | The ether leaves for the account that `Vault` has on chain B |
| 2. `call B token.approve(pool, 1000)` | B | That account lets the pool take it |
| 3. `call B pool.sell(1000, least)` | B | The pool pays in B, and returns how much |
| 4. `cross B [result of 3] to A` | B → A | What the pool paid goes to `Vault` |
| 5. `call A Vault.sold([result of 3])` | A | `Vault` notes it, or reverts, and then nothing of this happened |

`Vault` asks for this with `request`, as it can today.

## The main idea

Both chains have to compute the same result, and neither has the other's contracts. So:

1. **The program lists what its calls use:** contracts with the hash and size of their code, words of storage, and
   accounts whose ether changes. A simulation finds these.
2. **Each chain's join brings its part:** the code and the current values. The chain locks the values.
3. **Every validator of both chains runs all calls** on what the two joins contain, with the same EVM.
4. **Each chain writes its own changes to its storage.** That cannot fail.

A call that uses anything not on its list fails, and the whole program with it. The result says what was missing.

This keeps the property that everything else relies on: the effect of a merged block only depends on its content.

### Alternatives

| | Why not |
| --- | --- |
| Each chain runs only its own calls and certifies the results | Whenever a program goes on to the other chain, it waits for another finalized block, and everything stays locked meanwhile |
| Validity proofs of each chain's part | One chain's part can depend on the other's result, so this needs the same rounds, and proofs take much longer than a merge |
| Every validator keeps both chains' state | The chains would no longer be independent |

## Programs

A new step, `Call`:

| Field | Meaning |
| --- | --- |
| `chain`, `to`, `value`, `data` | As in any call. `value` is ether of that chain |
| `from` | Who calls: a user or contract of that chain, or the account there of one from the other chain (see below) |
| `gas` | Most gas it can use |
| `fills` | Which words of `data` to replace with results of earlier steps |

- **Results.** A call results in the words that it returns, and a payment, crossing or swap in its amount.
  Amounts of later steps can be such a result too. This is more general than `ALL`, which stays.
- **One list per program**, for all of its calls. It is part of what everyone agrees to. So they also agree to the exact
  code that runs, and an upgrade in between makes the program fail.
- **What a call cannot do:** create contracts, destroy them, or read hashes of old blocks. The block's number
  and time are those of the chain's join, and the gas price is 0. A call does not count as a transaction, so nonces stay.

### Accounts on the other chain

The same address can belong to someone else on the other chain. So whoever agrees on chain gets a separate account
there, whose address is a hash of their chain and their address:

- The other chain accepts calls from that account if its owner agreed on their own chain. That also tells
  contracts who calls them.
- The account can keep things between merges, such as tokens. Unlike the transit account, it need not be left as it was.
- Users who sign have the same id on both chains, and need none of this.

## Locks

So far, a chain locks numbers that it knows by name. Now it also locks words of other contracts' storage. The
rule stays the same: a transaction that would change something locked waits, and others go on.

**A contract has to opt in** by calling `open()` of the system contract, for example when it is created. Otherwise
anyone could lock any contract's storage for a small fee, or for nothing if the chain has no minimum bid. Code that others
only run by `delegatecall` need not opt in, because nothing of its own gets locked.

- **Users** have to agree if their ether changes, as they do today for payments.
- **The built-in market** is open, but programs name its numbers as before. A chain refuses raw words of it, and both
  chains translate the names to words before they run anything. Otherwise the same number could have two names, and
  two programs in one block could change two copies of it. Allowances of its token get a name too.
- **The market's ether and token supply** follow from other numbers, some of which can change during a merge. So calls only
  see the locked part of its ether, and cannot read the supply.

## Checks after each call

These do not trust the EVM or the contracts:

- All ether that is locked on a chain adds up to the same as before, and the market's still matches the numbers that it stands for.
- Nothing changed that is not on the list.
- No code changed.

If a check fails, so does the program. The cap on assets that return to their own chain stays as it is.

## What it costs

Both chains run every call, so both charge when they join, whatever the result:

- **The bid** for everything that is locked on the chain, as today. Each word counts once.
- **Gas**, as much as the program asked for, at a new `merge_gas_price` of each chain. A chain without an EVM needs that too.
- **Code**, one bid for each started KB, on the chain where the contract is.

| Limit | Value | Why |
| --- | --- | --- |
| Gas in a join | 2 million | See below |
| Locked numbers and words in a join | 4096 | The limit today. About 256 KB if words are grouped by contract |
| Code in a join | 256 KB, each contract once | Ten contracts of the largest size. With the words, that is 2/3 of the room for programs in a join |

We measured this with code that only uses one expensive instruction or built-in contract, on one server:

| 2 million gas of | Time |
| --- | --- |
| Checking signatures (`ecrecover`) | 128 ms |
| The slowest operations on the curves BLS12-381 and BN254 | 51 ms and 28 ms |
| Hashing | 18 ms |
| Arithmetic | 6 ms |

The first version said 5 million, but signatures would take over 300 ms then. A faster library for them would allow more.
`cargo run --release -p chimera-merge --example gas` measures these and about 35 others.

The program states the size of the code, so that both chains can tell if it still fits into a block. They have to pick
the same programs, but only one of them has the code.

## Whom to trust

- **A captured chain can lie about its own contracts:** their code, their storage, and which of them agreed. For a contract on
  the honest chain, that is like calling a malicious contract. It should limit what it can lose, for example by a least price.
- **It cannot change the honest chain's contracts in any other way.** Those run with the code and values from the honest
  chain's own join, and only for callers who agreed there, or for accounts of the captured chain's users.
- **What such accounts own on the honest chain is at risk,** because the captured chain can say that their owners agreed.
  They should not keep more there than needed.
- **It cannot use up the partner's time.** A chain only runs programs that it joined itself, within its own limits.
- **Both chains must have the same EVM.** A bug that makes validators disagree affects one chain today. Now it could
  split a merge. So a join names the version of the rules. If two joins differ, all programs with calls fail.
  Both chains have to upgrade before either uses new rules.

A chain without an EVM still needs one to run merges, but keeps no state for it.

## What users see

- **Finding the list:** `chimera-node simulate` runs the program on the last state of both chains, and adds the list and the
  gas. It asks one validator of each chain. If a pool uses other words at other prices, users can add those.
- **Events** of merged calls show up in the block that applies the merge, so indexers and wallets find them.
- **Results** say which step failed, why, and what was missing on the list.
- **Contracts** get a function `isWordLocked(contract, word)` next to `isLocked`.

## Calls from inside contracts

With the steps above, someone has to write down all calls beforehand. A later stage lets a contract call the other
chain in the middle of its own code:

```solidity
bytes memory result = Chimera.OTHER.call(target, data);
```

A built-in contract runs the call on the other chain's part of the same list, and returns the result. The caller is
the contract's account there. revm lets us add such built-in contracts without changing it.

Two restrictions keep it simple:

- **No calls back.** A call that came from the other chain cannot call that chain again. Otherwise a contract could
  be entered in the middle of its own changes, across two separate EVMs.
- **No partial failures.** If a contract undoes its changes after such a call and its caller goes on, only one of the two EVMs
  would forget them. So the whole program fails then. A mark in temporary storage shows it, because it
  disappears along with those changes.

This only works in a merged block. In an ordinary transaction, the call fails.

## Proofs

The models would treat a program as any function that maps the locked values to new ones, or fails. They need not know what
an EVM is:

- `merge_is_atomic` and `locks_are_live` should carry over if locks can be on any key, not only on accounts.
- `supply_conserved` would follow from the checks after each call, whatever contracts do.
- **Not covered:** that revm gives the same result everywhere, agreement on chain, and accounts on the other
  chain. Only tests cover those.

## Building it

Each stage is a PR of its own. The first two change the formats, so networks start over.

1. **Calls:** the new step, lists, `open`, locks on words, checks, fees, limits and events. Only signers and accounts of
   the same chain can call. Includes measuring all expensive instructions.
2. **Across chains:** results in later steps, accounts on the other chain, `simulate`, and the example above on a real network.
3. **Calls from inside contracts.**
4. **Proofs** for locks on any key and for arbitrary programs. Possible any time after stage 1.

The most important tests:

- Random contracts give the same result on both chains, and in an ordinary transaction.
- A list with one entry missing always fails cleanly.
- Nothing locks a contract that is not open.
- Two names never mean the same number.
- Forged code, values and callers only hurt the chain that forged them.

## What changed while building it

- **Ether of contracts** is listed separately. A contract can be listed for its code alone, and then calls cannot even see how
  much ether it has. If it is open, calls can use its ether without its own agreement.
- **Users with code:** a chain refuses a program with calls if a listed user is a contract, unless the contract is
  listed too. Otherwise the partner would pay it without running its code.
- **Impossible code:** a join cannot bring code that starts with `0xef`. No EVM creates it, and the library stops the
  whole process if it is malformed. A captured chain could have used that against its partner.
- **`EXTCODEHASH`** only works for listed contracts, because for others it depends on their number of transactions.
- **Tokens of contracts:** a pool holds the partner's asset in the market contract, where its balance has a name like a
  user's. Such numbers count like the pool's ether: if it is open and its ether is listed, it need not agree each time.
- **Results** replace parts of steps through one list for the whole program (`fills`), not one per call. An amount
  that results in the largest number fails, because it would mean `ALL`.
- **Accounts on the other chain** cannot pay for programs. Their owner's chain could not tell what they pay.
- **`simulate`** cannot name every number of the market. It tries the users, contracts and arguments that it saw.
- **The leader** has to count words and slots as well as bytes. Otherwise it could build a join that nobody can decode.

## Questions that are settled

All as proposed.

1. **Opt in, or every contract?** Proposed: opt in. Then existing contracts, such as most tokens, have to be
   deployed again or wrapped. The alternative is a high minimum bid, which also makes honest merges expensive.
2. **Send the code every time?** Proposed: yes. It is simple, and nobody can lack it. If joins get too full, chains could
   keep the partner's code, and joins only its hash. But then a merge depends on more than its content.
3. **Is stage 3 needed?** Stages 1 and 2 already let contracts trade across chains. Stage 3 is what makes it
   feel like one EVM, but it is also the riskiest part. Proposed: decide after stage 2.
