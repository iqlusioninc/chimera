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

```sh
cargo run -p chimera-node -- liquidation
```

This one liquidates a loan on chain A with a swap pool on chain B, see [below](#a-liquidation-across-chains).
With `--evm`, chain B [runs an EVM](#a-chain-with-an-evm).

`cargo run -p chimera-merge` plays a similar scenario on a simulated network and clock.

### Run your own network

```sh
cargo install --path crates/node
chimera-node init --dir net              # keys, network.json, example users
chimera-node run --dir net --index 0     # one terminal per validator, 0 to 7

chimera-node status --dir net
chimera-node transfer --dir net A 5 dave carol
chimera-node merge --dir net --payer dave \
  "move A 100 pool maker" "move B 90 maker pool" "require B 50 pool"
```

`chimera-node merge --help` lists all steps. A program that needs only one chain runs there without a
merge. `--payer` pays the [fees](#fees-and-batches), with the lowest bids unless `--bid-a` or `--bid-b`
says more.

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

1. **Join.** The application sends the request to both chains. Each finalizes a join with all the
   programs that wait. It charges for them, locks the accounts they touch and records their balances.
   Other accounts are unaffected.
2. **Connect.** A finalized join makes validators connect to the other chain's validators. Shared
   validators already link both chains, so the merge does not wait for the new connections.
3. **Merge.** They decide one block containing both joins and their finalization certificates. It runs
   the programs one after the other. Any validator can check and run it without holding the other
   chain's state.
4. **Apply.** Each chain writes its half, unlocks, and disconnects.

If one chain never joins, the merged block is an **abort** that unlocks the other. A chain needs
only its own quorum to decide this. The programs stay in line, and run once the partner is back.

Until then the chain locks nothing more for it. Validators of both chains see whether the partner
makes progress, and only then propose a join. The others wait after an abort until the partner joins first.
It does, because it finds the waiting programs in the aborted block.

## Fees and batches

Locking is not free. Each chain charges for the locks on its side, in its own asset:

- A program names a payer, who signs it too, and a bid for each chain. It pays the bid times the number of
  balances, reserves, loans and prices it uses there. Each chain has a minimum bid (`min_bid`).
- That minimum rises with demand. If the joins of 10 seconds were more than half full on average, it rises
  by an eighth, otherwise it falls by an eighth. It is never below `min_bid`, and stays 0 if that is 0.
  Programs that bid less wait until it falls. If it changes between the two chains' joins, a chain still
  accepts what was enough in the last 10 seconds. The client looks up the minimum, and bids a quarter
  more while it is raised.
- A chain charges when it joins, before anyone knows whether the program will succeed. **It keeps the
  fee if the program fails.** So useless requests cost as much as useful ones,
  and a program whose payer has too little locks nothing.
- Programs that need only one chain pay the same way, but always at `min_bid`. They lock nothing, and an
  oracle has to get through when many programs wait.
- Plain payments cost a fee that the payer signs, at least the chain's `min_fee`. When a block is full,
  higher fees go first. Validators only queue payments that the payer can afford, at most 64 for each
  account.
- A chain stores the public key of everyone who signs something on it, 2 KB each, forever. So the payer
  owes `key_fee` on top for each new key, once. A program's payer pays for all who sign it, on both
  chains if it needs both. Receiving money needs no key.

The fees collect on each chain. Its treasurer, a user named when the network starts, can take them out
with a program like `withdraw A 20 treasurer`. This never happens in a merged block, so it cannot hold up
a merge. A chain without a treasurer keeps its fees forever.

One lock serves many programs:

- A chain has at most one open join, with every waiting program that fits. They run in order of their bids
  on chain A, then on chain B. If one fails, the others still run.
- If one chain has already joined, the other joins the same programs.
- A program that only one chain joined does not run, because the other picked different ones, refused it
  or was down. It stays in line without paying again, up to three times. Then it fails. Both chains see it in the merged block, so both put it first next time,
  even if only one of them had received it.
- Every program has an expiry time, which everyone who agrees to it signs. After that, no chain runs or
  joins it, so a merged block only runs it if both chains joined it in time. The client sets 10 minutes,
  or what `--expires-in` says. A program that a chain joined before it expired has paid, even if
  the partner is too late.
- A chain remembers finished programs so that none runs twice. It forgets them a
  minute after they expired, because it refuses them by then anyway. So that this takes a day at most, a
  chain also refuses programs that expire more than 24 hours after its block.
- If a join is due, waiting programs may use at least 3/4 of the block before payments and
  single-chain programs get their share. So no chain fills up with payments and leaves its partner
  waiting.
- Between two joins, single-chain programs go first. So merges cannot keep the oracle from changing its
  price for long.

## A liquidation across chains

Each chain can hold the other's asset, and has a swap pool and a lending market. The market lends the
partner's asset against the chain's own, at a price that the chain's oracle sets. Say a loan on
chain A owes 8000 B against 10,000 A, whose value has dropped to 8400 B. Only chain B has a pool that buys A. A
searcher who owns nothing but small change for fees signs this program:

| Step | Chain | What happens |
| --- | --- | --- |
| `flash A 8000 searcher` | A | The market lends 8000 B until the end of the program |
| `liquidate A 8000 for 10000 borrower searcher` | A | They repay the loan and buy its collateral, 10,000 A |
| `cross A 10000 to B searcher` | A → B | The collateral leaves for chain B |
| `swap A@B 10000 for 8406 searcher` | B | The pool pays 8406 B for it |
| `cross B 8406 to A searcher` | B → A | The money comes back |
| `require B@A 8300 searcher` | A | Fails everything unless at least 300 B are left as profit |

At the end the market takes back its 8000 B, and the searcher keeps 406 B. At the lowest bids, the fees
are 7 A and 5 B, and once 10 of each for the searcher's key. No chain could accept its part
alone: chain A would never get its loan back, and nobody on chain B would have any A to sell.

- **Who has to agree:** everyone whose balance the program touches, here only the searcher. The rules of
  the market and the pool allow the rest. The borrower cannot stop a liquidation, but it works only if the
  debt is over 80% of the collateral's value, and takes at most 5% more than it repays.
- **What is locked:** the searcher's balances, that loan, and everything the market and the pool share,
  such as their reserves and the price. Other loans, and payments between users, go on.
- **If it does not work out:** if the loan is healthy, someone else bid more, or the swap pays too
  little, no step takes effect. The searcher pays the fees either way.
  If chain B does not answer, chain A aborts and unlocks the loan. The liquidation is tried again when
  chain B is back.
- **Assets on the other chain:** each chain counts how much of its asset is away, and never takes back
  more. Whoever holds an asset on the other chain trusts that chain with it.

## A chain with an EVM

The two chains do not have to run the same kind of state machine. Either one, or both, can keep its state in
an EVM ([revm](https://github.com/bluealloy/revm)), and the other one does not notice:

```sh
cargo run -p chimera-node -- liquidation --evm    # the pool on chain B is a Solidity contract
chimera-node init --dir net --evm B
chimera-node view --dir net "evm B market 0 100000 75172a8b dave"
chimera-node merge --dir net --payer dave "evm B market 10 100000 bf72d917<minimum as 64 digits> dave"
```

Both chains have to compute the same result of a merged block, and neither has the other's state or code. So
most steps of a merged program work on numbers that both chains lock and exchange, and not on contracts. (There is
also a step that [calls contracts](#calls-to-contracts-in-merges).) An adapter ([`evm.rs`](crates/merge/src/evm.rs)) says where an EVM has each of them:

| What programs use | Where it is in the EVM |
| --- | --- |
| Balance of the chain's own asset | Ether of the user's account |
| Balance of the partner's asset | A token in the contract [`Market.sol`](crates/merge/contracts/Market.sol) |
| Swap pool, lending market, assets on the partner chain | Storage of the same contract, which also has the ether behind them |
| Fees | Ether of an account that only the treasurer can use |

- **In between,** users send ordinary transactions, create contracts, and trade with the same pool. They sign
  them like any program. The contract pays the same price for a swap as a merged program.
- **Locks:** a transaction that would change something locked does not get into a block, even if it does so
  through another contract. It waits until the merge is over or it expires. Others go on.
- **Settling:** the result of a merge is written to the contract's storage directly. A call could fail, and
  then only one chain would have applied the merge.
- **Addresses** are the last 20 bytes of a user's id. If two users have the same, only the first one to use
  it can take part.
- **Gas** costs `gas_price` under `evm` in `network.json` for each unit, on top of the bid. A block has room for
  10 million.

### Ordinary wallets

A chain can also take transactions from Ethereum wallets, and answers their JSON-RPC calls:

```sh
chimera-node init --dir net --evm B --wallet 0x<your address>   # also prints the URL and the chain id
```

Start the validators, then add a network to the wallet with that URL, such as `http://127.0.0.1:9403/rpc/B`, and
that chain id. The wallet starts with 10^18 units, which it shows as 1. CI uses such a chain with ethers and viem:
payments, contracts, events, waiting and replaced transactions.

- **Only if the chain allows it.** Wallets sign with ECDSA, which a quantum computer could forge. So `wallets` is
  off unless `--wallet` or `network.json` turns it on. A forger could spend what wallets have, but not what
  belongs to users with post-quantum keys, nor change blocks.
- **Wallets and users can pay each other** and use the same contracts: `chimera-node transfer --dir net B 5 dave 0x…`.
  A wallet takes part in merges by a [transaction](#merges-by-contracts-and-wallets) instead of a signature.
- **One unit is a wei.** A chain has at most 2^64 of them, so 18 times what wallets show as 1.
- **Fees:** a wallet pays `gas_price` and any tip, but no bid. Higher tips go first when a block is full, after all
  programs. If gas is free, anyone can fill blocks for nothing.
- **Blocks can be faster than ethers expects.** It repeats answers for 250 ms, so whoever sends another transaction
  right after a receipt can get an old nonce. Its option `cacheTimeout: -1` turns that off.
- **Every block is final,** so there is nothing to wait for after the receipt.
- **Validators only have the accounts after the last block,** and remember up to 50,000 blocks with their
  events. A restart or a state sync can forget them. Questions about older events fail instead of returning nothing.
  Calls that name one of the last 256 blocks get the answer for the last one.

### Merges by contracts and wallets

Contracts cannot sign, and wallets sign only transactions. Both can agree to a merged program by calling
`request` of the system contract ([`System.sol`](crates/merge/contracts/System.sol)) instead:

```solidity
bytes32 id = Chimera.SYSTEM.request{value: Chimera.SYSTEM.fee(gas)}(program, gas);

function onSettled(bytes32 id, bool ran) external { ... }   // comes later from the system contract
```

[`Chimera.sol`](crates/merge/contracts/Chimera.sol) writes programs, and
[`Buyer.sol`](crates/merge/contracts/Buyer.sol) is a contract on chain B that buys with the pool on chain A. It has
nothing on chain A, and needs nobody's help if chain A asks for no bid.

- **It counts for the caller's accounts on this chain,** and for paying the bid here. The same address on the other
  chain may belong to someone else, so it has to agree there. The program lists everyone who agrees this way,
  and all others have to sign.
- **The other chain takes this chain's word for it.** Each chain checks who agreed about its own accounts, and a program only
  runs if both joined. A captured chain can only lie about accounts on itself, as it already can about their
  balances.
- **The transit account** lets those trade who have nothing on the other chain. It belongs to nobody, and a
  program that does not leave it as it was fails. `ALL` takes everything that the program put there, because what
  a swap pays only shows when it runs.
- **Callers always hear of the result:** `onSettled` runs in the block that applies the merge, or once the program
  expired. The caller pays for that when it asks. Wallets can look for the event `Settled`. `isLocked` tells
  contracts what an open merge has locked.
- **Once everyone agreed, the merge starts by itself.** If others have to sign, whoever collects their signatures
  sends it. That can also be somebody who only pays, such as on a chain where the caller has nothing:

```sh
chimera-node program --dir net --payer dave \
  "cross B 1000 to A 0x… transit" "swap B@A 1000 for 1 transit" "cross A ALL to B transit 0x…"
# prints what the wallet passes to `request`, and the id. After that:
chimera-node sign --dir net 0x…
```

### Calls to contracts in merges

A merged program can also call any contract that opted in, next to its other steps. If the call fails, so does everything
else, on both chains:

```sh
chimera-node simulate --dir net --payer dave "cross A 10 to B dave dave" "call B 0x<contract> {1} auto <input> dave"
# prints what each step returns and what the calls use. "merge" and "program" with --simulate use the same.
```

- **The program lists what its calls use:** each contract whose code runs, whether calls use its ether, and the words of
  its storage. `--simulate` finds that by running the program on the last state of both chains, and sends nothing if it would
  fail. `--uses` adds more, such as for another path through a contract. If something is missing in the merge, the
  result says what, such as `word 0x… of 0x… is not listed`, and nothing happens. The program still pays.
- **Later steps can use results.** `{3}` stands for what step 3 returns, as an amount or in the input of a call: what a call
  returns, what a swap pays out, or a whole balance after `require`.
- **The chain that has the contract sends its code and those words along** when it joins, and locks the words. Then all validators
  of both chains run the call, in the same EVM. A chain that has no EVM does so, too.
- **A contract opts in** with `Chimera.SYSTEM.open()`, for example when it is created, and out with `close()`. Otherwise
  anyone could lock its storage. Code that only runs through `delegatecall` need not. The built-in
  market is always open, but programs list its numbers by name, such as `"B bridged dave"`.
- **Users agree** to every call in their name, and if a call can change their ether.
- **Calls cannot** create or destroy contracts or see old blocks. After each call, both chains check that no ether appeared or
  disappeared, and that nothing changed that is not listed.
- **It costs** the bid for each listed word and each started KB of code, and `merge_gas_price` of `network.json` for all gas
  that the program asks for. Both chains charge that, because both run it.
- **A merged block has room for** 2 million gas, 256 KB of code per chain, and 4096 words and numbers per chain. The
  slowest code we found takes 130 ms for that much gas on one server: `cargo run --release -p chimera-merge --example gas`.
- **Events** appear in the block that applies the merge. `isWordLocked` tells contracts which words an open merge has locked.

#### Accounts on the other chain

A contract or wallet cannot sign, and the other chain cannot ask it. So it has a separate account there, whose address is a hash of its chain
and its address: `0x…@A` on the command line, and `Chimera.guest` in Solidity. A program can use that account, and call contracts with
it, if its owner agreed on their own chain. Contracts see its address as the caller.

[`Vault.sol`](crates/merge/contracts/Vault.sol) on chain A trades like that with [`Pool.sol`](crates/merge/contracts/Pool.sol)
on chain B, for which the chains have no special rules:

```sh
chimera-node program --dir net --payer dave --simulate \
  "cross A 1000 to B 0x<vault> 0x<vault>@A" \
  "call B market 0 auto <approve(pool, 1000)> 0x<vault>@A" \
  "call B 0x<pool> 0 auto <sell({1}, 1)> 0x<vault>@A" \
  "cross B {3} to A 0x<vault>@A 0x<vault>" \
  "call A 0x<vault> 0 auto <sold({3})> 0x<vault>"
```

Its owner passes the result to the vault, which agrees to it with `request`. If the last call reverts, because the pool paid too little, then
nothing of this happened on either chain.

- **The other chain takes the owner's chain at its word.** If that chain is captured, it can say that they agreed. So such accounts should not
  keep more than they need between merges.
- **They cannot pay for programs.** Somebody with a key has to, unless the other chain charges nothing.

The [design](docs/contract-calls.md) says how contracts could call the other chain from inside their own code.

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
| 66 or fewer | none, unless the network uses the rule below |

Beyond that limit the chains can disagree about whether a merge happened, although neither forks.
A captured chain can also lie about its own accounts, so a counterparty can be paid in worthless
units of the captured chain's asset. This includes a lending market or pool that holds that asset. It can
also take what the other chain's users keep there. But it can never bring back more of the other chain's
asset than went there, so it cannot create any.

### Fewer shared validators

From 34 shared validators of 100, chains can still merge if a merge needs more signatures of them:

```sh
chimera-node init --dir net --only-a 2 --shared 2 --only-b 2 --faulty-shared 0
cargo run -p chimera-node -- halves    # the same network, with a shared validator that goes missing
```

`--faulty-shared` says how many faulty shared validators a merge has to survive. If one chain tolerates `f` faulty validators, a merge then
needs the votes of `f + faulty_shared + 1` shared ones, and not just a quorum of each chain. Giving up on a merge still takes only a
quorum. The price is that **a merge can take longer**. If too many shared validators stop after a quorum has shown that it may commit, neither chain
can finish alone, since the other may have committed. What the merge locked then stays locked, and everything else goes on.

The chains then settle it in their own blocks. After a minute (`give_up_ms`), chain B finalizes that it gives up its say. Chain A sees that and aborts, unless
it had committed, and chain B does the same. If one chain has applied the merge already, the other one follows it. So a merge only stays open while
the partner is down, too, or captured. The [design](docs/low-overlap.md) explains why no rule can avoid that.

### Rollups

Rollups on the same L1 can merge, too. Committees of sequencers confirm merges with the same voting protocol, and a contract on the L1 decides them, so the
tokens never depend on the committees. A [prototype](docs/rollups.md) runs in a simulation, without a real L1 or real validity proofs:

```sh
cargo run --release -p chimera-merge --example settle
```

Without failures a merged block takes four message delays: a proposal and three rounds of votes.

## Crates

| Crate | Contents |
| --- | --- |
| [`chimera-hpaxos`](crates/hpaxos) | Heterogeneous Paxos for two chains, as a pure state machine |
| [`chimera-lane`](crates/lane) | The networked engine: signatures, leader rounds, catch-up, write-ahead log |
| [`chimera-merge`](crates/merge) | Example application on Simplex chains: joins, merged programs, aborts, swaps and loans |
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
- **Few shared validators:** a shared validator that stops at different moments of a merge, a chain that is cut off while its partner runs the merge,
  power loss on every machine while chain B waits for chain A, a state sync past a merge that the chains settled themselves, and random schedules in which the
  shared validators' decisions come late, never, or after the chains settled it.
- **Fees and batches:** 40 trades with one pool in at most four merged blocks, 100 useless programs that pay
  and do not hold up a better bid, programs that cannot pay, withdrawals by the treasurer and by others, a full pool, and programs that only one chain
  joined.
- **Contracts:** random programs that must conserve both assets, a partner that lies about what it holds,
  and the liquidation above with a healthy loan, two competing programs, a dead partner, and power loss at
  twelve points.
- **EVM:** the same random programs on a chain with and one without an EVM, the contract's view of every number,
  swaps through the contract and by programs, transactions that touch locked numbers directly or through other
  contracts, the liquidation with an EVM on either chain or both, and a pool that both kinds of users share.
- **Wallets:** a known transaction, every changed bit of others, replays on the same and other chains, order by price
  and nonce, locked accounts, a full pool, and a real network used through ethers and viem.
- **Merges by contracts and wallets:** agreeing for others, on the wrong chain or to other terms, forged results,
  programs that are refused, expire or never get an answer, callbacks that burn all their gas, and the example contract
  on a real network.
- **Calls in merges:** 400 random sets of contracts that must do the same as in an ordinary transaction, and fail if any
  one thing is missing on the list, contracts that did not opt in, forged code and words, every instruction that
  could see or change something unlisted, joins with too much gas, code or words, and calls on a real network.
- **Calls across chains:** the vault and the pool above, also on a real network, a vault that refuses the result, others
  who agree for an account that is not theirs, results that are missing or too large, and simulations of the same
  400 random sets of contracts.
- **Rollups:** random runs of two rollups and their contract, compared with the [model](proofs/README.md#rollups-rollup), with reorgs, dead rollups and
  committees that confirm two outcomes, forged certificates and proofs, a user who gets tokens before the L1 knows of the merge, an L1 that ends one when the lane
  is stuck, and merges that miss their deadline after they were confirmed, also with validators that are down during the undo or all restart after it.
- **Processes:** the demos above, including a withdrawal of the fees, with real sockets, disks and `SIGKILL`.

Removing the freshness rule, the cross-chain check, a quorum member or either log sync each makes a
test fail.

## Proofs

[`proofs`](proofs) contains machine-checked Lean 4 proofs about models of the voting rules, of
validator restarts, of leader rounds, of merges, of how chains settle a merge themselves, and of rollups:

- A chain within its own fault limit never decides two values, even if every validator that belongs
  only to the partner, and every tolerated shared one, is faulty.
- If both chains are within their limits and the cross-chain limit above also holds, both decide the
  same value.
- A validator that runs this code never contradicts an earlier vote, however often it crashes, even
  if it loses everything not yet synced to disk. The two results above rely on this.
- A chain within its limit keeps deciding once the network is stable, whatever its partner does.
- A merge then has exactly the effect of running the programs that both chains joined, in order, over
  the real balances of both. If a step fails, its program changes neither chain. No program runs twice.
- A chain's asset is never created or destroyed by payments, fees or merges, even if the partner lies.
- Every program pays at least the minimum bid for all that it locks, before anyone knows its result.
- Only accounts whose owners signed are locked, and closing a join always unlocks them.
- With `faulty_shared`, chains that settle merges themselves still agree on every merge. While both are within their limits, they can always
  settle one with at most three blocks, even if no shared validator ever comes back to vote on it.
- With [rollups](docs/rollups.md), both have the same outcome for every merge, and their bridges can pay, whatever the sequencers do. Confirmed merges
  run, unless a rollup misses the deadline. Then both undo what they built on it.

The merge proofs assume that all owners sign, so they do not cover those who agree on chain, or the transit account.
They cover payments of a chain's own asset, not the contracts, assets on the other chain, or
programs that run on one chain. Those are only tested.

CI also replays random runs of the Rust code through the models and fails on any difference. The
[proof README](proofs/README.md) lists the assumptions and what is not covered.

## Keys and signatures

Signatures and connections are meant to withstand quantum computers:

| Use | Algorithm |
| --- | --- |
| Votes, certificates, lane messages, transactions | ML-DSA-65 (FIPS 204) |
| Key exchange between validators | ML-KEM-768 (FIPS 203), signed with ML-DSA-65 |
| Encryption of connections | ChaCha20-Poly1305 |
| Digests | SHA-256, and SHA3-256 in the handshake |

The exception are transactions of [Ethereum wallets](#ordinary-wallets), on chains that allow them. Apart from
that, there is no classical algorithm next to them, so a break of ML-DSA or ML-KEM breaks Chimera. The HTTP API is
not encrypted at all.

A public key has 1952 bytes and a signature 3309, compared with 32 and 64 for Ed25519. So keys are
stored once and otherwise named by their hash:

- **Validators** go by the hash of their key on the network and in certificates.
- **Users** do, too: accounts, programs and `network.json` contain 32-byte ids. The first transaction
  that a chain accepts from a user includes the key, and the chain keeps it in its state. Later ones can
  leave it out. `/status` shows whether a chain knows a key, and the client leaves out those that every
  chain in the program knows.
- Users sign whether they left out their key, so nobody else can remove it from a program on its way to
  a chain that needs it.
- A merged block can contain signatures without keys, which the other chain cannot check. It does not
  have to: a program only runs if both chains joined it, and each checks all signatures before it joins.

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
| Submissions | 1000 | 22, with a validator returning |
| Summaries | 1000 | 61, with a validator returning |
| Answers | 4 MiB | 5.4 MB, with 128 programs at once, a validator returning and one silent |

So a validator that catches up under heavy load can reach the limit on answers, and then waits a moment
for the rest. With twice the limit it did not catch up faster, but floods cost twice as much.

One faulty validator that floods at 10,000 packets a second did not slow merges down much: the network
settled 21 to 26 programs per second, compared with 24 when that validator was silent. It made each
other validator send it up to 4.7 MB/s.

Without faults, the network settled 29 programs per second in 2.6 merged blocks when 16 were always
waiting, and 199 in 1.8 merged blocks when 128 were. The median wait was 0.5 s and 0.6 s.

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

| Programs at once | Others | Blocks missed | Caught up after |
| ---: | --- | ---: | ---: |
| 16 | all correct | 48 | 1.1 s |
| 128 | all correct | 24 | 3.5 s |
| 16 | one silent | 28 | 0.5 s |
| 128 | one silent | 26 | 2.9 s |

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
- Exactly two chains with fixed validator sets and one vote per validator. They have to share about two thirds of
  their validators, or a bit more than one third with `faulty_shared`.
- With `faulty_shared`, a merge can wait for `give_up_ms` and longer if its shared validators stop, and until the partner is back if that is down, too.
  Faulty shared validators can cause the first on purpose, if merges cannot commit without them. How many faulty ones to survive is fixed for the network. The proofs cover how such
  chains vote, how they skip a merge, and that settling one themselves keeps them in step. They do not cover how long that takes.
- When a merge that both chains joined is skipped, only the chain that gives up on a program after three tries knows that. The other one can
  charge for it, and tells its contracts only when it expires.
- Votes are individual ML-DSA signatures, with no aggregation. A certificate from 5 validators has
  17 KB, and one from 86, the quorum of the largest chain, 285 KB.
- A chain keeps the key of everyone who ever sent it a transaction, 2 KB each. So a state can hold about
  500,000 such users before it is too large to sync. Whoever fills it pays `key_fee` each time,
  so that has to be high enough. Nobody gets it back, and keys are never removed.
- If a user leaves out a key that only one chain knows, that chain charges for the program, but it never
  runs. The client avoids this.
- A block has room for 1 MiB of transactions, about 150 programs with two signatures each. If more are
  waiting, both chains may pick different ones at first. With 256 always waiting, none of about 36,000
  failed because of that, but a program still can if one chain cannot charge it three times in a row, or
  if programs that one chain refuses take up all the room. Payments then get only 1/4 of every block
  that contains a join.
- Merged blocks run one at a time, and each chain's join locks its accounts until a merged block closes it.
  While a partner is down, that takes several rounds, and programs that arrive meanwhile wait.
- Whoever pays can still hold a pool or a price for one merged block at a time. The minimum bid
  rises when joins fill up, but not if a few small programs keep asking for the same pool. The minimum
  fee and the price of a key are fixed when a network starts. So all of them have to be high enough.
- The minimum bid takes about a minute of full joins to double. A leader can raise it with programs of its
  own, but pays for them.
- A program that bids less than the partner's `min_bid` can pay the first chain for nothing. So can one that
  bids just enough, if both chains join at once while a minimum changes.
- If the adapter for an EVM misreads the contract with the pool and the market, that chain can lose what the contract has.
- Merged programs can only call contracts that opted in, which existing ones cannot without a wrapper. A simulation
  shows what a call uses now. If a contract then uses something else, because others changed it first, the program fails and
  still pays.
- Contracts cannot call the other chain from inside their code. Someone has to write the steps beforehand, see the
  [design](docs/contract-calls.md).
- Both chains need the same version of the EVM. If their joins name different ones, all programs with calls fail.
- A chain that charges for joins needs a payer who has something there. Contracts and wallets of the partner have
  to find one. Nobody can take back that they agreed before the program expires.
- If a program needs contracts or wallets of both chains, one chain can start it before those of the other agreed.
  The payer then pays for nothing.
- Programs that contracts ask for wait in memory. If all validators restart before a chain joins one, someone has to
  send it again.
- The signatures of Ethereum wallets are not safe from quantum computers. Merges
  write to the token without `Transfer` events. JSON-RPC has no filters, subscriptions or traces, no accounts of older
  blocks, and no Merkle proofs. Blob and account-code transactions are refused. The whole EVM is in memory.
- Wallets' transactions have no expiry date. One that waits for an earlier nonce stays until it is replaced, a better one
  needs its place, or the validator restarts.
- A transaction that needs something locked costs nothing until it runs. A leader stops trying them after 20
  million gas for each block.
- The proofs cover merged programs and locks, but not the EVM. Random tests compare chains with and without one.
- One key per chain can withdraw all its fees, and it cannot be replaced. Nothing pays validators
  automatically.
- A program pays even if it fails because one chain refuses it, or because three merges were aborted. That
  takes three separate outages, or faulty leaders. For one payment, a program that one chain always
  refuses can lock its accounts on the other three times until the timeout.
- Blocks carry the time of their leader's clock. Validators do not vote for a block that is over 2 seconds
  ahead of their own clock, so clocks have to be about right. A faulty leader can repeat the time of the
  last block, and so accept a program that has just expired. The next honest leader ends that.
- A merge that both chains joined in time can finish after its programs expire. What they use stays locked
  until then, so it does not change meanwhile.
- Programs cannot be withdrawn before they expire.
- The bid on chain A counts first on both chains, so a high bid on chain B alone does not help much.
- Validators see a program before it runs and choose the order, so they can take a searcher's profit.
- Loans carry no interest, and nobody covers a loss if collateral becomes worth less than the debt. One
  key sets the price. Pools and markets are fixed when a network starts, and nobody can add to them.
- The amount that crosses back must be known when signing. If the swap pays more, the rest stays on the
  other chain.
- The leader chooses when to abort, so a faulty leader can delay a merge that would have succeeded.
- Logs and memory grow while a partner is down. A faulty validator can also grow them by sending many
  valid messages.
- Every validator keeps the whole state in memory and hashes all of it at each checkpoint, which takes
  about 50 ms for a million accounts. States over 1 GiB cannot be synced. Accounts and keys stay in
  the state forever, so it still grows. The ids of finished programs stay for about a day at most.
- Beyond its fault limit, a partner can put programs that expire much later into its joins. The other chain
  then remembers those until they expire, too.
- A state download that takes longer than about two checkpoint intervals starts over, because peers
  only keep the last two states.
- A state sync does not bring back what a validator signed. One that lost its data must not return
  with the same key.
- Validators forget the results of old merges. After a restart or a state sync, they only know those
  that came after the state they continue from. They still know which requests are settled, until a
  minute after those expire.
- Only the lane limits floods. The base chains answer every request for blocks or states.
- Never run a validator from an old backup of its data, or on two machines at once. It could
  contradict its earlier votes, and others would then treat it as faulty.

## License

[Apache-2.0](LICENSE)
