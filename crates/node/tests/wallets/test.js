// Uses a running network with ethers and viem, see run.sh.
const { ethers } = require('ethers');
const viem = require('viem'); const { privateKeyToAccount } = require('viem/accounts');
const { execFileSync } = require('child_process'); const fs = require('fs'); const assert = require('assert');
const c = JSON.parse(fs.readFileSync('Counter.json'));
const cli = (...a) => execFileSync(process.env.BIN, a).toString().trim();
const NET = process.env.NET; const t0 = Date.now(); const say = (...x) => console.log(((Date.now()-t0)/1000).toFixed(1)+'s', ...x);
(async () => {
  // Otherwise ethers repeats answers for 250 ms, such as the nonce, and blocks are faster than that.
  const options = { pollingInterval: 300, cacheTimeout: -1 };
  const p = new ethers.JsonRpcProvider(process.env.URL, undefined, options);
  const other = new ethers.JsonRpcProvider(process.env.OTHER, undefined, options);
  const w = new ethers.Wallet(process.env.KEY, p);
  say('ethers', (await p.getNetwork()).chainId, ethers.formatEther(await p.getBalance(w.address)), await p.getFeeData());
  // payment
  const to = ethers.Wallet.createRandom().address;
  let tx = await w.sendTransaction({ to, value: 12345n }); let r = await tx.wait();
  assert.equal(r.status, 1); assert.equal(r.gasUsed, 21000n); assert.equal(await other.getBalance(to), 12345n);
  say('paid, on another validator too, in block', r.blockNumber);
  assert.equal((await p.getTransaction(tx.hash)).from, w.address);
  // legacy
  tx = await w.sendTransaction({ to, value: 1n, type: 0 }); r = await tx.wait(); assert.equal(r.type, 0);
  // access list
  tx = await w.sendTransaction({ to, value: 1n, type: 1, accessList: [{ address: to, storageKeys: [ethers.ZeroHash] }] }); r = await tx.wait(); assert.equal(r.gasUsed, 21000n + 2400n + 1900n);
  say('types 0 and 1');
  // market
  const M = ethers.hexlify(ethers.toUtf8Bytes('chimera-merge-market'));
  const m = new ethers.Contract(M, ['function sellEther(uint256) payable returns (uint256)', 'function balanceOf(address) view returns (uint256)', 'function transfer(address,uint256) returns (bool)', 'function symbol() view returns (string)', 'function decimals() view returns (uint8)', 'function reserves() view returns (uint256,uint256)', 'event Transfer(address indexed from,address indexed to,uint256 amount)'], w);
  say('token', await m.symbol(), await m.decimals(), await m.reserves());
  r = await (await m.sellEther(1, { value: 5000n })).wait(); const got = await m.balanceOf(w.address);
  assert.equal(r.logs[0].args.amount, got);
  await (await m.transfer(to, 7n)).wait();
  const ev = await m.queryFilter(m.filters.Transfer(null, to), r.blockNumber); assert.equal(ev.length, 1); assert.equal(ev[0].args.amount, 7n);
  say('traded and found events', got);
  // deploy, call, revert
  const f = new ethers.ContractFactory(c.abi, c.bin, w); const d = await f.deploy(); await d.waitForDeployment();
  assert.notEqual(await p.getCode(d.target), '0x');
  let heard; d.on('Counted', (who, n) => { heard = n; });
  await new Promise(r => setTimeout(r, 1500));
  await (await d.add(5)).wait(); assert.equal(await d.count(), 5n);
  await assert.rejects(d.add(100), e => { say('revert:', e.reason, '|', e.code); return e.reason === 'too many'; });
  for (let i = 0; i < 30 && heard === undefined; i++) await new Promise(r => setTimeout(r, 200));
  say('heard event', heard); assert.equal(heard, 5n); d.removeAllListeners();
  // several at once, and a replacement
  const n = await p.getTransactionCount(w.address);
  const many = await Promise.all([3, 2, 1, 0].map(i => w.sendTransaction({ to, value: 1n, nonce: n + i, gasLimit: 21000 })));
  await Promise.all(many.map(t => t.wait())); say('four at once, out of order');
  await assert.rejects(w.sendTransaction({ to, value: 1n, nonce: n, gasLimit: 21000 }), e => { say('old nonce:', e.code); return e.code === 'NONCE_EXPIRED'; });
  const wait = await w.sendTransaction({ to, value: 1n, nonce: n + 5, gasLimit: 21000, maxFeePerGas: 2n, maxPriorityFeePerGas: 1n });
  assert.equal((await p.getTransaction(wait.hash)).blockNumber, null);
  await assert.rejects(w.sendTransaction({ to, value: 2n, nonce: n + 5, gasLimit: 21000, maxFeePerGas: 2n, maxPriorityFeePerGas: 1n }), e => { say('no raise:', e.code); return e.code === 'REPLACEMENT_UNDERPRICED'; });
  const fast = await w.sendTransaction({ to: w.address, value: 0n, nonce: n + 5, gasLimit: 21000, maxFeePerGas: 9n, maxPriorityFeePerGas: 5n });
  assert.equal(await p.getTransactionCount(w.address, 'pending'), n + 4);
  await (await w.sendTransaction({ to, value: 1n, nonce: n + 4, gasLimit: 21000 })).wait(); r = await fast.wait(); assert.equal(r.gasPrice, 6n);
  say('replaced a waiting transaction');
  await assert.rejects(new ethers.Wallet(ethers.id('poor'), p).sendTransaction({ to, value: 1n }), e => { say('poor:', e.code); return e.code === 'INSUFFICIENT_FUNDS'; });
  // with the chain's own users
  const dave = '0x' + cli('address', '--dir', NET, 'dave').replace('0x', '');
  await (await w.sendTransaction({ to: dave, value: 10n ** 9n })).wait();
  cli('transfer', '--dir', NET, 'B', '40', 'maker', to); say('a user paid a wallet');
  say(cli('merge', '--dir', NET, '--payer', 'dave', `evm B ${w.address} 77 100000 00 dave`));
  const mark = await p.getBlockNumber(); let head = mark; while (head < mark + 8) { await new Promise(r => setTimeout(r, 300)); head = await p.getBlockNumber(); } let seen = 0;
  for (let b = 1; b <= head; b++) { const x = await p.getBlock(b, true); if (!x) continue; for (const t of x.prefetchedTransactions) if (t.from.toLowerCase() === dave.toLowerCase()) { seen++; assert.equal((await p.getTransactionReceipt(t.hash)).status, 1); } }
  assert.equal(seen, 1); say('ethers reads all', head, 'blocks, with the program');
  // viem
  const chain = viem.defineChain({ id: Number((await p.getNetwork()).chainId), name: 'x', nativeCurrency: { name: 'B', symbol: 'B', decimals: 18 }, rpcUrls: { default: { http: [process.env.URL] } } });
  const pub = viem.createPublicClient({ chain, transport: viem.http(), pollingInterval: 300 }); const acc = privateKeyToAccount(process.env.KEY);
  const wal = viem.createWalletClient({ account: acc, chain, transport: viem.http(undefined, { batch: true }) });
  const h = await wal.sendTransaction({ to, value: 3n }); const vr = await pub.waitForTransactionReceipt({ hash: h }); assert.equal(vr.status, 'success');
  const h2 = await wal.writeContract({ address: d.target, abi: c.abi, functionName: 'add', args: [2n] }); await pub.waitForTransactionReceipt({ hash: h2 });
  assert.equal(await pub.readContract({ address: d.target, abi: c.abi, functionName: 'count' }), 7n);
  const logs = await pub.getContractEvents({ address: d.target, abi: c.abi, eventName: 'Counted', fromBlock: BigInt(r.blockNumber) }); assert.equal(logs.length, 1);
  for (let b = BigInt(head) - 20n; b <= BigInt(head); b++) await pub.getBlock({ blockNumber: b, includeTransactions: true });
  await assert.rejects(pub.simulateContract({ account: acc, address: d.target, abi: c.abi, functionName: 'add', args: [100n] }), e => { say('viem revert:', e.cause?.reason); return e.cause?.reason === 'too many'; });
  say('viem', await pub.estimateFeesPerGas(), await pub.getFeeHistory({ blockCount: 3, rewardPercentiles: [50] }));
  // A wallet takes part in a merge, and a user pays for it on chain A.
  const at = (name) => ethers.hexlify(ethers.toUtf8Bytes(name));
  const s = new ethers.Contract(at('chimera-merge-system'), ['function fee(uint256) view returns (uint256)', 'function request(bytes program, uint256 gas) payable returns (bytes32)', 'function waits(bytes32,address) view returns (bool)', 'function isLocked(uint256,address) view returns (bool)', 'event Requested(bytes32 indexed id, address indexed user, uint256 gas, bytes program)', 'event Settled(bytes32 indexed id, address indexed user, bool ran, bool told)'], w);
  const [program, id] = cli('program', '--dir', NET, '--payer', 'dave', `cross B 1000 to A ${w.address} transit`, 'swap B@A 1000 for 1 transit', `cross A ALL to B transit ${w.address}`).split('\n');
  const token = await m.balanceOf(w.address);
  assert.throws(() => cli('sign', '--dir', NET, program), /accepted/, 'the wallet did not agree yet');
  r = await (await s.request(program, 0, { value: await s.fee(0) })).wait();
  assert.equal(s.interface.parseLog(r.logs[0]).args.id, id); assert.equal(await s.waits(id, w.address), true);
  say(cli('sign', '--dir', NET, program));
  const settled = async (id) => { for (let i = 0; i < 100; i++) { const [x] = await s.queryFilter(s.filters.Settled(id), r.blockNumber); if (x) return x; await new Promise(r => setTimeout(r, 200)); } throw new Error('not settled'); };
  let end = await settled(id); assert.equal(end.args.ran, true); assert.equal(await s.waits(id, w.address), false);
  assert.ok(await m.balanceOf(w.address) > token); say('a wallet traded on chain A', await m.balanceOf(w.address) - token);
  const told = await p.getTransaction(end.transactionHash); assert.equal(ethers.dataLength(told.data), 100); assert.ok((await p.getTransactionReceipt(told.hash)).logs.length === 1);
  // A contract does all that by itself.
  const bf = new ethers.ContractFactory(['function buy(uint64,uint64,uint64) payable returns (bytes32)', 'function waiting() view returns (bytes32)', 'event Bought(address indexed buyer, uint256 amount)', 'event Refunded(address indexed buyer, uint256 amount)'], '0x' + fs.readFileSync('../../../merge/contracts/Buyer.hex').toString().trim(), w);
  const shop = await bf.deploy(); await shop.waitForDeployment();
  for (const [least, event] of [[1n, 'Bought'], [10n ** 9n, 'Refunded']]) {
    const bid = 5n; r = await (await shop.buy(1000n, least, bid, { value: 1000n + 3n * bid + await s.fee(200000) })).wait();
    end = await settled(await s.interface.parseLog(r.logs[0]).args.id); assert.equal(end.args.ran, event === 'Bought'); assert.equal(end.args.told, true);
    const [e] = await shop.queryFilter(shop.filters[event](w.address), r.blockNumber); assert.ok(e.args.amount > 0n); assert.equal(e.blockNumber, end.blockNumber);
    say('contract:', event, e.args.amount);
  }
  // A merge calls a contract that opted in.
  const pf = new ethers.ContractFactory(['constructor(bool) payable', 'function add(uint256) payable returns (uint256)', 'function sum() view returns (uint256)', 'event Added(address indexed by, uint256 amount, uint256 sum)'], '0x' + fs.readFileSync('../../../merge/contracts/Probe.hex').toString().trim(), w);
  const [probe, closed] = [await pf.deploy(true), await pf.deploy(false)]; await probe.waitForDeployment(); await closed.waitForDeployment();
  const add = pf.interface.encodeFunctionData('add', [7]).slice(2);
  const merge = (to, ...uses) => cli('merge', '--dir', NET, '--payer', 'dave', ...uses.flatMap(u => ['--uses', u]), 'move A 1 dave dave', `call B ${to} 0 100000 ${add} dave`);
  let said = merge(probe.target); say(said); assert.match(said, /step 2: 0x[0-9a-f]{40} or its ether is not listed/);
  said = merge(probe.target, `B ${probe.target}`); say(said); assert.match(said, /step 2: word 0x0{64} of 0x[0-9a-f]{40} is not listed/); assert.equal(await probe.sum(), 0n);
  say(merge(probe.target, `B ${probe.target} 0`)); assert.equal(await probe.sum(), 7n);
  let [added] = await probe.queryFilter(probe.filters.Added(dave)); assert.equal(added.args.amount, 7n);
  const called = await other.getTransactionReceipt(added.transactionHash); assert.equal(called.status, 1); assert.equal(called.logs.length, 1); assert.equal((await p.getTransaction(called.hash)).data, '0x' + add);
  await (await probe.add(1)).wait(); assert.equal(await probe.sum(), 8n);
  said = merge(closed.target, `B ${closed.target} 0`); say(said); assert.match(said, /one chain refused it/); assert.equal(await closed.sum(), 0n); say('merges call contracts that opted in');
  // a program of two users on both chains
  say(cli('merge', '--dir', NET, '--payer', 'dave', 'swap B 10 for 1 dave', 'move A 1 dave dave'));
  process.exit(0);
})().catch(e => { console.error('FAILED', e); process.exit(1); });
