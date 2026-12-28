// A contract on chain A sells in a pool on chain B that the chains have no rules for, see run.sh.
const { ethers } = require('ethers');
const { execFileSync } = require('child_process'); const fs = require('fs'); const assert = require('assert');
const NET = process.env.NET; const t0 = Date.now(); const say = (...x) => console.log(((Date.now()-t0)/1000).toFixed(1)+'s', ...x);
const cli = (command, ...a) => execFileSync(process.env.BIN, [command, '--dir', NET, ...a]).toString().trim();
const at = (name) => ethers.hexlify(ethers.toUtf8Bytes(name));
const hex = (name) => '0x' + fs.readFileSync(`../../../merge/contracts/${name}.hex`).toString().trim();
(async () => {
  const [a, b] = [process.env.URL_A, process.env.URL].map(url => new ethers.JsonRpcProvider(url, undefined, { pollingInterval: 300, cacheTimeout: -1 }));
  const [wa, wb] = [a, b].map(p => new ethers.Wallet(process.env.KEY, p));
  // Dave pays for the merges.
  const dave = '0x' + cli('address', 'dave').replace('0x', '');
  for (const w of [wa, wb]) await (await w.sendTransaction({ to: dave, value: 10n ** 9n })).wait();
  await (await wb.sendTransaction({ to: wb.address, value: 0n })).wait(); // Else both contracts would get the same address.
  const M = at('chimera-merge-market');
  const vf = new ethers.ContractFactory(['constructor(uint256) payable', 'function ask(bytes) payable returns (bytes32)', 'function sold(uint256)', 'function earned() view returns (uint256)', 'event Sale(uint256 amount)'], hex('Vault'), wa);
  const pf = new ethers.ContractFactory(['constructor(address) payable', 'function sell(uint256,uint256) returns (uint256)', 'function tokens() view returns (uint128)', 'event Sold(address indexed seller, uint256 amount, uint256 paid)'], hex('Pool'), wb);
  const vault = await vf.deploy(900, { value: 3000n }); const pool = await pf.deploy(M, { value: 1000000n });
  await vault.waitForDeployment(); await pool.waitForDeployment(); say('created', vault.target, 'and', pool.target);
  const token = new ethers.Interface(['function approve(address,uint256)']);
  // The vault's account on chain B, as the contracts compute it.
  const guest = ethers.getAddress(ethers.dataSlice(ethers.sha256(ethers.concat([at('chimera-guest'), '0x00', ethers.zeroPadValue(vault.target, 32)])), 12));
  const abroad = vault.target + '@A';
  const sale = (amount) => [
    `cross A ${amount} to B ${vault.target} ${abroad}`,
    `call B market 0 auto ${token.encodeFunctionData('approve', [pool.target, amount])} ${abroad}`,
    `call B ${pool.target} 0 auto ${pool.interface.getFunction('sell').selector}{1}${'1'.padStart(64, '0')} ${abroad}`,
    `cross B {3} to A ${abroad} ${vault.target}`,
    `call A ${vault.target} 0 auto ${vault.interface.getFunction('sold').selector}{3} ${vault.target}`,
  ];
  const paid = 1000000n * 1000n / 1001000n;
  let said = cli('simulate', '--payer', 'dave', ...sale(1000)); say(said);
  assert.match(said, new RegExp(`Step 3: returns ${paid}, uses`)); assert.match(said, /It would take effect/);
  // What it says also works as a list.
  const uses = [...said.matchAll(/^Uses "(.*)"$/gm)].flatMap(m => ['--uses', m[1]]); assert.ok(uses.length > 6);
  assert.equal(cli('program', '--payer', 'dave', ...uses, ...sale(1000).map(x => x.replace('auto', '200000'))).split('\n').length, 2);
  // The vault wants more than this brings. Nobody pays for a program that would fail.
  assert.match(cli('simulate', '--payer', 'dave', ...sale(100)), /It would have no effect: step 5: the contract reverted/);
  assert.throws(() => cli('program', '--payer', 'dave', '--simulate', ...sale(100)), /step 5/);

  const s = new ethers.Contract(at('chimera-merge-system'), ['function fee(uint256) view returns (uint256)'], wa);
  let earned = 0n;
  for (const round of [1, 2]) {
    const [program, id] = cli('program', '--payer', 'dave', '--simulate', ...sale(1000)).split('\n');
    assert.throws(() => cli('sign', program), /accepted/, 'the vault did not agree yet');
    const r = await (await vault.ask(program, { value: await s.fee(0) })).wait(); assert.equal(r.logs[0].topics[1], id);
    say(cli('sign', program));
    const [sold] = await pool.queryFilter(pool.filters.Sold(guest), 0).then(x => x.slice(-1)); assert.equal(sold.args.amount, 1000n);
    earned += sold.args.paid; assert.equal(await vault.earned(), earned); assert.equal(await pool.tokens(), 1000000n + 1000n * BigInt(round));
    const sales = await vault.queryFilter(vault.filters.Sale(), 0); assert.equal(sales.length, round); assert.equal(sales[round - 1].args.amount, sold.args.paid);
    assert.equal(await a.getBalance(vault.target), 3000n - 1000n * BigInt(round)); assert.equal(await b.getBalance(guest), 0n);
    say('the vault sold 1000 A for', sold.args.paid, 'B');
  }
  process.exit(0);
})().catch(e => { console.error('FAILED', e); process.exit(1); });
