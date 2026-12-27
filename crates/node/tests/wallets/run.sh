#!/usr/bin/env bash
# Starts a network whose chain B takes transactions from wallets, and uses it with ethers and viem.
# Takes the path of chimera-node, after "npm ci --ignore-scripts" in this directory.
# Counter.json is from Counter.sol, by "solc --optimize --combined-json abi,bin".
set -euo pipefail
export BIN=$(realpath "$1") PORT=${2:-21000}
cd "$(dirname "$0")"
NET=$(mktemp -d)/net
export NET
# Not a secret, and only used here.
KEY=0x$(printf '11%.0s' {1..32})
export KEY
"$BIN" init --dir "$NET" --port "$PORT" --evm B --wallet 0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A
# Chain A gets a pool, too, and contracts on chain B can merge without anybody who pays on chain A.
node -e '
  const file = process.env.NET + "/network.json", fs = require("fs");
  const network = JSON.parse(fs.readFileSync(file));
  Object.assign(network.markets.A, { min_bid: 0, reserves: [1000000, 844000] });
  fs.writeFileSync(file, JSON.stringify(network, null, 2));
'
pids=()
trap 'kill "${pids[@]}"; wait || true; rm -rf "$(dirname "$NET")"' EXIT
for i in {0..7}; do
  "$BIN" run --dir "$NET" --index "$i" 2> "$NET/log-$i" &
  pids+=($!)
done
# Two validators of chain B.
export URL=http://127.0.0.1:$((PORT + 3))/rpc/B OTHER=http://127.0.0.1:$((PORT + 9))/rpc/B
for _ in {1..60}; do
  curl -sf --noproxy '*' -H 'content-type: application/json' \
    -d '{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}' "$URL" | grep -q '"0x[1-9]' && break
  sleep 1
done
timeout 200 node test.js || { tail -n 5 "$NET"/log-*; exit 1; }
