#!/usr/bin/env bash
# Starts a network whose chain B takes transactions from wallets, and uses it with ethers and viem.
# Takes the path of chimera-node, after "npm ci --ignore-scripts" in this directory. With "both" after the first port, chain A has
# an EVM, too, and a contract there trades with one on chain B.
# Counter.json is from Counter.sol, by "solc --optimize --combined-json abi,bin".
set -euo pipefail
export BIN=$(realpath "$1") PORT=${2:-21000}
cd "$(dirname "$0")"
EVMS=B TEST=test.js
if [ "${3:-}" = both ]; then EVMS=A,B TEST=across.js; fi
NET=$(mktemp -d)/net
export NET
# Not a secret, and only used here.
KEY=0x$(printf '11%.0s' {1..32})
export KEY
"$BIN" init --dir "$NET" --port "$PORT" --evm "$EVMS" --wallet 0x19E7E376E7C213B7E7e7e46cc70A5dD086DAff2A
# Without its own EVM, chain A gets a pool, and contracts on chain B can merge without anybody who pays on chain A.
[ "$EVMS" = A,B ] || node -e '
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
export URL_A=http://127.0.0.1:$((PORT + 1))/rpc/A URL=http://127.0.0.1:$((PORT + 3))/rpc/B OTHER=http://127.0.0.1:$((PORT + 9))/rpc/B
# Wallets need a first block. Without an EVM, chain A has none for them.
[ "$EVMS" = A,B ] && first=("$URL_A" "$URL") || first=("$URL")
for url in "${first[@]}"; do
  for _ in {1..60}; do
    curl -sf --noproxy '*' -H 'content-type: application/json' \
      -d '{"jsonrpc":"2.0","id":1,"method":"eth_blockNumber","params":[]}' "$url" | grep -q '"0x[1-9]' && break
    sleep 1
  done
done
timeout 200 node "$TEST" || { tail -n 5 "$NET"/log-*; exit 1; }
