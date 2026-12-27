#!/bin/sh
# Compiles Market.sol with solc 0.9.0, or the one in $SOLC. Fails with `check` if Market.hex is out of date.
set -eu
cd "$(dirname "$0")"
"${SOLC:-solc}" --optimize --evm-version prague --metadata-hash none --no-cbor-metadata \
    --bin-runtime Market.sol 2>/dev/null | grep -E '^[0-9a-f]+$' > Market.new
trap 'rm -f Market.new' EXIT
if [ "${1:-}" = check ]; then cmp Market.new Market.hex; else cp Market.new Market.hex; fi
