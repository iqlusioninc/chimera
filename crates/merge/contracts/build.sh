#!/bin/sh
# Compiles the contracts with solc 0.9.0, or the one in $SOLC. Fails with `check` if a .hex is out of date.
set -eu
cd "$(dirname "$0")"
trap 'rm -f new' EXIT
# The example is for tests, which have to create it.
for name in Market System Buyer; do
    kind=--bin-runtime
    [ $name != Buyer ] || kind=--bin
    "${SOLC:-solc}" --optimize --evm-version prague --metadata-hash none --no-cbor-metadata \
        $kind $name.sol 2>/dev/null \
        | awk -v name="$name.sol:$name " 'index($0, name) { found = 1 } found && /^[0-9a-f]+$/ { print; exit }' > new
    test -s new
    if [ "${1:-}" = check ]; then cmp new $name.hex; else cp new $name.hex; fi
done
