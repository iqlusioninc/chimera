#!/bin/sh
# Builds the proofs and fails if any result is unfinished or rests on a non-standard axiom.
set -eu
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build --wfail > "$log" 2>&1 || { cat "$log"; exit 1; }
cat "$log"
expected=$(cat HPaxos.lean Merge.lean Exit.lean Rollup.lean Restart.lean Progress.lean | grep -c '^#print axioms')
axiom="(propext|Classical\.choice|Quot\.sound)"
standard="does not depend on any axioms$|depends on axioms: \[$axiom(, $axiom)*\]$"
found=$(grep -cE "$standard" "$log" || true)
if [ "$found" -ne "$expected" ]; then
    echo "only $found of $expected results rest on the standard axioms alone" >&2
    exit 1
fi
