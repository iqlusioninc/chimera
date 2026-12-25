#!/bin/sh
# Builds the proofs and fails if any result is unfinished or rests on a non-standard axiom.
set -eu
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build --wfail > "$log" 2>&1 || { cat "$log"; exit 1; }
cat "$log"
expected=$(cat HPaxos.lean Merge.lean | grep -c '^#print axioms')
standard="does not depend on any axioms|depends on axioms: \[propext, Classical.choice, Quot.sound\]"
found=$(grep -cE "$standard" "$log" || true)
if [ "$found" -ne "$expected" ]; then
    echo "only $found of $expected results rest on the standard axioms alone" >&2
    exit 1
fi
