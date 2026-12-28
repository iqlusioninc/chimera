#!/bin/sh
# Records what the Rust code does on random inputs, and fails unless the Lean model does the same.
set -eu
cd "$(dirname "$0")"
traces=$(mktemp -d)
trap 'rm -rf "$traces"' EXIT
(cd .. && CHIMERA_TRACE_DIR="$traces" cargo test --quiet --locked \
    -p chimera-hpaxos -p chimera-merge --lib trace)
lake build --wfail conform
lake exe conform "$traces/voting" "$traces/acceptors" "$traces/merges" "$traces/exits" \
    "$traces/rollups"
