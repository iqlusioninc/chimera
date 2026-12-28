# Proofs of merges

[`merge`](merge/src/main.rs) is a program for the [SP1](https://docs.succinct.xyz) zkVM that runs a merge. [`prove`](prove/src/main.rs) runs or proves it on some samples. What
the proof says, and how long it takes, is in [docs/rollups.md](../docs/rollups.md#proving-a-merge).

Both are outside of the main workspace. They need `cargo-prove` 6.10.0, the matching `succinct` Rust toolchain, and `protoc`:

```sh
mkdir -p /tmp/samples
CHIMERA_ZK_DIR=/tmp/samples cargo test -p chimera-merge --lib a_zkvm_gets_the_same_result
(cd zk/merge && cargo prove build --locked)
cd zk/prove
PROGRAM=../merge/target/elf-compilation/riscv64im-succinct-zkvm-elf/release/chimera-zk-merge
cargo run --release --locked -- run $PROGRAM /tmp/samples pay-1 pay-8 pay-32 call-1
cargo run --release --locked -- prove $PROGRAM /tmp/samples pay-1
```

`run` compares the results with those of the validators, and takes seconds. CI does that. `prove` also makes a proof and checks it. That takes minutes and about 20 GB of memory.
