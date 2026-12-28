//! Runs a merge in SP1. See `Effect` in `chimera-merge` for what the proof says.
#![no_main]
use chimera_merge::joint::Effect;
use commonware_codec::Encode as _;

sp1_zkvm::entrypoint!(main);

fn main() {
    let effect = Effect::prove(&sp1_zkvm::io::read_vec()).expect("malformed");
    sp1_zkvm::io::commit_slice(&effect.encode());
}
