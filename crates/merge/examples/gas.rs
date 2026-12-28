//! Measures how long the EVM takes for the gas that the calls of one merged block can ask for, with code that
//! only uses its most expensive instructions: `cargo run --release -p chimera-merge --example gas`
use bytes::Bytes;
use chimera_merge::{
    calls::JOIN_GAS,
    evm::{Call, Evm, Rules},
    market::{Contracts, genesis},
    tx::UserId,
};
use std::{collections::BTreeMap, time::Instant};

/// Repeats this until the gas is used up, with this memory. Leaves nothing on the stack.
fn repeat(memory: &[u8], body: &str) -> Vec<u8> {
    let body = commonware_formatting::from_hex(body).expect("hex");
    // CODECOPY(0, start of the memory, its size)
    let mut code = vec![0x61, 0, 0, 0x61, 0, 0, 0x5f, 0x39, 0x5b];
    let start = code.len() - 1;
    code.extend(body);
    code.extend([0x60, start as u8, 0x56]);
    let (size, from) = ((memory.len() as u16).to_be_bytes(), (code.len() as u16).to_be_bytes());
    code[1..3].copy_from_slice(&size);
    code[4..6].copy_from_slice(&from);
    code.extend(memory);
    code
}

/// Calls a built-in contract with this input, again and again.
fn builtin(evm: &Evm, address: u8, input: &str) -> Vec<u8> {
    let input = commonware_formatting::from_hex(input).expect("hex");
    let call = format!("5f5f61{:04x}5f60{address:02x}5afa", input.len());
    // One that fails takes all gas at once, so that would measure nothing.
    let once = repeat(&input, &(call.clone() + "5f5260205ff3"));
    let (receipt, output) = evm.view(&run(once), 1, 1000).expect("valid");
    assert!(receipt.ran && output.last() == Some(&1), "contract {address} refuses the input");
    repeat(&input, &(call + "50"))
}

fn run(code: Vec<u8>) -> Call {
    let (from, data) = (UserId::wallet([7; 20]), Bytes::from(code));
    Call { from, to: None, value: 0, gas: JOIN_GAS, data, access: vec![] }
}

fn word(number: u64) -> String {
    format!("{number:064x}")
}

fn main() {
    let rules = Rules { gas_price: 0, chain_id: 1, wallets: false };
    let evm = Contracts { evm: Some(rules), ..Contracts::default() };
    let states = genesis(&[BTreeMap::new(), BTreeMap::new()], &[evm.clone(), evm]).expect("small");
    let evm = states[0].evm.as_ref().expect("has one");

    let most = "f".repeat(64);
    // A valid signature, from the tests of EIP-196 and others.
    let signature = [
        "18c547e4f7b0f325ad1e56f57e26c745b09a3e503d86e00e5255ff7f715d3d1c",
        &word(28),
        "73b1693892219d736caba55bdb67216e485557ea6b6af75f37096c9aa6a5a75f",
        "eeb940b1d03b21e36b0e47e79769f095fe2ab855bd91e3a38756b7d75a9c4549",
    ]
    .concat();
    // The generators of the curve alt_bn128, and then the same pair with the opposite sign.
    let g2 = "198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c2\
              1800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed\
              090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b\
              12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa";
    let minus = "30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd45";
    let pairs = [&word(1), &word(2), g2, &word(1), minus, g2].concat();
    // x^e mod m with numbers of 32, 256 and 1024 bytes.
    let modexp = |size: u64| {
        let number = "f".repeat(size as usize * 2 - 1) + "d";
        [word(size), word(size.min(32)), word(size), number.clone(), most.clone(), number].concat()
    };
    // The generators of BLS12-381.
    let bls1 = "0000000000000000000000000000000017f1d3a73197d7942695638c4fa9ac0f\
                c3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb\
                0000000000000000000000000000000008b3f481e3aaa0f1a09e30ed741d8ae4\
                fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1";
    let bls2 = "00000000000000000000000000000000024aa2b2f08f0a91260805272dc51051\
                c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8\
                0000000000000000000000000000000013e02b6052719f607dacd3a088274f65\
                596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e\
                000000000000000000000000000000000ce5d527727d6e118cc9cdc6da2e351a\
                adfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801\
                000000000000000000000000000000000606c4a02ea734cc32acd2b02bc28b99\
                cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be";
    let field = "0000000000000000000000000000000017f1d3a73197d7942695638c4fa9ac0f\
                 c3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb";
    let blake = ["0000ffff", &"5a".repeat(208), "01"].concat();

    let tests: Vec<(&str, Vec<u8>)> = vec![
        ("jumps", repeat(&[], "")),
        ("additions", repeat(&[], "5f5f0150")),
        ("divisions", repeat(&[], &format!("67{}7f{most}0450", "f".repeat(16)))),
        ("modular divisions", repeat(&[], &format!("67{}7f{most}0650", "f".repeat(16)))),
        ("modular products", repeat(&[], &format!("7f{}e7f{most}7f{most}0950", "f".repeat(63)))),
        ("powers", repeat(&[], &format!("7f{most}7f{most}0a50"))),
        ("hash of 32 bytes", repeat(&[], "60205f2050")),
        ("hash of 1 KB", repeat(&[], "6104005f2050")),
        ("hash of 32 KB", repeat(&[], "6180005f2050")),
        ("copies of 32 KB", repeat(&[], "6180005f60205e")),
        ("copies of code", repeat(&[], "6120005f5f39")),
        ("temporary storage", repeat(&[], "5a805d")),
        ("temporary reads", repeat(&[], "5a5c50")),
        ("storage", repeat(&[], "5a5450")),
        ("changes of storage", repeat(&[], "5a805a55")),
        ("other accounts", repeat(&[], "5a3150")),
        ("events", repeat(&[], "5f5fa0")),
        ("large events", repeat(&[], "6104005fa0")),
        ("calls", repeat(&[], "5f5f5f5f5f305afa50")),
        ("1 ecrecover", builtin(evm, 1, &signature)),
        ("2 sha256", builtin(evm, 2, &"5a".repeat(4096))),
        ("2 sha256, small", builtin(evm, 2, "")),
        ("3 ripemd160", builtin(evm, 3, &"5a".repeat(4096))),
        ("4 identity", builtin(evm, 4, &"5a".repeat(4096))),
        ("5 modexp, 32 bytes", builtin(evm, 5, &modexp(32))),
        ("5 modexp, 256 bytes", builtin(evm, 5, &modexp(256))),
        ("5 modexp, 1024 bytes", builtin(evm, 5, &modexp(1024))),
        ("6 bn128 addition", builtin(evm, 6, &[word(1), word(2), word(1), word(2)].concat())),
        ("7 bn128 product", builtin(evm, 7, &[&word(1), &word(2), most.as_str()].concat())),
        ("8 bn128 pairing", builtin(evm, 8, &pairs)),
        ("9 blake2", builtin(evm, 9, &blake)),
        ("11 bls addition", builtin(evm, 11, &[bls1, bls1].concat())),
        ("12 bls product", builtin(evm, 12, &[bls1, &most].concat())),
        ("12 bls 16 products", builtin(evm, 12, &[bls1, &most].concat().repeat(16))),
        ("13 bls addition 2", builtin(evm, 13, &[bls2, bls2].concat())),
        ("14 bls product 2", builtin(evm, 14, &[bls2, &most].concat())),
        ("14 bls 16 products 2", builtin(evm, 14, &[bls2, &most].concat().repeat(16))),
        ("15 bls pairing", builtin(evm, 15, &[bls1, bls2].concat())),
        ("16 bls map", builtin(evm, 16, field)),
        ("17 bls map 2", builtin(evm, 17, &[field, field].concat())),
    ];
    let mut slowest = (0.0, "");
    for (name, code) in tests {
        let call = run(code);
        let mut times: Vec<_> = (0..9)
            .map(|_| {
                let start = Instant::now();
                let (receipt, _) = evm.view(&call, 1, 1000).expect("valid");
                assert_eq!(receipt.gas, JOIN_GAS, "{name} has to run until it has no gas left");
                start.elapsed().as_secs_f64() * 1000.0
            })
            .collect();
        times.sort_by(f64::total_cmp);
        println!("{name:22} {:7.1} ms, at most {:7.1} ms", times[4], times[8]);
        if times[4] > slowest.0 {
            slowest = (times[4], name);
        }
    }
    println!("Slowest: {} with {:.1} ms for {JOIN_GAS} gas", slowest.1, slowest.0);
}
