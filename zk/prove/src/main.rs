//! Runs or proves sample merges with the program in `../merge`, see `../README.md`.
use sp1_sdk::{
    Elf, ProvingKey as _, SP1Stdin,
    blocking::{ProveRequest as _, Prover as _, ProverClient},
};
use std::{fs, path::Path, time::Instant};

fn stdin(input: &[u8]) -> SP1Stdin {
    let mut stdin = SP1Stdin::new();
    stdin.write_vec(input.to_vec());
    stdin
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [command, program, dir, names @ ..] = &args[..] else {
        panic!("usage: run|prove PROGRAM DIR SAMPLE...");
    };
    assert!(!names.is_empty(), "name a sample");
    let program = Elf::from(fs::read(program).expect("the program"));
    let samples = names.iter().map(|name| {
        let read = |file: String| fs::read(Path::new(dir).join(file)).expect("the sample");
        (name, read(name.clone()), read(format!("{name}.out")))
    });
    match command.as_str() {
        "run" => {
            let client = ProverClient::builder().light().build();
            for (name, input, expected) in samples {
                let (output, report) =
                    client.execute(program.clone(), stdin(&input)).run().expect("runs");
                assert_eq!(report.exit_code, 0, "{name} fails");
                assert_eq!(output.to_vec(), expected, "{name} has another result");
                // Without its last byte, it has no result.
                let cut = client.execute(program.clone(), stdin(&input[..input.len() - 1])).run();
                assert!(cut.is_err() || cut.is_ok_and(|(_, report)| report.exit_code != 0));
                println!("{name}: {} cycles", report.total_instruction_count());
            }
        }
        "prove" => {
            let client = ProverClient::builder().cpu().build();
            let key = client.setup(program).expect("a valid program");
            for (name, input, expected) in samples {
                let start = Instant::now();
                let proof = client.prove(&key, stdin(&input)).compressed().run().expect("proves");
                let took = start.elapsed().as_secs();
                client.verify(&proof, key.verifying_key(), None).expect("a valid proof");
                assert_eq!(proof.public_values.to_vec(), expected, "{name} has another result");
                println!("{name}: proved in {took} s, and verified");
            }
        }
        _ => panic!("run or prove"),
    }
}
