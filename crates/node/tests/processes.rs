//! Runs the demos: eight processes over authenticated TCP, with SIGKILL and restarts.
use std::process::Command;

fn play(demo: &str, port: &str, more: &[&str]) {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(demo.to_string() + port);
    let _ = std::fs::remove_dir_all(&dir);
    let output = Command::new(env!("CARGO_BIN_EXE_chimera-node"))
        .args([demo, "--port", port, "--dir"])
        .arg(&dir)
        .args(more)
        .output()
        .unwrap();
    let text = [output.stdout, output.stderr].concat();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&text));
}

#[test]
fn separate_processes_merge_and_recover() {
    play("demo", "19400", &[]);
}

#[test]
fn separate_processes_liquidate_a_loan() {
    play("liquidation", "19500", &[]);
}

#[test]
fn separate_processes_liquidate_a_loan_with_an_evm() {
    play("liquidation", "19600", &["--evm"]);
}

#[test]
fn separate_processes_merge_with_half_of_the_validators_shared() {
    play("halves", "19700", &[]);
}
