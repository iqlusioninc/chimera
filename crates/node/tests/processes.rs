//! Runs the demo: eight processes over authenticated TCP, with SIGKILL and restarts.
use std::process::Command;

#[test]
fn separate_processes_merge_and_recover() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("processes");
    let _ = std::fs::remove_dir_all(&dir);
    let output = Command::new(env!("CARGO_BIN_EXE_chimera-node"))
        .args(["demo", "--port", "19400", "--dir"])
        .arg(&dir)
        .output()
        .unwrap();
    let text = [output.stdout, output.stderr].concat();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&text));
}
