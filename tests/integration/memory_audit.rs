//! Ownership and borrowing: the programs of the memory audit.
//!
//! Every program here read freed memory, freed something twice, leaked, or was
//! rejected without a reason. Programs that must run are checked with freed
//! memory overwritten by the allocator, and for leaks where the system can
//! count them.

use super::{temp_test_dir, TestDir};
use qed::prover::VerifyMode;
use qed::BuildOptions;
use std::fs;
use std::path::Path;
use std::process::Command;

#[path = "memory_audit/aliasing.rs"]
mod aliasing;
#[path = "memory_audit/arenas.rs"]
mod arenas;
#[path = "memory_audit/borrows.rs"]
mod borrows;
#[path = "memory_audit/calls.rs"]
mod calls;
#[path = "memory_audit/control_flow.rs"]
mod control_flow;
#[path = "memory_audit/elements.rs"]
mod elements;
#[path = "memory_audit/evaluation.rs"]
mod evaluation;
#[path = "memory_audit/moves.rs"]
mod moves;
#[path = "memory_audit/parts.rs"]
mod parts;
#[path = "memory_audit/plain_fields.rs"]
mod plain_fields;
#[path = "memory_audit/queues.rs"]
mod queues;
#[path = "memory_audit/spots.rs"]
mod spots;
#[path = "memory_audit/structures.rs"]
mod structures;
#[path = "memory_audit/value_exprs.rs"]
mod value_exprs;
#[path = "memory_audit/values.rs"]
mod values;

/// Compiles and runs a program, checks its output, and that it frees all of
/// its memory exactly once.
fn runs(name: &str, source: &str, expected: &str) {
    for optimize in [true, false] {
        let mut opts = BuildOptions::default();
        opts.opt.enabled = optimize;
        runs_with(name, source, expected, opts);
    }
}

fn runs_with(name: &str, source: &str, expected: &str, opts: BuildOptions) {
    let dir = TestDir(temp_test_dir(&format!("audit_{name}")));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let bin = super::bin_path(&dir.0, "app");
    qed::compile_to_binary(&entry, &bin, &opts).unwrap_or_else(|e| panic!("{name} must compile:\n{e}"));

    // A freed block is filled with 0x55, so reading it changes the output.
    let output = Command::new(&bin).env("MallocScribble", "1").output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{name}: {}\n{text}{errors}", output.status);
    assert_eq!(text, expected, "{name}");
    no_leaks(name, &bin);
}

fn no_leaks(name: &str, bin: &Path) {
    let leaks = Path::new("/usr/bin/leaks");
    if !cfg!(target_os = "macos") || !leaks.is_file() {
        return;
    }
    let output = Command::new(leaks).args(["-quiet", "-atExit", "--"]).arg(bin).output().unwrap();
    let report = String::from_utf8_lossy(&output.stdout);
    if report.contains("leaks for") {
        assert!(report.contains(" 0 leaks for 0 total leaked bytes"), "{name}:\n{report}");
    }
}

/// The program must be rejected with this code and with a message that has
/// all of `parts`, and the error must come with a hint.
fn rejected(name: &str, source: &str, code: &str, parts: &[&str]) {
    let dir = TestDir(temp_test_dir(&format!("audit_{name}")));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let error = match qed::verify_file(&entry, VerifyMode::Hybrid, true) {
        Ok(_) => panic!("{name} must be rejected"),
        Err(error) => error,
    };
    let text = error.to_string();
    assert_eq!(error.code, code, "{name}:\n{text}");
    for part in parts {
        assert!(text.contains(part), "{name}: no {part:?} in\n{text}");
    }
    assert!(error.hint.is_some(), "{name}: no hint in\n{text}");
}
