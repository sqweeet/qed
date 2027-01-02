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
use std::path::PathBuf;
use std::process::Command;

#[path = "memory_audit/aliasing.rs"]
mod aliasing;
#[path = "memory_audit/arenas.rs"]
mod arenas;
#[path = "memory_audit/behind.rs"]
mod behind;
#[path = "memory_audit/borrows.rs"]
mod borrows;
#[path = "memory_audit/calls.rs"]
mod calls;
#[path = "memory_audit/chains_cut.rs"]
mod chains_cut;
#[path = "memory_audit/chains_front.rs"]
mod chains_front;
#[path = "memory_audit/chains_gone.rs"]
mod chains_gone;
#[path = "memory_audit/chains_holder.rs"]
mod chains_holder;
#[path = "memory_audit/clashes.rs"]
mod clashes;
#[path = "memory_audit/closure_stores.rs"]
mod closure_stores;
#[path = "memory_audit/control_flow.rs"]
mod control_flow;
#[path = "memory_audit/cursors.rs"]
mod cursors;
#[path = "memory_audit/early_owners.rs"]
mod early_owners;
#[path = "memory_audit/kept.rs"]
mod kept;
#[path = "memory_audit/elements.rs"]
mod elements;
#[path = "memory_audit/evaluation.rs"]
mod evaluation;
#[path = "memory_audit/inline.rs"]
mod inline;
#[path = "memory_audit/moved_borrows.rs"]
mod moved_borrows;
#[path = "memory_audit/moves.rs"]
mod moves;
#[path = "memory_audit/objects.rs"]
mod objects;
#[path = "memory_audit/own_fields.rs"]
mod own_fields;
#[path = "memory_audit/own_plain.rs"]
mod own_plain;
#[path = "memory_audit/parts.rs"]
mod parts;
#[path = "memory_audit/payloads.rs"]
mod payloads;
#[path = "memory_audit/plain_fields.rs"]
mod plain_fields;
#[path = "memory_audit/queues.rs"]
mod queues;
#[path = "memory_audit/shared_targets.rs"]
mod shared_targets;
#[path = "memory_audit/sibling_parts.rs"]
mod sibling_parts;
#[path = "memory_audit/spots.rs"]
mod spots;
#[path = "memory_audit/structures.rs"]
mod structures;
#[path = "memory_audit/taken_parts.rs"]
mod taken_parts;
#[path = "memory_audit/travels.rs"]
mod travels;
#[path = "memory_audit/unchecked_frees.rs"]
mod unchecked_frees;
#[path = "memory_audit/value_exprs.rs"]
mod value_exprs;
#[path = "memory_audit/values.rs"]
mod values;

/// Compiles and runs a program, checks its output, and that it frees all of
/// its memory exactly once.
pub(super) fn runs(name: &str, source: &str, expected: &str) {
    for optimize in [true, false] {
        let mut opts = BuildOptions::default();
        opts.opt.enabled = optimize;
        runs_with(name, source, expected, opts);
    }
}

/// The same in every code generation mode.
pub(super) fn runs_everywhere(name: &str, source: &str, expected: &str) {
    for (_, opts) in super::backend_audit::modes() {
        runs_with(name, source, expected, opts);
    }
}

/// For programs with objects that nobody owns, which stay allocated.
pub(super) fn runs_unowned(name: &str, source: &str, expected: &str) {
    for optimize in [true, false] {
        let mut opts = BuildOptions::default();
        opts.opt.enabled = optimize;
        prints(name, source, expected, opts);
    }
}

pub(super) fn runs_with(name: &str, source: &str, expected: &str, opts: BuildOptions) {
    let (_dir, bin) = prints(name, source, expected, opts);
    super::leaks::assert_no_leaks(name, &bin);
}

fn prints(name: &str, source: &str, expected: &str, opts: BuildOptions) -> (TestDir, PathBuf) {
    let dir = TestDir(temp_test_dir(&format!("audit_{name}")));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let bin = super::bin_path(&dir.0, "app");
    qed::compile_to_binary(&entry, &bin, &opts).unwrap_or_else(|e| panic!("{name} must compile:\n{e}"));

    // A freed block is overwritten, so reading it changes the output.
    let output = Command::new(&bin).env("MallocScribble", "1").env("MALLOC_PERTURB_", "170").output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{name}: {}\n{text}{errors}", output.status);
    assert_eq!(text, expected, "{name}");
    (dir, bin)
}

/// The program must be rejected with this code and with a message that has
/// all of `parts`, and the error must come with a hint.
pub(super) fn rejected(name: &str, source: &str, code: &str, parts: &[&str]) {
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
