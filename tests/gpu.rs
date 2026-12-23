// The GPU package lives outside the compiler. Its public QED API can be
// verified on every platform, including machines without a Metal SDK.
use qed::prover::VerifyMode;
use std::path::Path;

#[test]
fn gpu_examples_and_tests_verify_in_strict_mode() {
    for (path, main) in [
        ("examples/gpu/compute.qed", true),
        ("examples/gpu/main.qed", true),
        ("examples/gpu/binary.qed", true),
        ("packages/gpu/tests.qed", false),
    ] {
        let report = qed::verify_file(Path::new(path), VerifyMode::Strict, main)
            .unwrap_or_else(|e| panic!("{path}: {e}"));
        assert_eq!(report.runtime_count(), 0);
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn gpu_package_links_and_runs_without_a_window() {
    use std::process::Command;

    let run = |cmd: &str, file: &str| {
        Command::new(env!("CARGO_BIN_EXE_qedc"))
            .args([cmd, file, "--strict"])
            .output()
            .expect("could not run qedc")
    };
    // This also tests automatic framework and .m linkage from a path dependency.
    let compute = run("run", "examples/gpu/compute.qed");
    let stdout = String::from_utf8_lossy(&compute.stdout);
    if compute.status.code() == Some(1) && stdout.trim() == "no Metal device available" {
        eprintln!("No Metal device on this host, skipping hardware tests");
        return;
    }
    assert!(
        compute.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&compute.stderr)
    );
    assert_eq!(stdout.trim(), "1 4 9 16");

    for file in ["packages/gpu/tests.qed", "examples/gpu/binary.qed"] {
        let tests = run("test", file);
        assert!(
            tests.status.success(),
            "{file}\n{}\n{}",
            String::from_utf8_lossy(&tests.stdout),
            String::from_utf8_lossy(&tests.stderr)
        );
    }
}
