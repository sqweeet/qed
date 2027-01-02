// The GPU package lives outside the compiler. Its public QED API can be
// verified on every platform, including machines without a Metal SDK.
use qed::prover::VerifyMode;
use std::path::Path;
use std::process::Command;

#[test]
fn gpu_examples_and_tests_verify_in_strict_mode() {
    for (path, main) in [
        ("examples/gpu/compute.qed", true),
        ("examples/gpu/main.qed", true),
        ("examples/gpu/binary.qed", true),
        ("examples/evolution/main.qed", true),
        ("examples/liquid_glass/main.qed", true),
        ("examples/terminal/main.qed", true),
        ("packages/gpu/tests.qed", false),
    ] {
        let report = qed::verify_file(Path::new(path), VerifyMode::Strict, main)
            .unwrap_or_else(|e| panic!("{path}: {e}"));
        assert_eq!(report.runtime_count(), 0);
    }
}

#[test]
fn evolution_model_runs_without_metal() {
    run_portable_tests("evolution");
}

#[test]
fn terminal_core_runs_without_metal() {
    run_portable_tests("terminal");
}

fn run_portable_tests(name: &'static str) {
    // The debug compiler exhausts the Windows CLI's main-thread stack on
    // these programs. Give compilation its own stack and run the native tests
    // with the ordinary host defaults.
    let tests = std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            let bin = std::env::temp_dir().join(format!(
                "qed_{name}_{}{}",
                std::process::id(),
                std::env::consts::EXE_SUFFIX
            ));
            let opts = qed::BuildOptions {
                verify_mode: Some(VerifyMode::Strict),
                test_mode: true,
                link_flags: vec!["-lm".to_string()],
                ..Default::default()
            };
            let source = format!("tests/{name}.qed");
            qed::compile_to_binary(Path::new(&source), &bin, &opts)
                .unwrap_or_else(|e| panic!("{name} test compilation failed: {e}"));
            let result = Command::new(&bin).output();
            let _ = std::fs::remove_file(&bin);
            result.expect("could not run compiled tests")
        })
        .expect("could not start compiler thread")
        .join()
        .unwrap();
    assert!(
        tests.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&tests.stdout),
        String::from_utf8_lossy(&tests.stderr)
    );
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn gpu_package_links_and_runs_without_a_window() {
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

    for file in [
        "packages/gpu/tests.qed",
        "examples/gpu/binary.qed",
        "examples/evolution/main.qed",
        "examples/liquid_glass/main.qed",
    ] {
        let tests = run("test", file);
        assert!(
            tests.status.success(),
            "{file}\n{}\n{}",
            String::from_utf8_lossy(&tests.stdout),
            String::from_utf8_lossy(&tests.stderr)
        );
    }

    // Shell, parser, glyphs and shader together, down to the final pixels.
    let image = std::env::temp_dir().join(format!("qed_terminal_{}.ppm", std::process::id()));
    let shot = Command::new(env!("CARGO_BIN_EXE_qedc"))
        .args(["run", "examples/terminal/main.qed", "--strict", "--", "--shot"])
        .arg(&image)
        .env("HOME", std::env::temp_dir()) // keep the developer's own theme out
        .env_remove("XDG_CONFIG_HOME")
        .arg("printf '\\033[48;2;255;0;0m    \\033[0m \\342\\226\\210 ok'")
        .output()
        .expect("could not run qedc");
    assert!(
        shot.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&shot.stdout),
        String::from_utf8_lossy(&shot.stderr)
    );
    let pixels = std::fs::read(&image).expect("terminal image");
    let _ = std::fs::remove_file(&image);
    let start = pixels.iter().position(|&b| b == b'\n').unwrap() + 1;
    let count = |rgb: [u8; 3]| pixels[start..].chunks_exact(3).filter(|p| *p == rgb).count();
    let cell = count([255, 0, 0]) / 4;
    assert!(cell > 100, "red background cells");
    assert!(count([0xD6, 0xD9, 0xE0]) >= cell, "full block in the text color");
    let header = String::from_utf8_lossy(&pixels[..start]);
    let width: usize = header.split(' ').nth(1).unwrap().parse().unwrap();
    let red = pixels[start..].chunks_exact(3).position(|p| p == [255, 0, 0]).unwrap();
    assert_eq!((red % width, red / width), (4, 4), "2 points of padding at 2x");
}
