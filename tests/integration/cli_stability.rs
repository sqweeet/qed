use super::*;
use std::process::Stdio;

fn cli(dir: &TestDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_qedc"));
    cmd.current_dir(&dir.0);
    cmd
}

fn expect_json_error(result: std::process::Output, code: &str) {
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let output = String::from_utf8(result.stdout).unwrap();
    assert!(output.starts_with("{\"ok\":false,"), "{output}");
    assert!(output.contains(&format!("\"code\":\"{code}\"")), "{output}");
    assert!(result.stderr.is_empty(), "{:?}", result.stderr);
}

#[test]
fn version_flags_print_only_the_package_version() {
    let dir = TestDir(temp_test_dir("cli_version"));
    let expected = format!("qedc {}\n", env!("CARGO_PKG_VERSION"));
    for flag in ["--version", "-V"] {
        let output = cli(&dir).arg(flag).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{flag}");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
}

#[test]
fn command_line_errors_obey_json_and_never_panic() {
    let dir = TestDir(temp_test_dir("bad_cli"));
    for args in [
        vec!["verify", "--json"],
        vec!["verify", "--unexpected", "--json"],
        vec!["build", "--json", "-o"],
        vec!["asm", "--json", "--target", "bad cpu"],
        vec!["test", "--json", "--safe-seed", "-1"],
    ] {
        expect_json_error(cli(&dir).args(args).output().unwrap(), "E0001");
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let bad = std::ffi::OsStr::from_bytes(b"test\xff.qed");
        let output = cli(&dir).args(["verify", "--json"]).arg(bad).output().unwrap();
        expect_json_error(output, "E0001");
    }
    let output = cli(&dir).args(["verify", "gone.qed", "--json"]).output().unwrap();
    expect_json_error(output, "E0250");
}

#[test]
fn closed_output_pipe_is_not_a_compiler_failure() {
    let dir = TestDir(temp_test_dir("cli_pipe"));
    let mut child = cli(&dir)
        .arg("spec")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn deeply_nested_manifest_stops_at_the_offending_line() {
    let dir = TestDir(temp_test_dir("toml_depth"));
    let path = dir.0.join("qed.toml");
    for (open, close) in [("[", "]"), ("{ key = ", "}")] {
        let body = format!("{}1{}", open.repeat(1024), close.repeat(1024));
        fs::write(&path, format!("[build]\nlibs = {body}\n")).unwrap();
        let result = cli(&dir).args(["verify", "--json"]).output().unwrap();
        assert!(String::from_utf8_lossy(&result.stdout).contains("line 2"));
        expect_json_error(result, "E0260");
    }
}

#[test]
fn build_rejects_overlapping_inputs_and_outputs() {
    let dir = TestDir(temp_test_dir("output_paths"));
    let inputs = [
        ("main.qed", "import helper; fn main() -> int { return helper.answer(); }"),
        ("helper.qed", "fn answer() -> int { return 0; }"),
        ("helper.c", "int helper(void) {return 0;}"),
        ("qed.toml", "[package]\nname = \"test\"\nentry = \"main.qed\"\n"),
    ];
    for (name, contents) in inputs {
        fs::write(dir.0.join(name), contents).unwrap();
    }
    let aliases = ["./main.qed", "helper.qed", "helper.c", "qed.toml"];
    #[cfg(unix)]
    let aliases = {
        std::os::unix::fs::symlink("helper.qed", dir.0.join("alias")).unwrap();
        fs::hard_link(dir.0.join("main.qed"), dir.0.join("hardlink")).unwrap();
        aliases.into_iter().chain(["alias", "hardlink"])
    };
    for name in aliases {
        for flag in ["-o", "--emit-asm"] {
            let result = cli(&dir)
                .args(["build", "main.qed", "helper.c", "--json", flag, name])
                .output().unwrap();
            assert!(!result.status.success(), "accepted {flag} {name}");
            expect_json_error(result, "E0500");
            for (input, contents) in inputs {
                assert_eq!(fs::read_to_string(dir.0.join(input)).unwrap(), contents);
            }
        }
    }
    for alias in ["./both.s", "both.s"] {
        let result = cli(&dir)
            .args(["build", "--json", "-o", "both.s", "--emit-asm", alias])
            .output().unwrap();
        assert!(!result.status.success(), "accepted -o both.s --emit-asm {alias}");
        expect_json_error(result, "E0500");
    }
    #[cfg(windows)]
    expect_json_error(cli(&dir)
        .args(["build", "--json", "-o", "both.s", "--emit-asm", "BOTH.S"])
        .output().unwrap(), "E0500");
    assert!(!dir.0.join("both.s").exists());
}

#[test]
fn failed_rebuild_preserves_previous_executable_and_cleans_temporary_files() {
    let dir = TestDir(temp_test_dir("rebuild"));
    let entry = dir.0.join("main.qed");
    let bin = bin_path(&dir.0, "program");
    let asm = dir.0.join("program.s");
    let opts = BuildOptions { keep_asm_path: Some(asm.clone()), ..Default::default() };
    fs::write(&entry, "fn main() -> int { return 42; }").unwrap();
    qed::compile_to_binary(&entry, &bin, &opts).unwrap();
    let contents = fs::read(&bin).unwrap();
    assert!(asm.is_file());
    fs::write(&entry, "extern fn nonexistent_qed_fn() -> int; fn main() -> int { return nonexistent_qed_fn(); }").unwrap();
    let err = qed::compile_to_binary(&entry, &bin, &opts).unwrap_err();
    assert_eq!(err.code, "E0502");
    assert_eq!(fs::read(&bin).unwrap(), contents);
    assert_eq!(Command::new(&bin).status().unwrap().code(), Some(42));
    fs::write(&entry, "fn main() -> int { return 17; }").unwrap();
    qed::compile_to_binary(&entry, &bin, &opts).unwrap();
    assert_eq!(Command::new(&bin).status().unwrap().code(), Some(17));
    for e in fs::read_dir(&dir.0).unwrap() {
        assert!(!e.unwrap().file_name().to_string_lossy().starts_with(".qed_"));
    }
}

#[cfg(unix)]
#[test]
fn symlinked_compiler_finds_std_next_to_its_real_executable() {
    let dir = TestDir(temp_test_dir("installed_std"));
    let release = dir.0.join("releases/qed test");
    let bin = dir.0.join("bin");
    fs::create_dir_all(release.join("std")).unwrap();
    fs::create_dir(&bin).unwrap();
    fs::copy(env!("CARGO_BIN_EXE_qedc"), release.join("qedc")).unwrap();
    std::os::unix::fs::symlink("../releases/qed test/qedc", bin.join("qedc")).unwrap();

    // A module absent from the source tree keeps the build-time fallback
    // from masking a broken installation.
    fs::write(release.join("std/installed_probe.qed"), "fn answer() -> int { return 42; }").unwrap();
    fs::write(
        dir.0.join("main.qed"),
        "import std.installed_probe as probe; fn main() { println(probe.answer()); }",
    ).unwrap();
    let mut run = Command::new(bin.join("qedc"));
    let run = run.current_dir(&dir.0).env_remove("QED_STD_PATH").args(["run", "main.qed", "--strict"]);
    // A test that starts a program right now may still have the copy open.
    let output = loop {
        match run.output() {
            Err(error) if error.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            output => break output.unwrap(),
        }
    };
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"42\n");
}

#[test]
fn run_tells_that_a_program_crashed() {
    let dir = TestDir(temp_test_dir("cli_fault"));
    let source = "struct N { v: int; }\nfn main() { let a = make *N[2]; println(a[0].v); }\n";
    fs::write(dir.0.join("main.qed"), source).unwrap();
    let output = cli(&dir).args(["run", "main.qed"]).output().unwrap();
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(text.contains("the program was stopped by a memory fault"), "{output:?}");
    #[cfg(unix)]
    assert!(matches!(output.status.code(), Some(138 | 139)), "{output:?}");
}
