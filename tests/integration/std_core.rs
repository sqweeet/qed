//! The standard library as ordinary programs use it: text, containers,
//! sorting, streams, JSON and processes. Every program here is built with and
//! without the optimizer, in strict mode unless a test says otherwise.
use super::*;

#[path = "std_core/json.rs"]
mod json;
#[path = "std_core/maps.rs"]
mod maps;
#[path = "std_core/math.rs"]
mod math;
#[path = "std_core/sorting.rs"]
mod sorting;
#[path = "std_core/streams.rs"]
mod streams;
#[path = "std_core/strings.rs"]
mod strings;
#[path = "std_core/system.rs"]
mod system;
#[path = "std_core/text_building.rs"]
mod text_building;
#[path = "std_core/vectors.rs"]
mod vectors;

/// Builds `src` in strict mode, checks that both build modes print the same
/// text, runs the optimized program under `leaks` on macOS and returns stdout.
fn run_std(name: &str, src: &str) -> String {
    run_std_with(name, src, VerifyMode::Strict, &[], "")
}

/// The same for programs whose bounds are only known at run time.
fn run_std_checked(name: &str, src: &str) -> String {
    run_std_with(name, src, VerifyMode::Hybrid, &[], "")
}

fn run_std_with(name: &str, src: &str, mode: VerifyMode, args: &[&str], input: &str) -> String {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), src).unwrap();
    let plain = build_std(&dir.0, "plain", mode, false);
    let fast = build_std(&dir.0, "fast", mode, true);
    let expected = capture(&plain, args, input);
    let out = capture(&fast, args, input);
    assert_eq!(expected, out, "{name}: --no-opt and the optimizer disagree");
    assert_no_leaks(name, &fast, args, input);
    out
}

fn build_std(dir: &Path, bin: &str, mode: VerifyMode, optimize: bool) -> PathBuf {
    let bin = bin_path(dir, bin);
    let opt = OptConfig { enabled: optimize };
    let opts = BuildOptions { verify_mode: Some(mode), opt, ..Default::default() };
    qed::compile_to_binary(&dir.join("main.qed"), &bin, &opts)
        .unwrap_or_else(|e| panic!("compilation failed:\n{e}"));
    bin
}

fn feed(command: &mut Command, input: &str) -> std::process::Output {
    use std::process::Stdio;
    let mut child = command
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().expect("failed to run compiled binary");
    let mut stdin = child.stdin.take().unwrap();
    let text = input.as_bytes().to_vec();
    // A program may stop reading early, so write from another thread and
    // ignore a closed pipe.
    let writer = std::thread::spawn(move || {
        use std::io::Write;
        let _ = stdin.write_all(&text);
    });
    let output = child.wait_with_output().unwrap();
    writer.join().unwrap();
    output
}

fn capture(bin: &Path, args: &[&str], input: &str) -> String {
    let output = feed(Command::new(bin).args(args), input);
    assert!(output.status.success(), "{} exited with {:?}\n{}{}", bin.display(), output.status,
        String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n")
}

fn assert_no_leaks(name: &str, bin: &Path, args: &[&str], input: &str) {
    let tool = Path::new("/usr/bin/leaks");
    if !cfg!(target_os = "macos") || !tool.is_file() {
        return;
    }
    let output = feed(Command::new(tool).args(["--atExit", "--"]).arg(bin).args(args), input);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains(" 0 leaks for 0 total leaked bytes"), "{name}: {text}");
}
