//! Runs a program under the leak checker of the system: `leaks` on macOS,
//! LeakSanitizer of gcc on Linux.

use super::*;
use std::sync::OnceLock;

/// Fails if the program loses memory. Does nothing where no checker works.
pub(super) fn assert_no_leaks(name: &str, bin: &Path) {
    assert_no_leaks_with(name, bin, &[], "");
}

pub(super) fn assert_no_leaks_with(name: &str, bin: &Path, args: &[&str], input: &str) {
    if works() {
        match system::check(bin, args, input) {
            Report::Clean => {}
            Report::Leaks(text) => panic!("{name}:\n{text}"),
            Report::Broken(text) => panic!("{name}: the leak checker gave no report\n{text}"),
        }
    }
}

enum Report {
    Clean,
    Leaks(String),
    Broken(String),
}

/// Tries the checker on a program that loses an object and on one that does
/// not. The macOS machines of GitHub have the tool, but it dies there.
fn works() -> bool {
    static WORKS: OnceLock<bool> = OnceLock::new();
    *WORKS.get_or_init(|| {
        let dir = TestDir(temp_test_dir("leak_checker"));
        let run = |name: &str, keep: &str| {
            let entry = dir.0.join(format!("{name}.qed"));
            let source = format!(
                "struct N {{ v: int; {keep} next: *N; }}\nfn main() {{ let n = new N {{ v: 1, next: null }}; n.next = new N {{ v: 2, next: null }}; println(n.next.v); }}"
            );
            fs::write(&entry, source).unwrap();
            let bin = bin_path(&dir.0, name);
            let mut opts = BuildOptions::default();
            opts.opt.enabled = false;
            qed::compile_to_binary(&entry, &bin, &opts).unwrap();
            system::check(&bin, &[], "")
        };
        let works = matches!((run("loses", ""), run("keeps", "own")), (Report::Leaks(_), Report::Clean));
        if !works {
            eprintln!("no leak checker works here: leaks are not checked");
        }
        works
    })
}

#[cfg(not(unix))]
mod system {
    use super::*;

    pub(super) fn check(_: &Path, _: &[&str], _: &str) -> Report {
        Report::Broken(String::new())
    }
}

#[cfg(unix)]
mod system {
    use super::*;
    use std::os::unix::process::CommandExt;
    use std::process::Stdio;
    use std::time::{Duration, Instant};

    pub(super) fn check(bin: &Path, args: &[&str], input: &str) -> Report {
        let Some(mut command) = checker(bin) else { return Report::Broken(String::new()) };
        // Files, not pipes: a checker that dies leaves the program stopped with
        // the pipe open, and reading it would never end.
        let dir = TestDir(temp_test_dir("leak_report"));
        let file = |name: &str| fs::File::create(dir.0.join(name)).unwrap();
        fs::write(dir.0.join("in"), input).unwrap();
        let mut child = command
            .args(args)
            .stdin(fs::File::open(dir.0.join("in")).unwrap())
            .stdout(Stdio::from(file("out")))
            .stderr(Stdio::from(file("err")))
            .process_group(0)
            .spawn()
            .unwrap();
        let start = Instant::now();
        let status = loop {
            match child.try_wait().unwrap() {
                Some(status) => break Some(status),
                None if start.elapsed() > Duration::from_secs(60) => break None,
                None => std::thread::sleep(Duration::from_millis(3)),
            }
        };
        let _ = Command::new("kill").args(["-KILL", "--", &format!("-{}", child.id())]).stderr(Stdio::null()).status();
        let _ = child.wait();
        let read = |name: &str| String::from_utf8_lossy(&fs::read(dir.0.join(name)).unwrap()).to_string();
        let text = read("out") + &read("err");
        report(text, status.is_some_and(|status| status.success()))
    }

    #[cfg(target_os = "macos")]
    fn checker(bin: &Path) -> Option<Command> {
        let mut leaks = Command::new("/usr/bin/leaks");
        leaks.args(["-quiet", "--atExit", "--"]).arg(bin);
        Path::new("/usr/bin/leaks").is_file().then_some(leaks)
    }

    #[cfg(target_os = "macos")]
    fn report(text: String, _: bool) -> Report {
        if text.contains(" 0 leaks for 0 total leaked bytes") {
            Report::Clean
        } else if text.contains(" total leaked bytes") {
            Report::Leaks(text)
        } else {
            Report::Broken(text)
        }
    }

    #[cfg(not(target_os = "macos"))]
    fn checker(bin: &Path) -> Option<Command> {
        static LIBRARY: OnceLock<Option<String>> = OnceLock::new();
        let library = LIBRARY.get_or_init(|| {
            let found = Command::new("gcc").arg("-print-file-name=liblsan.so").output().ok()?;
            let path = String::from_utf8(found.stdout).ok()?.trim().to_string();
            Path::new(&path).is_absolute().then_some(path)
        });
        let mut command = Command::new(bin);
        command.env("LD_PRELOAD", library.as_ref()?);
        Some(command)
    }

    #[cfg(not(target_os = "macos"))]
    fn report(text: String, success: bool) -> Report {
        if text.contains("LeakSanitizer: detected memory leaks") {
            Report::Leaks(text)
        } else if success && !text.contains("LeakSanitizer") {
            Report::Clean
        } else {
            Report::Broken(text)
        }
    }
}
