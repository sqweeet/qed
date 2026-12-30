//! The message of a failure goes to stderr, after everything the program
//! printed so far.
use super::backend_audit::modes;
use super::*;

const HEAD: &str = "import std.thread { attempt, start, new_mutex, new_channel, new_atomic, parallel_for, Mutex };\n\
    import std.result { Result };\nimport std.vec { Vec, new_vec };\n";

fn plain(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace("\r\n", "\n")
}

/// Runs the program in every mode and gives its exit code, stdout, stderr, and
/// what a file gets that takes both.
fn watch(name: &str, body: &str, check: impl Fn(&str, i32, &str, &str, &str)) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, format!("{HEAD}{body}")).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "app_bin");
        qed::compile_to_binary(&entry, &bin, &opts).unwrap_or_else(|e| panic!("{name}, {mode}: {e}"));
        let apart = Command::new(&bin).output().unwrap();
        let path = dir.0.join("both.txt");
        let file = fs::File::create(&path).unwrap();
        let status = Command::new(&bin).stdout(file.try_clone().unwrap()).stderr(file).status().unwrap();
        assert_eq!(status.code(), apart.status.code(), "{name}, {mode}");
        let both = plain(&fs::read(&path).unwrap());
        check(mode, status.code().unwrap_or(-1), &plain(&apart.stdout), &plain(&apart.stderr), &both);
    }
}

#[test]
fn every_failure_follows_what_was_printed() {
    let violation = |text: &str| format!("RUNTIME CONTRACT VIOLATION: {text}");
    for (name, failure, message) in [
        ("say_zero", "println(1 / zero);", violation("division by zero\n")),
        ("say_index", "let a = [1, 2]; println(a[zero + 2]);", violation("array index out of bounds\n")),
        ("say_length", "let a = make int[zero - 1]; println(a.len);", violation("negative allocation length\n")),
        ("say_assert", "assert(zero == 1, \"one\");", "ASSERTION FAILED (main.qed:8): one\n".to_string()),
        ("say_contract", "println(half(zero + 3));", violation("precondition 'n % 2 == 0' of 'half' failed at main.qed:8\n")),
        ("say_panic", "if zero == 0 { panic(\"stop\"); }", "PANIC (main.qed:8): stop\n".to_string()),
        ("say_deadlock", "let c = new_channel<int>(1); c.recv();", violation("deadlock: every thread waits\n")),
    ] {
        let body = format!("fn half(n: int) -> int requires n % 2 == 0 {{ return n / 2; }}\nfn main() {{\n    \
            let zero = new_atomic(0).load();\n    println(\"line\", zero); print(\"no break \");\n    {failure}\n    println(\"never\");\n}}\n");
        watch(name, &body, |mode, code, out, err, both| {
            assert_eq!((code, out), (1, "line 0\nno break "), "{name}, {mode}");
            assert!(err.starts_with(&message), "{name}, {mode}: {err}");
            assert_eq!(both, format!("{out}{err}"), "{name}, {mode}");
        });
    }
}

#[test]
fn attempts_keep_the_order() {
    let body = r#"
fn main() {
    let zero = new_atomic(0).load();
    for i in 0..3 {
        print("before", i, "");
        let r = attempt(move fn() -> int { print("inside "); if i == 1 { panic("one"); } return 1 / zero; });
        println("after", r.is_err());
    }
}
"#;
    watch("say_attempt", body, |mode, code, out, err, both| {
        let after = "after true\n";
        let printed = |i: i32| format!("before {i} inside ");
        assert_eq!((code, out), (0, &*(0..3).map(|i| printed(i) + after).collect::<String>()), "{mode}");
        let messages: Vec<_> = err.split_inclusive('\n').collect();
        assert!(messages.len() == 3 && messages[1].starts_with("PANIC (") && messages[1].ends_with("): one\n"), "{mode}: {err}");
        assert_eq!(messages[0], messages[2], "{mode}");
        assert_eq!(messages[0], "RUNTIME CONTRACT VIOLATION: division by zero\n", "{mode}");
        let expected: String = (0..3).map(|i| printed(i) + messages[i as usize] + after).collect();
        assert_eq!(both, expected, "{mode}");
    });
}

/// Messages of several threads stay whole, and each one follows what its own
/// thread printed before.
#[test]
fn threads_do_not_mix_their_messages() {
    let body = r#"
fn work(zero: int, i: int) {
    println("before", i);
    let r = attempt(move fn() -> int { assert(zero > i, "some text that is long enough to be cut"); return 1; });
    println("after", i, r.is_err());
}
fn main() { parallel_for(200, new_atomic(0).load(), work); }
"#;
    watch("say_threads", body, |mode, code, out, err, both| {
        let failure = "ASSERTION FAILED (main.qed:7): some text that is long enough to be cut";
        assert_eq!((code, out.lines().count(), err.lines().count()), (0, 400, 200), "{mode}");
        assert!(err.lines().all(|line| line == failure), "{mode}: {err}");
        let lines: Vec<_> = both.lines().collect();
        assert_eq!(lines.len(), 600, "{mode}");
        let at = |text: String| lines.iter().position(|line| *line == text).unwrap_or_else(|| panic!("{mode}: {text}: {both}"));
        for i in 0..200 {
            let between = at(format!("before {i}"))..at(format!("after {i} true"));
            assert!(lines[between].contains(&failure), "{mode}, {i}: {both}");
        }
    });
}

#[test]
fn a_failed_thread_loses_no_output_of_the_others() {
    let body = r#"
fn main() {
    let zero = new_atomic(0).load();
    print("main ");
    let other = start(fn() { print("other "); });
    other.join();
    let bad = start(move fn() { print("bad "); println(1 / zero); });
    bad.join();
    println("never");
}
"#;
    watch("say_thread_end", body, |mode, code, out, err, both| {
        let message = "RUNTIME CONTRACT VIOLATION: division by zero\n";
        assert_eq!((code, out, err), (1, "main other bad ", message), "{mode}");
        assert_eq!(both, format!("{out}{err}"), "{mode}");
    });
}

/// A program may declare the functions of C that the message needs.
#[test]
fn a_program_may_have_the_same_names() {
    let body = r#"
extern fn fflush(file: ptr) -> i32;
extern fn exit(code: i32);
fn fputs(n: int) -> int { return n; }
fn qed_say(n: int) -> int { return n; }
fn stderr(n: int) -> int { return n; }
fn main() {
    let zero = new_atomic(0).load();
    print("a", fputs(1), qed_say(2), stderr(3)); fflush(null);
    print("b"); if zero == 1 { exit(3); }
    println(1 / zero);
}
"#;
    watch("say_names", body, |mode, code, out, err, both| {
        assert_eq!((code, out), (1, "a 1 2 3b"), "{mode}");
        assert_eq!(both, format!("{out}{err}"), "{mode}");
    });
}

/// `qedc test` shows the message of a test before the mark that it failed.
#[test]
fn a_test_run_keeps_the_order() {
    let dir = TestDir(temp_test_dir("say_tests"));
    let source = "import std.thread { new_atomic };\ntest \"a\" { eprintln(\"to stderr\"); println(\"to stdout\"); }\n\
        test \"b\" { print(\"text \"); println(1 / new_atomic(0).load()); }\ntest \"c\" { }\n";
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for mode in [&["--backend", "c"][..], &["--backend", "asm"], &["--safe"]] {
        let run = Command::new(env!("CARGO_BIN_EXE_qedc")).current_dir(&dir.0).args(["test", "main.qed"]).args(mode).output().unwrap();
        let out = plain(&run.stdout);
        let expected = "to stderr\nto stdout\n[PASS] a\ntext RUNTIME CONTRACT VIOLATION: division by zero\n[FAIL] b (main.qed:3)\n[PASS] c\n";
        assert!(run.status.code() == Some(1) && out.contains(expected), "{mode:?}: {out}");
    }
}
