//! Backend selection and the files a build leaves behind.
use super::*;

fn cli(dir: &TestDir, args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_qedc")).current_dir(&dir.0).args(args).output().unwrap()
}

fn other_target() -> &'static str {
    if Target::host() == Target::X86_64Linux { "x86_64-windows" } else { "x86_64-linux" }
}

#[test]
fn backend_choice_is_checked() {
    let dir = TestDir(temp_test_dir("backend_choice"));
    fs::write(dir.0.join("main.qed"), "fn main() { println(\"hi\"); }").unwrap();
    for args in [&["run", "main.qed"][..], &["run", "main.qed", "--backend", "c"], &["run", "main.qed", "--backend", "asm"]] {
        let out = cli(&dir, args);
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim_end(), "hi", "{out:?}");
    }
    for (args, reason) in [
        (&["build", "main.qed", "--backend"][..], "missing backend"),
        (&["build", "main.qed", "--backend", "llvm"], "unknown backend 'llvm'"),
        (&["build", "main.qed", "--backend", "c", "--safe"], "--safe needs the assembly backend"),
        (&["build", "main.qed", "--backend", "c", "--target", other_target()], "for this machine"),
        (&["build", "main.qed", "-g", "--safe"], "-g needs the C backend"),
        (&["asm", "main.qed", "--backend", "c"], "prints assembly"),
    ] {
        let out = cli(&dir, args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains(reason), "{args:?}: {out:?}");
    }
}

#[test]
fn emitted_assembly_is_assembly() {
    let dir = TestDir(temp_test_dir("emit_asm"));
    fs::write(dir.0.join("main.qed"), "fn main() { println(\"hi\"); }").unwrap();
    for backend in ["c", "asm"] {
        let out = cli(&dir, &["build", "main.qed", "--backend", backend, "-o", "hi", "--emit-asm", "hi.s"]);
        assert!(out.status.success(), "{out:?}");
        let text = fs::read_to_string(dir.0.join("hi.s")).unwrap();
        assert!(text.contains(".globl") && !text.contains("typedef"), "{backend}: {text}");
    }
    // Another target gets its assembly even if this machine cannot link it.
    let _ = cli(&dir, &["build", "main.qed", "--target", other_target(), "-o", "x", "--emit-asm", "x.s"]);
    let text = fs::read_to_string(dir.0.join("x.s")).unwrap();
    assert!(text.contains(".intel_syntax"), "{text}");
    let out = cli(&dir, &["asm", "main.qed", "--target", other_target()]);
    assert_eq!(String::from_utf8_lossy(&out.stdout), text);
}

#[cfg(target_os = "macos")]
#[test]
fn generated_c_has_no_suspicious_constructs() {
    let dir = TestDir(temp_test_dir("pedantic"));
    let path = dir.0.join("out.c");
    for (entry, test_mode) in [("examples/verified/main.qed", true), ("examples/bytes/main.qed", false)] {
        let (text, _) = qed::compile_to_c(Path::new(entry), &BuildOptions { test_mode, ..Default::default() }).unwrap();
        fs::write(&path, text).unwrap();
        let out = Command::new("clang")
            .args(["-std=gnu11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only"])
            // Unused names are normal here; the rest is documented GNU C.
            .args(["-Wno-unused", "-Wno-unused-parameter", "-Wno-parentheses-equality"])
            .arg(&path)
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
}

#[cfg(target_os = "macos")]
#[test]
fn debug_builds_name_source_lines_and_variables() {
    let dir = TestDir(temp_test_dir("debug_info"));
    fs::write(dir.0.join("main.qed"), "\
fn scale(amount: int) -> int {
    let doubled = amount * 2;
    return doubled;
}
fn main() { println(scale(21)); }
").unwrap();
    let out = cli(&dir, &["build", "main.qed", "-g", "--no-opt", "-o", "prog"]);
    assert!(out.status.success(), "{out:?}");
    assert!(dir.0.join("prog.dSYM").is_dir());
    let dump = Command::new("dwarfdump").arg(dir.0.join("prog.dSYM")).output().unwrap();
    let text = String::from_utf8_lossy(&dump.stdout);
    for name in ["main.qed", "\"doubled\"", "\"amount\""] {
        assert!(text.contains(name), "missing {name}");
    }
}
