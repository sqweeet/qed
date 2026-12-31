//! What the object cache must never do: give an old, damaged or foreign
//! object, or make a build fail.
use super::native::{Project, MAIN};
use super::*;

const RUN: &[&str] = &["main.qed", "value.c"];

fn object_files(p: &Project) -> Vec<PathBuf> {
    let files = fs::read_dir(p.dir.0.join("cache/objects")).unwrap();
    let mut files: Vec<_> = files.flatten().map(|f| f.path()).filter(|f| f.extension().is_some_and(|e| e == "o")).collect();
    files.sort();
    files
}

/// One bit is enough to change what a program does, and the linker sees no bit
/// of the code. An empty file made every later build fail.
#[test]
fn a_damaged_object_is_compiled_again() {
    let p = Project::new("damaged_object", &[("main.qed", MAIN), ("value.c", "int value(void) { return 41; }")]);
    assert_eq!(p.run(RUN), "41");
    let objects = object_files(&p);
    let good: Vec<_> = objects.iter().map(|o| fs::read(o).unwrap()).collect();
    let damage: [fn(&mut Vec<u8>); 6] = [
        |b| b.clear(),
        |b| { let i = b.len() / 3; b[i] ^= 4; },
        |b| { let i = b.len() / 2; b[i..].fill(0); },
        |b| b.truncate(b.len() - 1),
        |b| b.push(0),
        |b| *b.last_mut().unwrap() ^= 1,
    ];
    for (n, damage) in damage.iter().enumerate() {
        for (object, bytes) in objects.iter().zip(&good) {
            let mut bytes = bytes.clone();
            damage(&mut bytes);
            fs::write(object, bytes).unwrap();
        }
        assert_eq!(p.run(RUN), "41", "damage {n}");
        for (object, bytes) in objects.iter().zip(&good) {
            assert!(fs::read(object).unwrap() == *bytes, "damage {n}: {object:?} was not replaced");
        }
    }
    // Whole, but the object of something else.
    p.write("value.c", "int value(void) { return 42; }");
    assert_eq!(p.run(RUN), "42");
    let other = object_files(&p).into_iter().find(|o| !objects.contains(o)).unwrap();
    for object in &objects {
        fs::copy(object, &other).unwrap();
        assert_eq!(p.run(RUN), "42");
    }
}

/// The object belongs to what the compiler has read, not to what lies there
/// when it is done, whatever the dates of the files say.
#[cfg(unix)]
#[test]
fn a_file_replaced_during_the_compile_is_not_cached() {
    use std::os::unix::fs::PermissionsExt;
    let changes = [
        ("header moved in", "mv new.h inc/v.h"),
        ("header copied with its date", "cp -p new.h inc/v.h"),
        // The dates of the file inside do not change, not even `ctime`.
        ("folder moved in", "mv inc inc_old; mv inc_new inc"),
        ("source replaced", "mv new.c value.c"),
        ("nearer header added", "mv shadow.h stddef.h"),
    ];
    let name = if cfg!(target_os = "macos") { "clang" } else { "cc" };
    let real = Command::new("sh").args(["-c", &format!("command -v {name}")]).output().unwrap();
    let real = String::from_utf8(real.stdout).unwrap();
    for (what, change) in changes {
        let p = Project::new("replaced_input", &[
            ("main.qed", MAIN),
            ("value.c", "#include \"inc/v.h\"\n#include \"stddef.h\"\n#ifdef SHADOW\n#undef V\n#define V 2\n#endif\nint value(void) { return V; }\n"),
            ("new.c", "int value(void) { return 2; }\n"),
            ("inc/v.h", "#define V 1\n"),
            ("inc_new/v.h", "#define V 2\n"),
            ("new.h", "#define V 2\n"),
            ("shadow.h", "#define SHADOW\n"),
            // Changes the files once, after the compiler has made the object.
            ("bin/compiler", &format!(
                "#!/bin/sh\n{} \"$@\" || exit $?\ncase \" $* \" in *\" -MD \"*\" value.c \"*) \
                 if [ ! -e done ]; then : > done; {change}; fi;; esac\n", real.trim(),
            )),
        ]);
        let script = p.dir.0.join("bin").join(name);
        fs::rename(p.dir.0.join("bin/compiler"), &script).unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
        let path = format!("{}:{}", script.parent().unwrap().display(), std::env::var("PATH").unwrap());
        let run = || p.run_with(RUN, &[("PATH", &path)]);
        assert_eq!(run(), "1", "{what}");
        assert!(p.dir.0.join("done").exists(), "{what}: the compiler was not called with -MD");
        // Built again with the new files, and then found.
        let before = p.objects();
        assert_eq!(run(), "2", "{what}");
        assert_eq!(p.objects(), before + 1, "{what}");
        assert_eq!(run(), "2", "{what}");
        assert_eq!(p.objects(), before + 1, "{what}");
    }
}

/// Whoever can write to the cache decides what the program does.
#[cfg(unix)]
#[test]
fn a_cache_that_others_can_write_to_is_not_used() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let p = Project::new("open_cache", &[("main.qed", MAIN), ("value.c", "int value(void) { return 0; }")]);
    let (root, folder) = (p.dir.0.join("cache"), p.dir.0.join("cache/objects"));
    let mode = |path: &Path| fs::metadata(path).unwrap().mode() & 0o777;
    let set = |path: &Path, mode| fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    let run = || {
        let out = Command::new(env!("CARGO_BIN_EXE_qedc"))
            .current_dir(&p.dir.0).env_remove("CPATH").env("QED_CACHE_DIR", &root)
            .arg("run").args(RUN).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).trim_end().to_string();
        (text(&out.stdout), text(&out.stderr))
    };
    assert_eq!(run(), ("0".into(), String::new()));
    assert_eq!((mode(&root), mode(&folder)), (0o700, 0o700));
    assert!(object_files(&p).iter().all(|o| mode(o) == 0o600));

    let count = p.objects();
    for (n, (path, open)) in [(&folder, 0o777), (&folder, 0o770), (&root, 0o777), (&folder, 0o1777)].into_iter().enumerate() {
        set(path, open);
        p.write("value.c", &format!("int value(void) {{ return {}; }}", n + 1));
        let (printed, said) = run();
        assert_eq!(printed, (n + 1).to_string());
        assert_eq!(said.matches("does not use the object cache").count(), 1, "{open:o}: {said}");
        assert!(said.contains(path.to_str().unwrap()), "{said}");
        assert_eq!(p.objects(), count, "{open:o}");
        set(path, 0o755);
    }
    // Like /tmp: others can write there, but not replace what is ours.
    set(&root, 0o1777);
    p.write("value.c", "int value(void) { return 9; }");
    assert_eq!(run(), ("9".into(), String::new()));
    assert_eq!(p.objects(), count + 1);
    // An open file in a closed folder is compiled again and closed.
    let objects = object_files(&p);
    objects.iter().for_each(|o| set(o, 0o666));
    assert_eq!(run(), ("9".into(), String::new()));
    assert!(objects.iter().filter(|o| mode(o) == 0o600).count() >= count);
}

/// A header that appears next to the source is found before the one the object
/// was built with, however the directive is written.
#[test]
fn a_nearer_header_is_noticed_behind_every_spelling() {
    let rest = "\nint value(void) {\n#ifdef NEAR\n return 2;\n#else\n return 1;\n#endif\n}\n";
    for include in [
        "#include \"limits.h\"", "%:include \"limits.h\"", "#/**/include \"limits.h\"", "/*\n*/#include/**/\"limits.h\"",
        "#inc\\\nlude \"limits.h\"", "char c = '\"'; /* \" */\n#include \"limits.h\" // \"",
        "#if __has_inc\\\nlude(\"limits.h\")\n#include \"limits.h\"\n#endif",
    ] {
        let p = Project::new("spelling", &[("main.qed", MAIN), ("value.c", &format!("{include}{rest}"))]);
        assert_eq!(p.run(RUN), "1", "{include}");
        p.write("limits.h", "#define NEAR\n");
        assert_eq!(p.run(RUN), "2", "{include}");
    }
}

/// `.incbin` and `__TIME__` are found when they are written in pieces.
#[test]
fn hidden_inputs_in_pieces_are_not_cached() {
    let p = Project::new("pieces", &[("main.qed", MAIN), ("value.c", "int value(void) { return 1; }"), ("value.bin", "\u{5}")]);
    p.run(RUN);
    let count = p.objects();
    p.write("value.c", "\
#ifdef __APPLE__
#define NAME \"_value_data\"
#else
#define NAME \"value_data\"
#endif
__asm__(\".data\\n.globl \" NAME \"\\n\" NAME \": .inc\" \"bin \\\"value.bin\\\"\\n.text\\n\");
extern const unsigned char value_data[];
int value(void) { return value_data[0]; }");
    assert_eq!(p.run(RUN), "5");
    p.write("value.bin", "\u{6}");
    assert_eq!(p.run(RUN), "6");
    p.write("value.c", "int value(void) { return sizeof __TI\\\nME__; }");
    assert_eq!(p.run(RUN), "9");
    assert_eq!(p.objects(), count);
}
