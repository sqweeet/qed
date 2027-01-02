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

#[cfg(unix)]
const COMPILER: &str = if cfg!(target_os = "macos") { "clang" } else { "cc" };

#[cfg(unix)]
fn real_compiler() -> String {
    let out = Command::new("sh").args(["-c", &format!("command -v {COMPILER}")]).output().unwrap();
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

/// A PATH whose compiler is a program that runs `front.sh`. A script in its
/// place would turn the cache off.
#[cfg(unix)]
fn front(p: &Project) -> String {
    let bin = p.dir.0.join("bin");
    p.write("bin/front.c", &format!(
        "#include <unistd.h>\nint main(int n, char **a) {{\n    char *all[256] = {{\"sh\", \"{}/front.sh\"}};\n    \
         for (int i = 1; i < n && i < 250; i++) all[i + 1] = a[i];\n    execv(\"/bin/sh\", all);\n    return 1;\n}}\n",
        p.dir.0.display(),
    ));
    let built = Command::new(real_compiler()).arg(bin.join("front.c")).arg("-o").arg(bin.join(COMPILER)).status().unwrap();
    assert!(built.success());
    format!("{}:{}", bin.display(), std::env::var("PATH").unwrap())
}

/// The object belongs to what the compiler has read, not to what lies there
/// when it is done, whatever the dates of the files say.
#[cfg(unix)]
#[test]
fn a_file_replaced_during_the_compile_is_not_cached() {
    let changes = [
        ("header moved in", "mv new.h inc/v.h"),
        ("header copied with its date", "cp -p new.h inc/v.h"),
        // The dates of the file inside do not change, not even `ctime`.
        ("folder moved in", "mv inc inc_old; mv inc_new inc"),
        ("source replaced", "mv new.c value.c"),
        ("nearer header added", "mv shadow.h stddef.h"),
    ];
    let real = real_compiler();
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
            ("front.sh", &format!(
                "#!/bin/sh\n{} \"$@\" || exit $?\ncase \" $* \" in *\" -MD \"*\" value.c \"*) \
                 if [ ! -e done ]; then : > done; {change}; fi;; esac\n", real,
            )),
        ]);
        let path = front(&p);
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

/// The compiler reads a folder that is back in its old place when it is done.
#[cfg(unix)]
#[test]
fn a_folder_swapped_and_swapped_back_during_the_compile_is_noticed() {
    let p = Project::new("swapped_folder", &[
        ("main.qed", MAIN),
        ("value.c", "#include \"inc/deep/v.h\"\nint value(void) { return V; }\n"),
        ("inc/deep/v.h", "#define V 1\n"),
        ("other/deep/v.h", "#define V 2\n"),
        ("front.sh", &format!(
            "case \" $* \" in *\" -MD \"*\" value.c \"*) if [ ! -e done ]; then : > done; mv inc t; mv other inc; \
             {0} \"$@\"; r=$?; mv inc other; mv t inc; exit $r; fi;; esac\nexec {0} \"$@\"\n", real_compiler(),
        )),
    ]);
    let path = front(&p);
    let run = || p.run_with(RUN, &[("PATH", &path)]);
    assert_eq!((run(), run()), ("2".into(), "1".into()));
}

/// Its options and search paths may come from anywhere.
#[cfg(unix)]
#[test]
fn a_script_in_the_place_of_the_compiler_turns_the_cache_off() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("compiler_script", &[
        ("main.qed", MAIN),
        ("value.c", "#include <v.h>\nint value(void) { return V + W + X; }\n"),
        ("b/v.h", "#define V 1\n"),
        ("flags", "-DW=10"),
    ]);
    let script = p.dir.0.join("bin").join(COMPILER);
    p.write(&format!("bin/{COMPILER}"), &format!("#!/bin/sh\nexec {} -Ia -Ib $(cat flags) ${{MORE:--DX=0}} \"$@\"\n", real_compiler()));
    fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!("{}:{}", script.parent().unwrap().display(), std::env::var("PATH").unwrap());
    let run = || p.run_with(RUN, &[("PATH", &path)]);
    assert_eq!(run(), "11");
    p.write("a/v.h", "#define V 2\n");
    assert_eq!(run(), "12", "a header in an earlier folder of the script");
    p.write("flags", "-DW=20");
    assert_eq!(run(), "22", "another option");
    assert_eq!(p.run_with(RUN, &[("PATH", &path), ("MORE", "-DX=100")]), "122", "an option from a variable");
    assert_eq!(p.objects(), 0);
}

/// The system passes over a file that has the name of the compiler and cannot
/// run.
#[cfg(unix)]
#[test]
fn a_file_that_cannot_run_is_not_the_compiler() {
    let p = Project::new("not_a_program", &[("main.qed", MAIN), ("value.c", "int value(void) { return V; }"), ("none/clang", "text"), ("none/cc", "text")]);
    for value in ["1", "2"] {
        p.write("front.c", &format!(
            "#include <unistd.h>\nint main(int n, char **a) {{\n    char *all[256] = {{\"{0}\", \"-DV={value}\"}};\n    \
             for (int i = 1; i < n && i < 250; i++) all[i + 1] = a[i];\n    execv(all[0], all);\n    return 1;\n}}\n", real_compiler(),
        ));
        let bin = p.dir.0.join(value);
        fs::create_dir(&bin).unwrap();
        let built = Command::new(real_compiler()).arg(p.dir.0.join("front.c")).arg("-o").arg(bin.join(COMPILER)).status().unwrap();
        assert!(built.success());
        let path = format!("{}:{}:{}", p.dir.0.join("none").display(), bin.display(), std::env::var("PATH").unwrap());
        assert_eq!(p.run_with(RUN, &[("PATH", &path)]), value);
    }
}

/// A damaged file may say that it is larger than any memory.
#[cfg(unix)]
#[test]
fn a_huge_damaged_object_is_compiled_again() {
    let p = Project::new("huge_object", &[("main.qed", MAIN), ("value.c", "int value(void) { return 41; }")]);
    assert_eq!(p.run(RUN), "41");
    let objects = object_files(&p);
    for object in &objects {
        // Takes up no space.
        fs::File::create(object).unwrap().set_len(8 << 40).unwrap();
    }
    assert_eq!(p.run(RUN), "41");
    assert!(objects.iter().all(|o| fs::metadata(o).unwrap().len() < 1 << 30));
}

/// The path only looks like the one of an installed header.
#[cfg(unix)]
#[test]
fn a_header_reached_through_a_system_folder_is_read() {
    let p = Project::new("not_installed", &[("main.qed", MAIN)]);
    let place = p.dir.0.canonicalize().unwrap();
    p.write("value.c", &format!("#include \"/usr/lib/../..{}/s.h\"\nint value(void) {{ return V; }}\n", place.display()));
    for (header, near) in [
        ("#if __has_include(\"opt.h\")\n#include \"opt.h\"\n#else\n#define V 1\n#endif\n", "opt.h"),
        ("#include \"limits.h\"\n#ifndef V\n#define V 1\n#endif\n", "limits.h"),
    ] {
        p.write("s.h", header);
        assert_eq!(p.run(RUN), "1", "{near}");
        p.write(near, "#define V 2\n");
        assert_eq!(p.run(RUN), "2", "{near}");
        fs::remove_file(p.dir.0.join(near)).unwrap();
    }
}

/// `#pragma once` looks at a link and its target as one file, at a copy maybe
/// not. gcc does not list a header that it skips, so a front takes `b.h` out of
/// the list for compilers that do. The dates are fixed: gcc compares them.
#[cfg(unix)]
#[test]
fn a_link_that_becomes_a_copy_is_noticed() {
    const ONCE: &str = "#pragma once\n#ifdef S\n#undef V\n#define V 2\n#else\n#define V 1\n#define S\n#endif\n";
    let set_date = |path: &Path, seconds| {
        let date = std::time::UNIX_EPOCH + std::time::Duration::from_secs(seconds);
        fs::File::options().append(true).open(path).unwrap().set_modified(date).unwrap();
    };
    let near = "#include \"a.h\"\n#include \"b.h\"\n";
    let far = "#include <a.h>\n#include <b.h>\n";
    for (what, includes, a, b) in [("next to the source", near, "a.h", "b.h"), ("in the search path", far, "one/a.h", "two/b.h")] {
        for is_link in [true, false] {
            for (hide, once) in [(true, "#include"), (false, "#include"), (true, "#import")] {
                let what = format!("{what}, link {is_link}, hidden {hide}, {once}");
                let includes = includes.replace("#include", once);
                let p = Project::new("skipped_header", &[
                    ("main.qed", MAIN),
                    ("value.c", &format!("{includes}int value(void) {{ return V; }}\n")),
                    ("one/none.h", ""),
                    ("two/none.h", ""),
                    (a, ONCE),
                    ("front.sh", &format!(
                        "{} -Ione -Itwo \"$@\" || exit $?\n{hide} || exit 0\nwhile [ $# -gt 0 ]; do\n    \
                         if [ \"$1\" = -MF ]; then sed 's/[^ ]*b\\.h//g' \"$2\" > \"$2.new\" && cat \"$2.new\" > \"$2\"; fi\n    shift\ndone\n",
                        real_compiler(),
                    )),
                ]);
                let (a, b) = (p.dir.0.join(a), p.dir.0.join(b));
                set_date(&a, 1_000_000_000);
                if is_link {
                    std::os::unix::fs::symlink(&a, &b).unwrap();
                } else {
                    fs::write(&b, ONCE).unwrap();
                    set_date(&b, 1_000_000_000);
                }
                let path = front(&p);
                let fresh = p.dir.0.join("fresh");
                let check = |value: &str, step: &str| {
                    let _ = fs::remove_dir_all(&fresh);
                    let clean = p.run_with(RUN, &[("PATH", &path), ("QED_CACHE_DIR", fresh.to_str().unwrap())]);
                    assert_eq!(p.run_with(RUN, &[("PATH", &path)]), clean, "{what}, {step}");
                    assert!(value.is_empty() || clean == value, "{what}, {step}: {clean}");
                };
                // Compilers disagree on a copy with the same date.
                check(if is_link { "1" } else { "" }, "first");
                fs::remove_file(&b).unwrap();
                fs::write(&b, ONCE).unwrap();
                set_date(&b, 1_100_000_000);
                check("2", "a copy with another date");
                fs::write(&b, ONCE.replace("V 2", "V 3")).unwrap();
                check("3", "another text");
            }
        }
    }
}

/// One header that several folders name in their own way is still one file.
#[cfg(unix)]
#[test]
fn a_header_with_pragma_once_can_be_included_twice() {
    let p = Project::new("included_twice", &[
        ("main.qed", MAIN),
        ("value.c", "#include \"x/x.h\"\n#include \"y/y.h\"\nint value(void) { return V; }\n"),
        ("x/x.h", "#pragma once\n#include \"../common.h\"\n"),
        ("y/y.h", "#pragma once\n#include \"../common.h\"\nint y;\n"),
        ("common.h", "#pragma once\n#define V 1\n"),
    ]);
    assert_eq!(p.run(RUN), "1");
    let objects = p.objects();
    p.write("value.c", "#include \"x/x.h\"\n#include \"y/y.h\"\nint value(void) { return V + 1; }\n");
    assert_eq!(p.run(RUN), "2");
    assert_eq!(p.objects(), objects + 1, "the object was not kept");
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

    // Closed again and emptied: what lies there may come from anybody.
    let count = p.objects();
    for (n, (path, open)) in [(&folder, 0o777), (&folder, 0o775), (&root, 0o777), (&folder, 0o1777)].into_iter().enumerate() {
        fs::write(folder.join("planted.o"), "").unwrap();
        set(path, open);
        p.write("value.c", &format!("int value(void) {{ return {}; }}", n + 1));
        assert_eq!(run(), ((n + 1).to_string(), String::new()), "{open:o}");
        assert_eq!((mode(&root), mode(&folder)), (0o700, 0o700), "{open:o}");
        assert!(!folder.join("planted.o").exists(), "{open:o}");
        assert_eq!(p.objects(), count, "{open:o}");
    }
    // A folder with other files in it is not ours to close.
    fs::write(root.join("notes.txt"), "").unwrap();
    set(&root, 0o777);
    p.write("value.c", "int value(void) { return 8; }");
    let (printed, said) = run();
    assert_eq!((printed.as_str(), mode(&root)), ("8", 0o777));
    assert_eq!(said.matches("does not use the object cache").count(), 1, "{said}");
    assert!(said.contains(root.to_str().unwrap()), "{said}");
    assert_eq!(p.objects(), count);
    fs::remove_file(root.join("notes.txt")).unwrap();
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
