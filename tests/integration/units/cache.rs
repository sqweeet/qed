//! What the cache of objects must never do: give an old, damaged or foreign
//! object, or make a build fail.
use super::*;

/// A program with a C file next to it, which is all these tests need.
fn with_native(source: &str) -> Program {
    let p = Program(TestDir(temp_test_dir("native_cache")));
    p.write("main.qed", "extern fn f() -> int;\nfn main() { println(f()); }\n");
    p.write("native.c", source);
    p
}

const NATIVE: &[&str] = &["run", "main.qed", "native.c"];

/// What the cache gives now and what a build without one gives.
fn cached_and_clean(p: &Program) -> (String, String) {
    let none = p.0 .0.join("none");
    let _ = fs::remove_dir_all(&none);
    (p.qedc(NATIVE, &[]), p.qedc(NATIVE, &[("QED_CACHE_DIR", none.to_str().unwrap())]))
}

/// A compiler that waits after it has read the C file, until the test has
/// changed the files around it.
#[cfg(unix)]
struct SlowCompiler {
    path: String,
    gate: PathBuf,
}

#[cfg(unix)]
impl SlowCompiler {
    fn new(p: &Program) -> Self {
        use std::os::unix::fs::PermissionsExt;
        let bin = p.0 .0.join("bin");
        fs::create_dir(&bin).unwrap();
        let name = if cfg!(target_os = "macos") { "clang" } else { "cc" };
        let real = String::from_utf8(Command::new("sh").args(["-c", &format!("command -v {name}")]).output().unwrap().stdout).unwrap();
        let gate = p.0 .0.join("gate");
        let script = format!(
            "#!/bin/sh\n{real} \"$@\" || exit $?\ncase \" $* \" in *\" -MD \"*\" native.c \"*) : > '{gate}.read'; \
             n=0; while [ ! -e '{gate}' ] && [ $n -lt 600 ]; do sleep 0.05; n=$((n+1)); done;; esac\n",
            real = real.trim(), gate = gate.display(),
        );
        fs::write(bin.join(name), script).unwrap();
        fs::set_permissions(bin.join(name), fs::Permissions::from_mode(0o755)).unwrap();
        let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
        Self { path, gate }
    }

    /// Builds, and calls `change` once the compiler has read its input.
    fn build(&self, p: &Program, change: impl FnOnce()) -> String {
        let read = self.gate.with_extension("read");
        for file in [&read, &self.gate] {
            let _ = fs::remove_file(file);
        }
        std::thread::scope(|scope| {
            let build = scope.spawn(|| p.qedc(NATIVE, &[("PATH", &self.path)]));
            while !read.exists() && !build.is_finished() {
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            assert!(read.exists(), "the compiler was not called with -MD");
            change();
            fs::write(&self.gate, "").unwrap();
            build.join().unwrap()
        })
    }
}

/// The object belongs to what the compiler has read, not to what lies there
/// when it is done, whatever the dates of the files say.
#[cfg(unix)]
#[test]
fn a_file_replaced_during_the_compile_is_not_cached() {
    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(1_000_000);
    let changes: [(&str, fn(&Path)); 5] = [
        ("header moved in", |d| fs::rename(d.join("new.h"), d.join("inc/v.h")).unwrap()),
        ("header copied with its date", |d| {
            fs::write(d.join("inc/v.h"), "#define V 2\n").unwrap();
            let time = fs::metadata(d.join("new.h")).unwrap().modified().unwrap();
            fs::File::options().append(true).open(d.join("inc/v.h")).unwrap().set_modified(time).unwrap();
        }),
        // The dates of the file inside do not change, not even `ctime`.
        ("folder moved in", |d| {
            fs::rename(d.join("inc"), d.join("inc_old")).unwrap();
            fs::rename(d.join("inc_new"), d.join("inc")).unwrap();
        }),
        ("source replaced", |d| fs::rename(d.join("new.c"), d.join("native.c")).unwrap()),
        ("nearer header added", |d| fs::rename(d.join("shadow.h"), d.join("stddef.h")).unwrap()),
    ];
    for (name, change) in changes {
        let p = with_native("#include \"inc/v.h\"\n#include \"stddef.h\"\n#ifdef SHADOW\n#undef V\n#define V 2\n#endif\nlong long f(void) { return V; }\n");
        let dir = &p.0 .0;
        fs::create_dir(dir.join("inc")).unwrap();
        fs::create_dir(dir.join("inc_new")).unwrap();
        for (file, text) in [("inc/v.h", "#define V 1\n"), ("inc_new/v.h", "#define V 2\n"), ("new.h", "#define V 2\n"),
            ("new.c", "long long f(void) { return 2; }\n"), ("shadow.h", "#define SHADOW\n")] {
            p.write(file, text);
        }
        for file in ["native.c", "inc/v.h", "inc_new/v.h", "new.h", "new.c", "shadow.h"] {
            fs::File::options().append(true).open(dir.join(file)).unwrap().set_modified(old).unwrap();
        }
        let compiler = SlowCompiler::new(&p);
        assert_eq!(compiler.build(&p, || change(dir)), "1\n", "{name}");
        // Built again with the new files, and then found.
        for _ in 0..2 {
            assert_eq!(p.qedc(NATIVE, &[("PATH", &compiler.path)]), "2\n", "{name}");
        }
    }
}

/// Without a change the slow compiler leaves an object that later builds use.
#[cfg(unix)]
#[test]
fn a_header_saved_just_before_the_build_is_cached() {
    let p = with_native("#include \"v.h\"\nlong long f(void) { return V; }\n");
    p.write("v.h", "#define V 1\n");
    let compiler = SlowCompiler::new(&p);
    assert_eq!(compiler.build(&p, || ()), "1\n");
    let vars = [("PATH", compiler.path.as_str())];
    let _ = fs::remove_file(compiler.gate.with_extension("read"));
    assert_eq!(p.qedc(NATIVE, &vars), "1\n");
    assert!(!compiler.gate.with_extension("read").exists(), "compiled again");
    // A script may pass on any variable.
    assert_eq!(p.qedc(NATIVE, &[vars[0], ("SOME_FLAGS", "-DA")]), "1\n");
    assert!(compiler.gate.with_extension("read").exists(), "found an object of another environment");
}

/// `xcode-select` may put another compiler behind the same front while a build
/// runs. Its objects must not be found once the first compiler is back.
#[cfg(unix)]
#[test]
fn a_compiler_switched_during_the_build_leaves_no_object() {
    use std::os::unix::fs::PermissionsExt;
    let p = with_native("long long f(void) { return V; }\n");
    let bin = p.0 .0.join("bin");
    fs::create_dir(&bin).unwrap();
    let name = if cfg!(target_os = "macos") { "clang" } else { "cc" };
    let real = String::from_utf8(Command::new("sh").args(["-c", &format!("command -v {name}")]).output().unwrap().stdout).unwrap();
    let script = format!(
        "#!/bin/sh\nif [ \"$1\" = --version ]; then cat which; exit; fi\n\
         case \" $* \" in *\" -M \"*) if [ -e switch ]; then rm switch; echo 2 > which; fi;; esac\n\
         exec {} -DV=$(cat which) \"$@\"\n", real.trim(),
    );
    fs::write(bin.join(name), script).unwrap();
    fs::set_permissions(bin.join(name), fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    p.write("which", "1\n");
    p.write("switch", "");
    assert_eq!(p.qedc(NATIVE, &[("PATH", &path)]), "2\n");
    p.write("which", "1\n");
    assert_eq!(p.qedc(NATIVE, &[("PATH", &path)]), "1\n");
}

/// One bit is enough to change what a program does, and the linker sees no bit
/// of the code.
#[test]
fn a_damaged_object_is_never_used() {
    let p = Program::new();
    let first = p.qedc(&["run", "main.qed"], &[]);
    let objects = p.objects();
    let good: Vec<_> = objects.iter().map(|o| fs::read(o).unwrap()).collect();
    let damage: [fn(&mut Vec<u8>); 6] = [
        |b| { let i = b.len() / 3; b[i] ^= 4; },
        |b| { let i = b.len() / 2; b[i..].fill(0); },
        |b| b.truncate(b.len() - 1),
        |b| b.push(0),
        |b| *b.last_mut().unwrap() ^= 1,
        |b| b.clear(),
    ];
    for (n, damage) in damage.iter().enumerate() {
        for (object, bytes) in objects.iter().zip(&good) {
            let mut bytes = bytes.clone();
            damage(&mut bytes);
            fs::write(object, bytes).unwrap();
        }
        assert_eq!(p.qedc(&["run", "main.qed"], &[]), first, "damage {n}");
        for (object, bytes) in objects.iter().zip(&good) {
            assert!(fs::read(object).unwrap() == *bytes, "damage {n}: {object:?} was not replaced");
        }
    }
    // Whole, but the object of something else.
    for i in 0..objects.len() {
        fs::write(&objects[i], &good[(i + 1) % good.len()]).unwrap();
    }
    assert_eq!(p.qedc(&["run", "main.qed"], &[]), first);
}

fn set_age(path: &Path, seconds: i64) {
    let span = std::time::Duration::from_secs(seconds.unsigned_abs());
    let now = std::time::SystemTime::now();
    let time = if seconds < 0 { now + span } else { now - span };
    fs::File::options().append(true).open(path).unwrap().set_modified(time).unwrap();
}

/// The limits of the cache never take away what the build itself uses, and
/// dates in the future do not count as recent use.
#[test]
fn old_files_leave_the_cache_and_new_ones_stay() {
    const DAY: i64 = 24 * 3600;
    for (age, stays) in [(-12 * DAY, false), (0, true), (DAY, true), (31 * DAY, false)] {
        let p = Program::new();
        let first = p.qedc(&["run", "main.qed"], &[]);
        let folder = p.0 .0.join("cache/objects");
        let own = p.objects();
        for i in 0..4100 {
            let file = folder.join(format!("other{i}.o"));
            fs::write(&file, "x").unwrap();
            set_age(&file, age);
        }
        // Found ones are as old as the rest.
        own.iter().for_each(|file| set_age(file, 29 * DAY));
        set_age(&folder.join("evicted"), DAY);
        assert_eq!(p.qedc(&["run", "main.qed"], &[]), first, "{age}");
        assert!(own.iter().all(|file| file.exists()), "{age}: evicted what it used");
        let others = p.objects().len() - own.len();
        if stays {
            assert!((3900..=4000).contains(&others), "{age}: {others}");
        } else {
            assert_eq!(others, 0, "{age}");
        }
    }
}

/// Two files that take up no space but say that they are 1.5 GB long.
#[cfg(unix)]
#[test]
fn the_cache_has_a_limit_in_bytes() {
    let p = Program::new();
    let first = p.qedc(&["run", "main.qed"], &[]);
    let folder = p.0 .0.join("cache/objects");
    for (name, age) in [("older.o", 7200), ("newer.o", 60)] {
        fs::File::create(folder.join(name)).unwrap().set_len(3 << 29).unwrap();
        set_age(&folder.join(name), age);
    }
    set_age(&folder.join("evicted"), 24 * 3600);
    assert_eq!(p.qedc(&["run", "main.qed"], &[]), first);
    assert!(folder.join("newer.o").exists() && !folder.join("older.o").exists());
}

/// Whoever can write to the cache decides what the program does.
#[cfg(unix)]
#[test]
fn a_cache_that_others_can_write_to_is_not_used() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let p = Program::new();
    let first = p.qedc(&["run", "main.qed"], &[]);
    let (root, folder) = (p.0 .0.join("cache"), p.0 .0.join("cache/objects"));
    let mode = |path: &Path| fs::metadata(path).unwrap().mode() & 0o777;
    let set = |path: &Path, mode| fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    assert_eq!((mode(&root), mode(&folder)), (0o700, 0o700));
    assert!(p.objects().iter().all(|o| mode(o) == 0o600));

    for (path, open) in [(&folder, 0o777), (&folder, 0o770), (&root, 0o777), (&folder, 0o1777)] {
        set(path, open);
        let before = p.objects().len();
        p.write("main.qed", &MAIN.replace("shapes.build(3)", &format!("shapes.build({before})")));
        let out = p.output(&["run", "main.qed"], &[]);
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{said}");
        assert_eq!(said.matches("does not use the object cache").count(), 1, "{open:o}: {said}");
        assert!(said.contains(path.to_str().unwrap()), "{said}");
        assert_eq!(p.objects().len(), before, "{open:o}");
        set(path, 0o755);
    }
    p.write("main.qed", MAIN);
    // Like /tmp: others can write there, but not replace what is ours.
    set(&root, 0o1777);
    let out = p.output(&["run", "main.qed"], &[]);
    assert_eq!((String::from_utf8_lossy(&out.stdout).into_owned(), out.stderr.len()), (first.clone(), 0));
    // One open file in a closed folder is compiled again.
    let object = p.objects().remove(0);
    set(&object, 0o666);
    assert_eq!(p.qedc(&["run", "main.qed"], &[]), first);
}

/// The build has its own copies: it does not matter what happens to the cache.
#[test]
fn the_cache_can_go_away_during_a_build() {
    let p = Program::new();
    p.write("native.c", "long long third(long long n) { return n / 3; }");
    p.write("main.qed", &(MAIN.replace("println(ages.len", "println(third(9)); println(ages.len") + "extern fn third(n: int) -> int;\n"));
    let args = &["run", "main.qed", "native.c"];
    let first = p.qedc(args, &[]);
    let done = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            while !done.load(std::sync::atomic::Ordering::Relaxed) {
                let _ = fs::remove_dir_all(p.0 .0.join("cache"));
                std::thread::sleep(std::time::Duration::from_millis(15));
            }
        });
        let results: Vec<_> = (0..12).map(|_| p.output(args, &[])).collect();
        done.store(true, std::sync::atomic::Ordering::Relaxed);
        for out in results {
            assert!(out.status.success(), "{out:?}");
            assert_eq!(String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"), first);
        }
    });
}

/// A header that appears next to the source is found before the one the object
/// was built with, however the directive is written.
#[test]
fn a_nearer_header_is_noticed_behind_every_spelling() {
    let rest = "\nlong long f(void) {\n#ifdef NEAR\n return 2;\n#else\n return 1;\n#endif\n}\n";
    for include in [
        "#include \"limits.h\"", "%:include \"limits.h\"", "#/**/include \"limits.h\"", "/*\n*/#include/**/\"limits.h\"",
        "#inc\\\nlude \"limits.h\"", "#inc\\  \nlude \"limits.h\"", "char c = '\"'; /* \" */\n#include \"limits.h\" // \"",
        "#if __has_inc\\\nlude(\"limits.h\")\n#include \"limits.h\"\n#endif",
    ] {
        let p = with_native(&format!("{include}{rest}"));
        assert_eq!(cached_and_clean(&p), ("1\n".into(), "1\n".into()), "{include}");
        p.write("limits.h", "#define NEAR\n");
        assert_eq!(cached_and_clean(&p), ("2\n".into(), "2\n".into()), "{include}");
    }
}

/// A script or a small front in the place of the compiler is known by its text.
#[cfg(unix)]
#[test]
fn a_changed_compiler_script_compiles_again() {
    use std::os::unix::fs::PermissionsExt;
    let p = with_native("long long f(void) { return VALUE; }\n");
    let bin = p.0 .0.join("bin");
    fs::create_dir(&bin).unwrap();
    let name = if cfg!(target_os = "macos") { "clang" } else { "cc" };
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    let real = if cfg!(target_os = "macos") { "/usr/bin/clang" } else { "/usr/bin/cc" };
    for value in ["1", "2"] {
        let script = bin.join(name);
        fs::write(&script, format!("#!/bin/sh\nexec {real} \"$@\" -DVALUE={value} $MORE\n")).unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
        fs::File::options().append(true).open(&script).unwrap().set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000_000)).unwrap();
        assert_eq!(p.qedc(NATIVE, &[("PATH", &path)]), format!("{value}\n"));
    }
    assert_eq!(p.qedc(NATIVE, &[("PATH", &path), ("MORE", "-UVALUE -DVALUE=3")]), "3\n");
}

/// A function that other units use has a symbol, but one that no C code has.
#[test]
fn c_code_does_not_clash_with_a_unit() {
    let p = Program::new();
    p.write("other.qed", &(OTHER.to_string() + "fn at() -> fn(int) -> int { return shapes.pad20; }\n" + &padding("far", 24)));
    p.write("main.qed", &(MAIN.replace("println(ages.len", "println(other.at() == shapes.pad20, theirs()); println(ages.len")
        + "extern fn theirs() -> int;\n"));
    // The names as the C of the program has them, whatever number the module got.
    let mut c = String::from("long long theirs(void) { return 77; }\n");
    for name in (0..12).flat_map(|n| ["pad20", "PRIMES"].map(|name| format!("q__qed_m{n}_shapes__{name}"))) {
        c.push_str(&format!("long long {name}(long long x) {{ return 77; }}\n"));
    }
    p.write("native.c", &c);
    let run = p.qedc(&["run", "main.qed", "native.c"], &[]);
    p.qedc(&["build", "main.qed", "native.c", "-o", "app.bin"], &[]);
    let whole = Command::new(p.0 .0.join("app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&whole.stdout).replace("\r\n", "\n"), run);
    assert!(run.contains("true 77\n"), "{run}");
}

/// A build that is killed cannot clean up. A later one does it, and leaves
/// alone what a program or a build still uses.
#[cfg(unix)]
#[test]
fn files_of_killed_builds_go_away_and_those_in_use_stay() {
    use std::io::Read;
    let p = Program::new();
    p.write("wait.qed", "import std.io as io;\nfn main() { println(\"up\"); io.flush(); println(io.read_all().len); }\n");
    let temp = p.0 .0.join("temp");
    fs::create_dir(&temp).unwrap();
    let vars = [("TMPDIR", temp.to_str().unwrap())];
    let left = || fs::read_dir(&temp).unwrap().flatten().map(|f| f.file_name().into_string().unwrap()).collect::<std::collections::BTreeSet<_>>();
    let start = || {
        let before = left();
        let mut child = Command::new(env!("CARGO_BIN_EXE_qedc"))
            .current_dir(&p.0 .0).env("QED_CACHE_DIR", p.0 .0.join("cache")).envs(vars)
            .args(["run", "wait.qed"])
            .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped())
            .spawn().unwrap();
        let mut up = [0; 3];
        child.stdout.as_mut().unwrap().read_exact(&mut up).unwrap();
        let new: Vec<_> = left().difference(&before).cloned().collect();
        assert_eq!(new.len(), 1, "{new:?}");
        (child, new.into_iter().next().unwrap())
    };
    let (mut killed, abandoned) = start();
    let (mut running, in_use) = start();
    killed.kill().unwrap();
    killed.wait().unwrap();
    // From an older qedc, and names that only look alike.
    for (name, age) in [(".qed_1_2.o", 100_000), ("qed_exec_1_2", 100_000), (".qed_1_3.o", 60), (".qed_notes", 100_000)] {
        fs::write(temp.join(name), "").unwrap();
        set_age(&temp.join(name), age);
    }
    assert!(left().contains(&abandoned));
    set_age(&p.0 .0.join("cache/objects/evicted"), 24 * 3600);
    p.qedc(&["run", "main.qed"], &vars);
    let wanted = [in_use.as_str(), ".qed_1_3.o", ".qed_notes"].map(String::from);
    assert_eq!(left(), wanted.into_iter().collect());
    drop(running.stdin.take());
    let mut rest = String::new();
    running.stdout.take().unwrap().read_to_string(&mut rest).unwrap();
    assert!(running.wait().unwrap().success());
    assert_eq!((rest.as_str(), left().contains(&in_use)), ("0\n", false));
}
