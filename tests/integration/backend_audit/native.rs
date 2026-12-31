//! Native files: optimization and the object cache.
use super::*;

pub(super) struct Project {
    pub(super) dir: TestDir,
}

impl Project {
    pub(super) fn new(name: &str, files: &[(&str, &str)]) -> Self {
        let project = Project { dir: TestDir(temp_test_dir(name)) };
        for (file, text) in files {
            project.write(file, text);
        }
        project
    }

    pub(super) fn write(&self, file: &str, text: &str) {
        let path = self.dir.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, text).unwrap();
        // The cache skips files that change while a build runs.
        let old = std::time::SystemTime::now() - std::time::Duration::from_secs(5);
        fs::File::options().append(true).open(&path).unwrap().set_modified(old).unwrap();
    }

    pub(super) fn run(&self, args: &[&str]) -> String {
        self.run_with(args, &[])
    }

    pub(super) fn run_with(&self, args: &[&str], vars: &[(&str, &str)]) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_qedc"))
            .current_dir(&self.dir.0)
            .env_remove("CPATH")
            .env("QED_CACHE_DIR", self.dir.0.join("cache"))
            .envs(vars.iter().copied())
            .arg("run")
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        String::from_utf8_lossy(&out.stdout).trim_end().to_string()
    }

    pub(super) fn objects(&self) -> usize {
        let Ok(files) = fs::read_dir(self.dir.0.join("cache/objects")) else { return 0 };
        files.flatten().filter(|f| f.path().extension().is_some_and(|e| e == "o")).count()
    }
}

pub(super) const MAIN: &str = "extern fn value() -> i32; fn main() { println(value()); }";

#[test]
fn cached_objects_follow_every_input() {
    let p = Project::new("object_cache", &[
        ("main.qed", MAIN),
        ("src/value.c", "#include \"a.h\"\n#include <limits.h>\nint value(void) { return A; }"),
        ("src/a.h", "#include \"sub/b.h\"\n#define A (B + 1)"),
        ("src/sub/b.h", "#define B 1"),
    ]);
    let run = || p.run(&["main.qed", "src/value.c"]);
    assert_eq!(run(), "2");
    let first = p.objects();
    assert!(first >= 1);
    assert_eq!(run(), "2");
    assert_eq!(p.objects(), first, "an unchanged file was compiled again");

    p.write("src/sub/b.h", "#define B 41");
    assert_eq!(run(), "42", "stale after a change of a nested header");
    p.write("src/value.c", "#include \"a.h\"\nint value(void) { return A * 2; }");
    assert_eq!(run(), "84", "stale after a change of the source");
    p.write("src/sub/b.h", "#define B 1");
    assert_eq!(run(), "4");
    assert_eq!(p.run(&["main.qed", "src/value.c", "--safe"]), "4");
}

#[test]
fn a_new_header_can_take_the_place_of_a_system_header() {
    let p = Project::new("shadowed_header", &[
        ("main.qed", MAIN),
        ("value.c", "#include \"limits.h\"\n#ifdef MINE\nint value(void) { return MINE; }\n#else\nint value(void) { return INT_MAX > 0; }\n#endif"),
    ]);
    assert_eq!(p.run(&["main.qed", "value.c"]), "1");
    p.write("limits.h", "#define MINE 7");
    assert_eq!(p.run(&["main.qed", "value.c"]), "7");
}

#[test]
fn files_that_cannot_be_tracked_are_not_cached() {
    let p = Project::new("untracked", &[
        ("main.qed", MAIN),
        ("value.c", "#if __has_include(\"extra.h\")\n#include \"extra.h\"\n#else\n#define V 1\n#endif\nint value(void) { return V; }"),
    ]);
    assert_eq!(p.run(&["main.qed", "value.c"]), "1");
    let runtime = p.objects();
    p.write("extra.h", "#define V 2");
    assert_eq!(p.run(&["main.qed", "value.c"]), "2");
    fs::remove_file(p.dir.0.join("extra.h")).unwrap();
    assert_eq!(p.run(&["main.qed", "value.c"]), "1");
    // Data that the assembler reads is not in the list of the compiler, and
    // the time of a build is new in every build.
    p.write("value.bin", "\u{5}");
    p.write("value.c", "\
#ifdef __APPLE__
#define NAME \"_value_data\"
#else
#define NAME \"value_data\"
#endif
__asm__(\".data\\n.globl \" NAME \"\\n\" NAME \": .incbin \\\"value.bin\\\"\\n.text\\n\");
extern const unsigned char value_data[];
int value(void) { return value_data[0]; }");
    assert_eq!(p.run(&["main.qed", "value.c"]), "5");
    p.write("value.bin", "\u{6}");
    assert_eq!(p.run(&["main.qed", "value.c"]), "6");
    p.write("value.c", "#include \"stamp.h\"\nint value(void) { return sizeof STAMP; }");
    p.write("stamp.h", "#define STAMP __DATE__ __TIME__");
    assert_eq!(p.run(&["main.qed", "value.c"]), "20");
    assert_eq!(p.objects(), runtime);
}

#[test]
fn search_path_variables_turn_the_cache_off() {
    let p = Project::new("search_path", &[
        ("main.qed", MAIN),
        ("value.c", "#include <chosen.h>\nint value(void) { return CHOSEN; }"),
        ("one/chosen.h", "#define CHOSEN 1"),
        ("two/chosen.h", "#define CHOSEN 2"),
    ]);
    let run = |dir: &str| p.run_with(&["main.qed", "value.c"], &[("CPATH", dir)]);
    assert_eq!(run("one"), "1");
    assert_eq!(run("two"), "2");
    assert_eq!(p.objects(), 0);
    // make and python3 from Apple set this default for all their children.
    p.write("value.c", "int value(void) { return 3; }");
    assert_eq!(run("/usr/local/include"), "3");
    assert!(p.objects() > 0);
}

#[test]
fn native_files_are_optimized_and_errors_name_the_file() {
    let p = Project::new("native_flags", &[
        ("main.qed", MAIN),
        ("value.c", "#ifndef __OPTIMIZE__\n#error not optimized\n#endif\nint value(void) { return 3; }"),
        ("other file.c", "int other(void) { return 4; }"),
        ("broken.c", "int broken(void) { return missing_name; }"),
    ]);
    assert_eq!(p.run(&["main.qed", "value.c", "other file.c"]), "3");
    assert_eq!(p.run(&["main.qed", "value.c", "other file.c", "--safe"]), "3");
    let out = Command::new(env!("CARGO_BIN_EXE_qedc"))
        .current_dir(&p.dir.0)
        .env("QED_CACHE_DIR", p.dir.0.join("cache"))
        .args(["run", "main.qed", "value.c", "broken.c"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(text.contains("E0502") && text.contains("broken.c") && text.contains("missing_name"), "{text}");
}
