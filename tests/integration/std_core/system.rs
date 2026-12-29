use super::*;

/// audit project-systems/strict-projects-cannot-import-json: std.json and
/// std.url broke every --strict project that imported them, and a user cannot
/// fix std. The list comes from the directory, so new modules are covered.
#[test]
fn test_every_std_module_is_proven_in_strict_mode() {
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
    let mut modules: Vec<String> = fs::read_dir(std_dir)
        .unwrap()
        .filter_map(|entry| entry.unwrap().path().file_stem()?.to_str().map(String::from))
        .collect();
    modules.sort();
    assert!(modules.len() >= 24, "{modules:?}");
    let imports: String = modules.iter().map(|m| format!("import std.{m};\n")).collect();
    // Generic code is only checked for the types it is used with.
    let body = r#"
struct Item { own name: str; id: int; }
fn by_id(a: *Item, b: *Item) -> int { return a.id - b.id; }
fn up(a: int, b: int) -> int { return a - b; }

fn main() -> int {
    let ints = [3, 1, 2];
    let floats = [2.0, 1.0];
    let bytes_ = [2 as u8, 1 as u8];
    sort.sort<int>(ints);
    sort.sort<float>(floats);
    sort.sort<u8>(bytes_);
    sort.sort_by<int>(ints, up);
    sort.reverse<int>(ints);
    println(sort.is_sorted<int>(ints), sort.lower_bound<int>(ints, 1), sort.binary_search<int>(ints, 9), sort.min<int>(ints), sort.max<float>(floats));

    let numbers = vec.from_slice<int>(ints);
    vec.extend_slice<int>(numbers, ints);
    sort.sort_vec<int>(numbers);
    sort.sort_vec_by<int>(numbers, up);
    if numbers.len > 0 { println(sort.min_vec<int>(numbers), sort.max_vec<int>(numbers)); }
    println(numbers.len, vec.index_of<int>(numbers, 3), vec.contains<int>(numbers, 8), sort.lower_bound_vec<int>(numbers, 2), sort.binary_search_vec<int>(numbers, 7));

    let words = vec.with_capacity<str>(4);
    words.push("b");
    words.push("a");
    sort.sort_strings(words);
    println(str.join(words, ","));

    let items = vec.new_vec<*Item>();
    items.push(new Item { name: f"x{1}", id: 2 });
    items.push(new Item { name: f"y{2}", id: 1 });
    sort.sort_vec_by<*Item>(items, by_id);
    for item in items { println(item.name); }

    let counts = map.new_map<str, int>();
    map.add<str>(counts, "k", 2);
    counts.set_at(counts.find("k"), 5);
    let names = map.keys<str, int>(counts);
    let totals = map.values<str, int>(counts);
    println(names.len, totals.len, counts.at("k"), counts.get_or("z", -1), counts.remove("k"), counts.is_empty());
    let owners = map.map_with_capacity<int, *Item>(10);
    owners.insert(1, new Item { name: f"z{3}", id: 3 });
    println(owners.at(1).name);
    let seen = set.new_set<int>();
    seen.insert(4);
    let list = set.items<int>(seen);
    println(list.len, seen.contains(4));
    return 0;
}
"#;
    let out = run_std("strict_modules", &format!("{imports}{body}"));
    assert_eq!(out, "false 0 -1 1 2\n1 3\n6 4 false 2 -1\na,b\ny2\nx1\n1 1 5 -1 true true\nz3\n1 true\n");
}

#[test]
fn test_os_arguments_and_environment() {
    let src = r#"import std.os;
import std.option { Option };
fn show(name: str) {
    match os.env(name) { Option.Some(v) => { println(f"<{v}>"); } Option.None => { println("none"); } }
}
fn main(argc: int, argv: *str) -> int {
    let args = os.args();
    println(args.len, args.len == argc - 1);
    for a in args { println(f"<{a}>"); }
    println(os.set_env("QED_TEST_VAR", "жук = 1"), os.set_env("A=B", "x"), os.set_env("", "x"));
    show("QED_TEST_VAR");
    println(os.unset_env("QED_TEST_VAR"), os.getenv_or("QED_TEST_VAR", "gone"));
    show("QED_TEST_VAR");
    let here = os.cwd();
    println(here.len > 0, os.set_cwd("/no/such/dir"), os.set_cwd(argv[1]));
    let there = os.cwd();
    println(there.len > 0);
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("os_cwd"));
    let path = dir.0.to_str().unwrap();
    // leaks(1) on macOS cannot pass text beyond ASCII on, so this one is only run.
    fs::write(dir.0.join("main.qed"), src).unwrap();
    let bin = build_std(&dir.0, "args", VerifyMode::Strict, true);
    let rest = "true false false\n<жук = 1>\ntrue gone\nnone\ntrue false true\ntrue\n";
    assert_eq!(capture(&bin, &[path, "a b", "", "\"q\"\\"], ""), format!("4 true\n<{path}>\n<a b>\n<>\n<\"q\"\\>\n{rest}"));
    #[cfg(unix)]
    assert_eq!(capture(&bin, &[path, "жук"], ""), format!("2 true\n<{path}>\n<жук>\n{rest}"));
    leaks::assert_no_leaks_with("os_args", &bin, &[path, "x"], "");
}

#[cfg(unix)]
#[test]
fn test_os_runs_programs_and_collects_their_output() {
    let src = r#"import std.os;
import std.result { Result };
import std.vec { Vec, new_vec };
import std.str as str;

fn show(name: str, r: Result<*os.Output, os.RunError>) {
    match r {
        Result.Ok(o) => { println(name, o.status, o.ok(), f"[{o.out}]"); }
        Result.Err(e) => {
            match e {
                os.RunError.NotFound => { println(name, "not found"); }
                os.RunError.Denied => { println(name, "denied"); }
                os.RunError.Failed => { println(name, "failed"); }
            }
        }
    }
}

fn main() -> int {
    os.set_env("QED_TEST_CHILD", "inherited");
    show("shell", os.run(["sh", "-c", "echo out; echo $QED_TEST_CHILD; exit 3"]));
    show("args", os.run(["printf", "%s|", "a b", "", "$HOME", "\"q\"", "жук"]));
    show("stderr", os.run(["sh", "-c", "echo hidden >&2"]));
    match os.run(["sh", "-c", "echo oops >&2"]) {
        Result.Ok(o) => { println(str.ends_with(o.err, "oops\n")); }
        Result.Err(e) => { println("failed"); }
    }
    show("missing", os.run(["no-such-program-qed"]));
    show("directory", os.run(["/"]));
    show("nothing", os.run(make str[0]));
    show("signal", os.run(["sh", "-c", "kill -TERM $$"]));
    show("empty input", os.run(["cat"]));

    // More than a pipe holds in both directions at once.
    let big = str.repeat("0123456789", 200000);
    let cat = new_vec<str>();
    cat.push("cat");
    match os.run_vec(cat, big) {
        Result.Ok(o) => { println(o.out.len, str.compare(o.out, big)); }
        Result.Err(e) => { println("failed"); }
    }
    let deaf = new_vec<str>();
    deaf.push("true");
    show("ignores input", os.run_vec(deaf, big));
    return 0;
}
"#;
    assert_eq!(run_std("os_run", src), "\
shell 3 false [out\ninherited\n]\nargs 0 true [a b||$HOME|\"q\"|жук|]\nstderr 0 true []\ntrue\n\
missing not found\ndirectory denied\nnothing not found\nsignal 143 false []\nempty input 0 true []\n\
2000000 0\nignores input 0 true []\n");
}
