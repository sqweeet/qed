use super::*;

#[test]
fn test_json_nodes_and_writer() {
    let src = r#"import std.json;

fn copy_node(d: *json.Document, node: int, w: *json.Writer) {
    if d.is_object(node) {
        w.begin_object();
        for (let m = d.first(node); m >= 0; m = d.next(m)) {
            let key = d.key(m);
            w.key(key);
            copy_node(d, m, w);
        }
        w.end_object();
    } else if d.is_array(node) {
        w.begin_array();
        for (let m = d.first(node); m >= 0; m = d.next(m)) { copy_node(d, m, w); }
        w.end_array();
    } else if d.is_text(node) {
        let text = d.text_at(node, "");
        w.text(text);
    } else if d.is_number(node) {
        w.number(d.number_at(node, 0.0));
    } else if d.is_boolean(node) {
        w.boolean(d.boolean_at(node, false));
    } else {
        w.null_value();
    }
}

fn main() -> int {
    let d = json.parse(" {\"users\": [{\"name\": \"Аня\", \"id\": 7}, {\"id\": 8, \"n\\u0061me\": \"b\\n\\ud83d\\ude00\"}], \"on\": true, \"x\": -1.5e3, \"none\": null, \"e\": [], \"o\": {}} ");
    println(d.ok(), d.count(d.root), d.count(d.find("/on")));
    let users = d.member(d.root, "users");
    for (let u = d.first(users); u >= 0; u = d.next(u)) {
        let name = d.text_at(d.member(u, "name"), "?");
        println(name, d.integer_at(d.member(u, "id"), 0), d.text_is(d.member(u, "name"), "Аня"));
    }
    let second = d.item(users, 1);
    let key = d.key(d.next(d.first(second)));
    println(key, d.key_is(d.next(d.first(second)), "name"), d.item(users, 2), d.item(users, -1), d.item(d.root, 0));

    // A missing node flows through every getter.
    let none = d.member(d.member(d.root, "nobody"), "name");
    let text = d.text_at(none, "-");
    let no_key = d.key(none);
    println(none, d.first(none), d.next(none), d.count(none), d.integer_at(none, 5), text, no_key == "", d.is_null_at(none));
    println(d.integer_at(9999, 6), d.next(9999), d.key_is(d.root, ""));

    let w = json.new_writer();
    copy_node(d, d.root, w);
    let out = w.to_str();
    println(out);

    let v = json.new_writer();
    v.begin_array();
    v.integer(-9223372036854775807 - 1);
    v.number(0.1);
    v.number(1.0 / 0.0);
    v.raw("{\"a\":1}");
    v.text("tab\t quote\" slash\\ жук");
    v.end_array();
    let list = v.to_str();
    println(list);
    return 0;
}
"#;
    assert_eq!(run_std("json_nodes", src), "\
true 6 -1\nАня 7 true\nb\n😀 8 false\nname true -1 -1 -1\n\
-1 -1 -1 -1 5 - true false\n6 -1 false\n\
{\"users\":[{\"name\":\"Аня\",\"id\":7},{\"id\":8,\"name\":\"b\\n😀\"}],\"on\":true,\"x\":-1500,\"none\":null,\"e\":[],\"o\":{}}\n\
[-9223372036854775808,0.1,null,{\"a\":1},\"tab\\t quote\\\" slash\\\\ жук\"]\n");
}

#[test]
fn test_json_rejects_broken_documents() {
    let src = r#"import std.json;
import std.io;
import std.option { Option };
fn main() -> int {
    while true {
        match io.next_line() {
            Option.Some(line) => {
                let text = f"{line}";
                let d = json.parse(text);
                println(d.ok(), d.error);
            }
            Option.None => { break; }
        }
    }
    return 0;
}
"#;
    let deep = |n: usize| format!("{}{}", "[".repeat(n), "]".repeat(n));
    let many_keys = |last: &str| {
        let keys: Vec<String> = (0..20).map(|i| format!("\"k{i}\":{i}")).collect();
        format!("{{{},\"{last}\":0}}", keys.join(","))
    };
    let invalid = "false invalid_json";
    let cases: Vec<(String, &str)> = vec![
        ("0".into(), "true "),
        ("\"\\u00e9\\ud83d\\ude00\"".into(), "true "),
        ("[-0, 0.5e-3, 1E+2]".into(), "true "),
        (deep(64), "true "),
        (many_keys("k20"), "true "),
        ("".into(), invalid),
        ("[".into(), invalid),
        ("[1,]".into(), invalid),
        ("[,1]".into(), invalid),
        ("[1 2]".into(), invalid),
        ("[1}".into(), invalid),
        ("{\"a\":1,}".into(), invalid),
        ("{\"a\" 1}".into(), invalid),
        ("{a:1}".into(), invalid),
        ("{\"a\"}".into(), invalid),
        ("1 1".into(), invalid),
        ("]".into(), invalid),
        ("01".into(), invalid),
        ("1.".into(), invalid),
        (".5".into(), invalid),
        ("-".into(), invalid),
        ("1e".into(), invalid),
        ("+1".into(), invalid),
        ("tru".into(), invalid),
        ("nul".into(), invalid),
        ("NaN".into(), invalid),
        ("\"a".into(), invalid),
        ("\"\t\"".into(), invalid),
        ("\"\\x\"".into(), invalid),
        ("\"\\u12\"".into(), invalid),
        ("\"\\u0000\"".into(), invalid),
        ("\"\\ud83d\"".into(), invalid),
        ("\"\\ud83d\\u0041\"".into(), invalid),
        ("\"\\ude00\"".into(), invalid),
        (deep(65), "false too_deep"),
        ("{\"a\":1,\"\\u0061\":2}".into(), "false duplicate_key"),
        (many_keys("k3"), "false duplicate_key"),
        (many_keys("\\u006b3"), "false duplicate_key"),
    ];
    let input: String = cases.iter().map(|(text, _)| format!("{text}\n")).collect();
    let out = run_std_with("json_broken", src, VerifyMode::Strict, &[], &input);
    let lines: Vec<&str> = out.split('\n').collect();
    assert_eq!(lines.len(), cases.len() + 1, "{out}");
    for ((text, expected), line) in cases.iter().zip(lines) {
        assert_eq!(&line, expected, "{text}");
    }
}

/// audit app-speed/json-access-quadratic-and-cap: 4.6 MB were refused, and every
/// path walked its array from the start: 30 500 rows took 1.7 s, so the rows
/// below would have taken minutes.
#[test]
fn test_json_reads_a_large_array_in_linear_time() {
    let src = r#"import std.json;
import std.fs;
fn main(argc: int, argv: *str) -> int {
    let text = fs.read_file(argv[1]);
    let d = json.parse(text);
    println(d.ok(), text.len > 4194304);
    let n = d.length("");
    let by_path = 0.0;
    for i in 0..n { by_path += d.number(f"/{i}/score", 0.0); }
    let by_node = 0.0;
    for (let row = d.first(d.root); row >= 0; row = d.next(row)) {
        by_node += d.number_at(d.member(row, "score"), 0.0);
    }
    println(n, by_path == by_node, d.number("/3/score", 0.0), d.integer(f"/{n - 1}/id", 0), d.integer("/0/id", -1));
    return 0;
}
"#;
    let rows: Vec<String> = (0..300_000)
        .map(|i| format!("{{\"id\": {i}, \"name\": \"user{i}\", \"score\": {}.25}}", i % 100))
        .collect();
    let dir = TestDir(temp_test_dir("json_large_data"));
    let file = dir.0.join("rows.json");
    fs::write(&file, format!("[{}]", rows.join(", "))).unwrap();
    let start = std::time::Instant::now();
    let out = run_std_with("json_large", src, VerifyMode::Strict, &[file.to_str().unwrap()], "");
    assert_eq!(out, "true true\n300000 true 3.25 299999 0\n");
    assert!(start.elapsed().as_secs() < 60, "took {:?}", start.elapsed());
}

/// audit app-speed: one number in seven differed from strtod in the last digit.
#[test]
fn test_json_numbers_are_exact() {
    let src = r#"import std.json;
import std.io;
import std.option { Option };
extern fn strtod(text: str, end: ptr) -> float;
fn main() -> int {
    let count = 0;
    let wrong = 0;
    while true {
        match io.next_line() {
            Option.Some(line) => {
                let text = f"{line}";
                let d = json.parse(text);
                count += 1;
                if d.number("", -7.0) != strtod(text, null) { wrong += 1; println("wrong", text); }
            }
            Option.None => { break; }
        }
    }
    println(count, wrong);
    return 0;
}
"#;
    let mut lines: Vec<String> = [
        "0", "-0", "0.1", "0.3", "2.5e-3", "9007199254740992", "9007199254740993", "9007199254740993e1",
        "1e22", "1e23", "123456789012345678", "1234567890123456789", "0.1234567890123456789012345",
        "2.2250738585072011e-308", "4.9e-324", "1.7976931348623157e308", "1e-400", "179769313486231570e291",
        "8.5e-22", "8.5e-23", "0.000000000000000000000000000001", "100000000000000000000000",
    ].iter().map(|s| s.to_string()).collect();
    let mut x: u64 = 88172645463325252;
    for i in 0..30_000 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        lines.push(match i % 4 {
            0 => format!("{}.{}", x & 1023, (x >> 12) & 0xFFFF_FFFF),
            1 => format!("{}e{}", x >> 12, (x % 60) as i64 - 30),
            2 => format!("-{}.{}e-{}", x % 10, x >> 20, x % 300),
            _ => format!("{x}"),
        });
    }
    let input = lines.join("\n");
    let out = run_std_with("json_numbers", src, VerifyMode::Strict, &[], &input);
    assert_eq!(out, format!("{} 0\n", lines.len()));
}

/// Only the last array was remembered, so a loop inside a loop walked the
/// outer array again for every inner item: 1000 x 1000 numbers took 1.7 s.
#[test]
fn test_json_reads_nested_arrays_by_path_in_linear_time() {
    let src = r#"import std.json;
import std.strbuf { new_strbuf };
fn main() -> int {
    let n = 1500;
    let b = new_strbuf();
    b.append("{\"rows\":[");
    for y in 0..n {
        if y > 0 { b.append(","); }
        b.append("[");
        for x in 0..n { if x > 0 { b.append(","); } b.append_int((y * 7 + x) % 10); }
        b.append("]");
    }
    b.append("]}");
    let d = json.parse(b.finish());
    let wrong = 0;
    for y in 0..n { for x in 0..n { if d.integer(f"/rows/{y}/{x}", -1) != (y * 7 + x) % 10 { wrong += 1; } } }
    println(d.ok(), wrong);
    // Any order gives the same items, also with more arrays than are remembered.
    let rows = d.find("/rows");
    for i in 0..20000 {
        let y = i * 7919 % 23;
        let x = i * 104729 % n;
        if d.integer_at(d.item(d.item(rows, y), x), -1) != (y * 7 + x) % 10 { wrong += 1; }
    }
    println(wrong, d.item(rows, n), d.item(rows, 0) == d.first(rows));
    return 0;
}
"#;
    let start = std::time::Instant::now();
    assert_eq!(run_std("json_nested", src), "true 0\n0 -1 true\n");
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}
