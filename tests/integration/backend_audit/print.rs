//! Text output is the same on every backend.
use super::*;

#[test]
fn floats_print_the_shortest_text_that_reads_back() {
    check_all("float_text", r#"
fn id(x: float) -> float { return x; }
fn main() {
    let z = id(0.0);
    println(0.1 + 0.2, id(1.0), 1.5, 100.0, 1.0 / 3.0, 2.0 / 3.0, 4.35, 1234567.0, 123456789.125);
    println(1e15, 9999999999999998.0, 1e16, 1.5e16, 1e21, 1e100, 1.7976931348623157e308);
    println(0.001, 0.0001, 0.00012345, 0.00009999, 2.5e-7, 5e-324, 2.2250738585072014e-308);
    println(z, -z, -1.5, -1e-9, 1.0 / z, -1.0 / z, z / z);
    println(f"{0.1 + 0.2} {1e16} {-z}", [0.1, 1.0, 1e-5]);
}
"#, "\
0.30000000000000004 1 1.5 100 0.3333333333333333 0.6666666666666666 4.35 1234567 123456789.125
1000000000000000 9999999999999998 1e+16 1.5e+16 1e+21 1e+100 1.7976931348623157e+308
0.001 0.0001 0.00012345 9.999e-05 2.5e-07 5e-324 2.2250738585072014e-308
0 -0 -1.5 -1e-09 inf -inf nan
0.30000000000000004 1e+16 -0 [0.1, 1, 1e-05]
");
}

/// Digits and power of ten of a decimal, without zeros at the ends.
fn decimal(text: &str) -> (String, i32) {
    let (mantissa, exponent) = text.split_once('e').unwrap_or((text, "0"));
    let (whole, part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{part}");
    let digits = digits.trim_start_matches('0');
    let kept = digits.trim_end_matches('0');
    let exponent: i32 = exponent.parse().unwrap();
    (kept.into(), exponent - part.len() as i32 + (digits.len() - kept.len()) as i32)
}

#[test]
fn random_floats_match_the_shortest_decimal() {
    let dir = TestDir(temp_test_dir("float_random"));
    fs::write(dir.0.join("main.qed"), r#"
fn show(bits: int) {
    let cell = make int[1];
    cell[0] = bits;
    let x = cell.ptr as *float;
    println(bits, x[0]);
}
fn main() {
    let x = 88172645463325252;
    for i in 0..20000 {
        x = x ^ (x << 13);
        x = x ^ ((x >> 7) & 0x1ffffffffffffff);
        x = x ^ (x << 17);
        show(x & 0x7fffffffffffffff);
    }
    // Powers of two and their neighbours have the tightest intervals.
    for e in 0..2047 {
        for d in 0..3 { let bits = (e << 52) + d - 1; if bits > 0 { show(bits); } }
    }
}
"#).unwrap();
    let (code, out) = compile_and_run(&dir.0, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    let mut checked = 0;
    for line in out.lines() {
        let (bits, text) = line.split_once(' ').unwrap();
        let x = f64::from_bits(bits.parse().unwrap());
        if !x.is_finite() {
            continue;
        }
        assert_eq!(text.parse::<f64>().unwrap(), x, "{line}");
        // Rust rounds an exact tie up, the runtime to even. Both read back.
        let (ours, rust) = (decimal(text), decimal(&format!("{x:e}")));
        assert_eq!((ours.0.len(), ours.1), (rust.0.len(), rust.1), "{line}");
        checked += 1;
    }
    assert!(checked > 25000, "{checked}");
}

#[test]
fn format_strings_lay_values_out() {
    check_all("format_layout", r#"
enum Color { Red, Green }
struct P { x: float; }
fn id(x: float) -> float { return x; }
fn main() {
    let x = 3.14159; let n = 42; let s = "héy"; let b = true; let p = P { x: 2.5 };
    println(f"[{x:.2}] [{x:8.2}] [{x:<8.2}] [{x:08.2}] [{-x:08.2}] [{x:.0}] [{x:12}] [{1e300:.1}]".len > 300);
    println(f"[{x:.2}] [{x:8.2}] [{x:<8.2}] [{x:08.2}] [{-x:08.2}] [{x:.0}] [{x:12}]");
    println(f"[{n:5}] [{n:<5}] [{n:>5}] [{n:05}] [{-n:05}] [{n:1}] [{7 as u8:3}] [{Color.Green:3}]");
    println(f"[{s:<10}] [{s:>10}] [{s:5}] [{s:2}] [{b:6}] [{b:>6}] [{"lit":>5}]");
    println(f"[{ p.x : .1 }] [{[1, 2][1]:3}] [{0.5:.3}] [{2.5:.0}] [{1.0 / id(0.0):6}] [{id(0.0) / id(0.0):06.1}]");
    println(f"100%{n}%% {{}} %d", "%s 50%");
    arena { println(f"{n:>4}|{x:.3}"); }
}
"#.replace("\"lit\"", "s + s").as_str(), "\
true
[3.14] [    3.14] [3.14    ] [00003.14] [-0003.14] [3] [     3.14159]
[   42] [42   ] [   42] [00042] [-0042] [42] [  7] [Green]
[héy       ] [       héy] [héy  ] [héy] [true  ] [  true] [héyhéy]
[2.5] [  2] [0.500] [2] [   inf] [   nan]
100%42%% {} %d %s 50%
  42|3.142
");
}

#[test]
fn wrong_layouts_are_rejected() {
    let cases = [
        ("f\"{n:}\"", "E0229"),
        ("f\"{n:y}\"", "E0229"),
        ("f\"{n:xx}\"", "E0229"),
        ("f\"{x:x}\"", "E0301"),
        ("f\"{n:,}\"", "E0301"),
        ("f\"{p:x}\"", "E0301"),
        ("f\"{n:0}\"", "E0229"),
        ("f\"{n:<05}\"", "E0229"),
        ("f\"{n:1000}\"", "E0229"),
        ("f\"{x:.}\"", "E0229"),
        ("f\"{n:.2}\"", "E0301"),
        ("f\"{s:05}\"", "E0301"),
        ("f\"{a:5}\"", "E0301"),
        ("f\"{p:03}\"", "E0301"),
    ];
    for (text, code) in cases {
        let dir = TestDir(temp_test_dir("layout_rejects"));
        let source = format!(
            "struct P {{ x: int; }}\nfn main() {{\n    let n = 1; let x = 1.5; let s = \"a\"; let a = [1]; let p = P {{ x: 1 }};\n    println({text});\n}}\n"
        );
        fs::write(dir.0.join("main.qed"), &source).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, false).unwrap_err().to_string();
        assert!(err.contains(code) && err.contains(":4:"), "{text}\n{err}");
    }
}

#[test]
fn slices_print_their_elements() {
    check_all("slice_text", r#"
enum Color { Red, Green }
fn main() {
    println([1, -2, 3], [1.5, 2.0], [true, false], make u8[3], make int[0], [Color.Green]);
    println(["a", "b\"c\\\n"], f"{[1, 2]}!");
}
"#, "[1, -2, 3] [1.5, 2] [true, false] [0, 0, 0] [] [Green]\n[\"a\", \"b\\\"c\\\\\\n\"] [1, 2]!\n");
}

#[test]
fn arguments_are_evaluated_before_the_line_is_written() {
    check_all("print_order", r#"
struct Counter { n: int; }
fn next(c: *Counter) -> int { c.n += 1; print("<"); return c.n; }
fn word(c: *Counter) -> str { return f"w{next(c)}"; }
fn main() {
    let c = new Counter { n: 0 };
    println(c.n, next(c), c.n, word(c), c.n, word(c));
    println(f"{c.n} {next(c)} {c.n}");
}
"#, "<<<0 1 1 w2 2 w3\n<3 4 4\n");
}

#[test]
fn output_keeps_its_order_with_c_and_stderr_is_separate() {
    let dir = TestDir(temp_test_dir("print_c"));
    fs::write(dir.0.join("main.qed"), r#"
extern fn c_say(n: i32);
fn main() {
    print("a", 1);
    c_say(2);
    println("b", 1.5);
    eprintln("oops", 0.5, "%");
    eprint("x");
    eprint(1);
    c_say(3);
    println();
}
"#).unwrap();
    fs::write(dir.0.join("say.c"), "#include <stdio.h>\nvoid c_say(int n) { printf(\"[%d]\", n); }\n").unwrap();
    for (mode, mut opts) in modes() {
        opts.extra_c_files = vec![dir.0.join("say.c")];
        let bin = bin_path(&dir.0, "app");
        qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &opts).unwrap();
        let out = Command::new(&bin).output().unwrap();
        let text = |b: &[u8]| String::from_utf8_lossy(b).replace("\r\n", "\n");
        assert_eq!(text(&out.stdout), "a 1[2]b 1.5\n[3]\n", "{mode}");
        assert_eq!(text(&out.stderr), "oops 0.5 %\nx1", "{mode}");
    }
}

#[test]
fn programs_may_define_their_own_eprintln() {
    check_all("own_eprintln", r#"
fn eprintln(s: str) { println("mine:", s); }
fn main() { eprintln("hi"); }
"#, "mine: hi\n");
}

#[test]
fn long_lines_and_null_strings() {
    check_all("long_lines", r#"
fn main() {
    let s = "0123456789";
    for i in 0..8 { s = s + s; }
    println(s.len, f"{s}{1}".len, f"{1:900}{2:900}".len);
    println(s, 1);
    let none: str = null;
    println(none, 1);
}
"#, &format!("2560 2561 1800\n{} 1\n 1\n", "0123456789".repeat(256)));
}

/// `make str[n]` and C functions give null strings.
#[test]
fn a_null_string_is_an_empty_text() {
    check_all("null_text", r#"
struct P { name: str; }
fn pick(n: int, a: str, b: str) -> str { if n > 1 { return a; } return b; }
fn kind(s: str) -> str { return match s { "" => "empty", "x" => "x", _ => "other" }; }
fn main(argc: int, argv: *str) {
    let names = make str[2];
    names[1] = "x";
    println(names, names[0].len, names[1].len, f"{names:,}");
    let s = pick(argc, "y", names[0]);
    println("[", s, "]", f"[{s}] [{s:?}] [{s:3}] {s.len}", s + "a" + s + "b");
    println(s == null, s == "", s != "", s == names[0], s == names[1], names[1] == s, "" == s, kind(s), kind(names[1]));
    println(new P { name: s }, s.trim() == s, s.contains("x"), s.contains(""), s.starts_with(""), s.starts_with("x"));
    println("x".contains(s), "xy".rfind(s), s.rfind("x"), "x".starts_with(s), "x".ends_with(s), s.find("x"));
    println(s.upper().len, s.split(",").len, s.split("--").len, s.lines().len, s.words().len, s.is_empty(), s.to_int());
    println(s.replace("a", "b") == "", "a-b".replace("-", s), s.repeat(3) == "", s.count("ab"), s.compare("a"), s[0..0] == "");
    println(s.parse_int(), s.slice(0, 5) == "", ["a", "b"][..].len, s.to_float());
}
"#, "[null, \"x\"] 0 1 , x\n[  ] [] [null] [   ] 0 ab\ntrue true false true false false true empty x\n\
        P { name: null } true false true true false\ntrue 2 -1 true true -1\n0 1 1 0 0 true 0\n\
        true ab true 0 -1 true\nErr(Empty) true 2 0\n");
}
