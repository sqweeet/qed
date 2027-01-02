//! `a[start..end]`, and the methods of `str`.

use super::*;

const PRELUDE: &str = r#"
import std.vec { Vec, new_vec };
struct N { v: int; }
fn say(n: int) -> int { print(n, ""); return n; }
fn made() -> int[] { print("made "); return [1, 2, 3, 4]; }
fn sum(a: int[]) -> int { let t = 0; for x in a { t += x; } return t; }
fn cut(a: int[], lo: int, hi: int) -> int[] { return a[lo..hi]; }
fn cut_text(s: str, lo: int, hi: int) -> str { return s[lo..hi]; }
"#;

#[test]
fn ranges_copy_a_part() {
    backend_audit::check_all("ranges", &(PRELUDE.to_string() + r#"
fn main() {
    let a = [1, 2, 3, 4];
    println(a[1..3], a[..2], a[2..], a[..], a[1..=2], a[4..].len);
    println(a[1..][1..][0], sum(a[..a.len / 2]) * sum(a[a.len / 2..]));
    for x in a[1..3] { print(x, ""); }
    let part = a[..2];
    part[0] = 9;
    println(a[0], part[0], made()[say(1)..say(3)], cut(a, 1, 3));
    let s = "hello";
    println(s[1..3], s[..2], s[3..], s[1..=1] + "!", s[..].len, cut_text(s, 1, 4));
    let v = new_vec<str>();
    for i in 0..4 { v.push(f"s{i}"); }
    let w = v[1..3];
    v.clear();
    println(w.len, w[0], w[1]);
    let nodes = [new N { v: 1 }, new N { v: 2 }];
    println(nodes[1..][0].v);
    for n in nodes { free(n); }
}
"#), "[2, 3] [1, 2] [3, 4] [1, 2, 3, 4] [2, 3] 0\n3 21\n2 3 made 1 3 1 9 [2, 3] [2, 3]\nel he lo e! 5 ell\n2 s1 s2\n2\n");
}

#[test]
fn text_has_methods_without_an_import() {
    let program = r#"
struct Line { own text: str; }
fn main() {
    let s = " Ab, cd ";
    println(s.trim().lower(), s.contains("b"), s.trim().split(", ").len, "x".repeat(3));
    for w in "a b c".split(" ") { print(w, ""); }
    println("42".to_int() + 1, "a-b".replace("-", "+"), "abc".starts_with("ab"), "12x".parse_int().is_ok());
    let line = new Line { text: "one two" + "!" };
    println(line.text.words().len, f"{line.text.upper()} {line.text[4..]}");
}
"#;
    backend_audit::check_all("text_methods", program, "ab, cd true 2 xxx\na b c 43 a+b true false\n2 ONE TWO! two!\n");
    let imported = format!("import std.str as strs;\n{program}").replace("s.contains(\"b\")", "strs.contains(s, \"b\")");
    backend_audit::check_all("text_import", &imported, "ab, cd true 2 xxx\na b c 43 a+b true false\n2 ONE TWO! two!\n");
}

#[test]
fn ends_of_ranges_are_proven_or_checked() {
    let dir = TestDir(temp_test_dir("range_checks"));
    let path = dir.0.join("main.qed");
    let proven = "fn half(a: int[]) -> int[] { return a[..a.len / 2]; }\nfn tail(a: int[], i: int) -> int[] { if i >= 0 && i < a.len { return a[i..]; } return a[..0]; }\nfn main() { println(half([1, 2]), tail([1], 0)); }\n";
    fs::write(&path, proven).unwrap();
    assert_eq!(qed::verify_file(&path, VerifyMode::Strict, true).unwrap().runtime_count(), 0);
    for (body, mode, code, text) in [
        ("println(cut([1], 0, 1));", VerifyMode::Strict, "E0405", "range out of bounds"),
        ("let a = [1, 2]; println(a[1..5]);", VerifyMode::Hybrid, "E0405", "range out of bounds"),
        ("let a = 5; println(a[0..1]);", VerifyMode::Hybrid, "E0315", "found 'int'"),
        ("let a = [1, 2]; a[0..1] = [3];", VerifyMode::Hybrid, "E0211", "invalid assignment target"),
        ("println(\"a\".trm());", VerifyMode::Hybrid, "E0317", "type 'str' has no method 'trm'"),
        ("let v = \"a b\".split(\" \"); let w = v[0]; free(v); println(w);", VerifyMode::Hybrid, "E0406", "'w' points to freed memory"),
        ("let v = new_vec<*N>(); v.push(new N { v: 1 }); let b = v[0..1]; free(v); println(b[0].v);", VerifyMode::Hybrid, "E0406", "freed memory"),
    ] {
        fs::write(&path, format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&path, mode, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
    for call in ["println(cut([1, 2, 3], 2, 9));", "println(cut_text(\"abcd\", 3, 1));"] {
        fs::write(&path, format!("{PRELUDE}fn main() {{ {call} }}")).unwrap();
        let run = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("run").arg(&path).output().unwrap();
        assert!(!run.status.success(), "{call}");
        assert!(String::from_utf8_lossy(&run.stderr).contains("range out of bounds"), "{call}: {run:?}");
    }
}

/// gcc 16.2 passed 0 for every argument like `lo` here.
#[test]
fn clamped_arguments_keep_their_value() {
    backend_audit::check_all("clamped", r#"
fn part(s: str, from: int, n: int) -> str {
    let out = "";
    for i in from..from + n { out += f"{(s as *u8)[i]} "; }
    return if n > 3 { part(s, from, 3) } else { out };
}
fn cut(s: str, start: int, end: int) -> str {
    let lo = start;
    if lo < 0 { lo = 0; }
    if end <= lo { return part(s, 0, 0); }
    return part(s, lo, end - lo);
}
fn main() { println(cut("abcde", 1, 3) + "|" + cut("abcde", 3, 5) + "|" + cut("abcde", -1, 5)); }
"#, "98 99 |100 101 |97 98 99 \n");
}

#[test]
fn text_gives_single_bytes() {
    backend_audit::check_all("text_index", r#"
import std.bytes as bytes;
struct Cursor { text: str; at: int; }
impl Cursor {
    fn peek(self) -> u8 { return if self.at < self.text.len { self.text[self.at] } else { 0 }; }
    fn word(self) -> str {
        while self.peek() == ' ' { self.at += 1; }
        let from = self.at;
        while self.peek() != ' ' && self.peek() != 0 { self.at += 1; }
        return self.text[from..self.at];
    }
}
fn name() -> str { return "x" + "yz"; }
fn main() {
    let s = "a,b";
    println(s[1] == ',', s[0] as int, name()[2], (name() + "q")[3] == 'q');
    let i = 0;
    while i < s.len && s[i] != ',' { i += 1; }
    println(i);
    let cursor = new Cursor { text: "  one two", at: 0 };
    println(cursor.word(), cursor.word(), cursor.word() == "");
    let copy = s.bytes();
    copy[0] = 'X';
    println(bytes.to_str(copy), s, "".bytes().len);
}
"#, "true 97 122 true\n1\none two true\nOk(\"X,b\") a,b 0\n");

    let dir = TestDir(temp_test_dir("text_index_errors"));
    let path = dir.0.join("main.qed");
    for (body, code, text) in [
        ("println(\"abc\"[3]);", "E0402", "i < s.len"),
        ("let s = \"abc\"; s[0] = 'x';", "E0315", "the bytes of a 'str' cannot change"),
        ("let s = \"abc\"; s[0] += 1;", "E0315", "the bytes of a 'str' cannot change"),
        ("println(\"abc\"[true]);", "E0301", "array index must be 'int'"),
    ] {
        fs::write(&path, format!("fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&path, VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
    fs::write(&path, "struct T { s: str; i: int; }\nfn main() { let t = new T { s: \"abc\", i: 1 }; \
        for k in 0..3 { t.i += 1; println(t.s[t.i]); } }").unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("run").arg(&path).output().unwrap();
    assert!(!run.status.success(), "{run:?}");
    assert!(String::from_utf8_lossy(&run.stderr).contains("precondition 'i >= 0 && i < s.len'"), "{run:?}");
}
