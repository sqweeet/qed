use super::*;

#[test]
fn test_str_slice_clamps_and_stays_inside_the_string() {
    let src = r#"import std.str as s;
fn b(x: str) -> str { return f"[{x}]"; }
fn main() -> int {
    println(s.slice("hello", 1, 3), s.slice("hello", 3, 99), s.slice("hello", -4, 2), b(s.slice("hello", 4, 2)));
    println(b(s.slice("hello", 5, 6)), b(s.slice("hello", 6, 99)), b(s.slice("", 1, 1000)), b(s.slice("", 0, 1)));
    println(s.slice("hello", 0, 9223372036854775807), b(s.slice("hello", 9223372036854775807, 9223372036854775807)));
    println(s.slice("Привет", 0, 4), s.slice("Привет", 4, 12));
    let long = s.repeat("0123456789", 1000);
    println(s.slice(long, 9995, 20000), b(s.slice(long, 10000, 10001)), b(s.slice(long, 10900, 11000)), s.slice(long, 9000, 10000).len);
    return 0;
}
"#;
    assert_eq!(run_std("str_slice", src),
        "el lo he []\n[] [] [] []\nhello []\nПр ивет\n56789 [] [] 1000\n");
}

/// audit app-speed/strlen-quadratic-text: str.slice measured the whole text on
/// every call, so 4 MB of lines took 10 s and this input would take minutes.
#[test]
fn test_cutting_a_large_text_into_lines_is_linear() {
    let src = r#"import std.str as s;
import std.vec { Vec };
fn at(v: *Vec<str>, i: int) -> str { assert(i >= 0 && i < v.len); return f"{v.get(i)}"; }
fn main() -> int {
    let text = s.repeat("some words, 12345\n", 700000);
    let p = text as *u8;
    let n = text.len;
    let start = 0;
    let cut = 0;
    let bytes = 0;
    for i in 0..n {
        if p[i] == ('\n' as u8) {
            let line = s.slice(text, start, i);
            bytes += line.len;
            cut += 1;
            start = i + 1;
        }
    }
    println(cut, bytes);
    let lines = s.lines(text);
    let pieces = s.split(text, ", ");
    println(lines.len, at(lines, 699999), pieces.len, at(pieces, 1));
    println(s.replace(text, "words", "w").len, s.count(text, "123"));
    return 0;
}
"#;
    let start = std::time::Instant::now();
    assert_eq!(run_std("str_linear", src),
        "700000 11900000\n700000 some words, 12345 700001 12345\nsome words\n9800000 700000\n");
    assert!(start.elapsed().as_secs() < 60, "text processing is quadratic: {:?}", start.elapsed());
}

#[test]
fn test_str_split_lines_words_and_join() {
    let src = r#"import std.str as s;
import std.vec { Vec, new_vec };
fn at(v: *Vec<str>, i: int) -> str { assert(i >= 0 && i < v.len); return f"{v.get(i)}"; }
fn show(v: *Vec<str>) {
    print(v.len, "");
    for x in v { print(f"[{x}]", ""); }
    println("");
}
fn main() -> int {
    show(s.split("a,b,,c", ","));
    show(s.split("", ","));
    show(s.split(",", ","));
    show(s.split("a::b::", "::"));
    show(s.split("abc", ""));
    show(s.split("длинный — текст", " — "));
    show(s.lines("a\r\nb\n\nc"));
    show(s.lines(""));
    show(s.lines("\n"));
    show(s.lines("x\ry\r"));
    show(s.words("  the quick\tbrown \n fox "));
    show(s.words(" \t\n"));
    println(s.join(s.split("a b c", " "), " + "));
    println(s.join_slice(["x"], ", "), s.join_slice(["x", "", "y"], ", "));
    println(s.join(new_vec<str>(), ", ").len);
    // Pieces own their bytes and the Vec can keep growing.
    let v = s.split("1 2 3", " ");
    v.push("4");
    for i in 0..40 { v.push(f"n{i}"); }
    println(v.len, at(v, 0), at(v, 3), at(v, 43));
    return 0;
}
"#;
    assert_eq!(run_std("str_split", src), "4 [a] [b] [] [c] \n1 [] \n2 [] [] \n3 [a] [b] [] \n\
        1 [abc] \n2 [длинный] [текст] \n4 [a] [b] [] [c] \n0 \n1 [] \n1 [x\ry\r] \n\
        4 [the] [quick] [brown] [fox] \n0 \na + b + c\nx x, , y\n0\n44 1 4 n39\n");
}

#[test]
fn test_str_search_and_comparison() {
    let src = r#"import std.str as s;
fn main() -> int {
    println(s.find("hello", "l"), s.rfind("hello", "l"), s.find("hello", "z"), s.rfind("hello", "z"));
    println(s.find("hello", ""), s.rfind("hello", ""), s.find("", ""), s.rfind("", "a"), s.rfind("a", "abc"));
    println(s.find_from("abcabc", "abc", 1), s.find_from("abcabc", "abc", 4), s.find_from("abc", "c", 99),
        s.find_from("abc", "", 3), s.find_from("abc", "a", -5), s.find_from("abab", "b", 2));
    println(s.count("aaaa", "aa"), s.count("aaaa", ""), s.count("", "a"), s.count("a,b,c", ","));
    println(s.starts_with("hello", "he"), s.starts_with("h", "he"), s.starts_with("", ""),
        s.ends_with("hello", "lo"), s.ends_with("o", "lo"), s.ends_with("lo", "lo"), s.ends_with("x", ""));
    println(s.contains("hello", "ell"), s.contains("hello", "elo"), s.is_empty(""), s.is_empty(" "));
    println(s.compare("a", "b"), s.compare("b", "a"), s.compare("a", "a"), s.compare("ab", "a"), s.compare("я", "a"));
    println(s.equals("ab", s.concat("a", "b")), s.len("Жук"), s.byte_at("A", 0));
    return 0;
}
"#;
    assert_eq!(run_std("str_search", src), "2 3 -1 -1\n0 5 0 -1 -1\n3 -1 -1 3 0 3\n2 0 0 2\n\
        true false true true false true true\ntrue false true false\n-1 1 0 1 1\ntrue 6 65\n");
}

#[test]
fn test_str_edits_copy_and_keep_utf8() {
    let src = r#"import std.str as s;
fn b(x: str) -> str { return f"[{x}]"; }
fn main() -> int {
    println(s.replace("aXbXc", "X", "--"), s.replace("aaaaa", "aa", "b"), s.replace("abc", "", "z"),
        s.replace("abcabc", "bc", ""), b(s.replace("", "a", "b")), s.replace("ёлка", "ё", "е"));
    println(s.upper("abc Жz{`"), s.lower("ABC ЖZ@["), b(s.upper("")));
    println(s.repeat("ab", 5), b(s.repeat("ab", 0)), b(s.repeat("ab", -3)), b(s.repeat("", 9)), s.repeat("x", 1000).len);
    println(b(s.trim_start("  a b ")), b(s.trim_end("  a b ")), b(s.trim("\t a \r\n")), b(s.trim("  ")), b(s.trim("")));
    // Every result is a separate copy.
    let a = s.trim("same");
    let c = s.replace(a, "z", "y");
    (c as *u8)[0] = 'l' as u8;
    println(a, c);
    return 0;
}
"#;
    assert_eq!(run_std("str_edits", src), "a--b--c bba abc aa [] елка\nABC ЖZ{` abc Жz@[ []\n\
        ababababab [] [] [] 1000\n[a b ] [  a b] [a] [] []\nsame lame\n");
}

#[test]
fn test_str_parse_float_is_strict_and_exact() {
    let src = r#"import std.str as s;
import std.result { Result };
fn show(text: str) {
    match s.parse_float(text) {
        Result.Ok(x) => { println(text, "ok", x == s.to_float(text), x > 1.0); }
        Result.Err(e) => {
            match e {
                s.ParseError.Empty => { println("empty"); }
                s.ParseError.Invalid => { println(text, "invalid"); }
                s.ParseError.Overflow => { println(text, "overflow"); }
            }
        }
    }
}
fn main() -> int {
    for t in ["1.5", "-2", "+3e2", ".5", "5.", "1E-400", "1e400", "-1e999", "", ".", "-", "e5", "1e", "1e+",
        "inf", "nan", "0x10", " 1", "1 ", "1,5", "1.2.3", "--1", "1.7976931348623157e308"] {
        show(t);
    }
    match s.parse_float("0.1") { Result.Ok(x) => { println(x == 0.1, x + 0.2 == 0.30000000000000004); } Result.Err(e) => {} }
    return 0;
}
"#;
    assert_eq!(run_std("str_float", src), "\
1.5 ok true true\n-2 ok true false\n+3e2 ok true true\n.5 ok true false\n5. ok true true\n1E-400 ok true false\n\
1e400 overflow\n-1e999 overflow\nempty\n. invalid\n- invalid\ne5 invalid\n1e invalid\n1e+ invalid\ninf invalid\n\
nan invalid\n0x10 invalid\n 1 invalid\n1  invalid\n1,5 invalid\n1.2.3 invalid\n--1 invalid\n\
1.7976931348623157e308 ok true true\ntrue true\n");
}
