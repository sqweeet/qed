use super::*;

/// audit app-speed/floats-lose-precision: println keeps six digits, so std had
/// no way to write a float that reads back to the same value.
#[test]
fn test_fmt_numbers_and_columns() {
    let src = r#"import std.fmt as f;
import std.str as s;
fn main() -> int {
    println(f.number(0.1), f.number(0.30000000000000004), f.number(1.0), f.number(-2.5), f.number(100000000000000.0), f.number(999999999999999.0));
    println(f.number(1e15), f.number(1e300), f.number(-1e-7), f.number(0.0001), f.number(0.0), f.number(-0.0), f.number(123456789.0), f.number(1523528.9252925185));
    println(f.number(5e-324), f.number(1.7976931348623157e308), f.number(1e308 * 10.0), f.number(-1e308 * 10.0), f.number(0.0/0.0));
    println(f.fixed(2.675, 2), f.fixed(1.0, 0), f.fixed(-0.05, 1), f.fixed(1e20, 3), f.fixed(3.14159, -4), f.fixed(1.0/3.0, 20));
    println(f.fixed(1.7976931348623157e308, 1000).len, f.fixed(1e308*10.0, 2));
    println(f.hex(0), f.hex(255), f.hex(-1), f.hex(-9223372036854775807 - 1), f.binary(5), f.binary(-1).len);
    println(f.thousands(0), f.thousands(999), f.thousands(1000), f.thousands(-123456), f.thousands(-1234567), f.thousands(-9223372036854775807 - 1));
    println(f.zero_pad(42, 5), f.zero_pad(-42, 5), f.zero_pad(12345, 3), f.zero_pad(7, -1), f.zero_pad(0, 1));
    println(f.pad_left("ab", 5, 32), f.pad_right("ab", 5, 46), f.pad_left("жук", 5, 42), f.pad_left("long", 2, 32), f.pad_right("", 3, 45));
    return 0;
}
"#;
    assert_eq!(run_std("fmt_numbers", src), "0.1 0.30000000000000004 1 -2.5 100000000000000 999999999999999\n1e+15 1e+300 -1e-07 0.0001 0 -0 123456789 1523528.9252925185\n5e-324 1.7976931348623157e+308 inf -inf nan\n2.67 1 -0.1 100000000000000000000.000 3 0.33333333333333331483\n1310 inf\n0 ff ffffffffffffffff 8000000000000000 101 64\n0 999 1,000 -123,456 -1,234,567 -9,223,372,036,854,775,808\n00042 -0042 12345 7 0\n   ab ab... **жук long ---\n");
}

/// The scaled fast path must give the text of the exact C path for every value.
#[test]
fn test_fmt_number_fast_path_matches_exact_text() {
    let src = r#"import std.fmt as f;
import std.str as s;
import std.random as r;
extern "qed_fmt_number" fn c_number(x: float, out: *u8) -> int;
extern fn memcpy(dst: ptr, src: ptr, n: int) -> ptr;
fn check(x: float, buf: *u8) -> int {
    let n = c_number(x, buf);
    buf[n] = 0 as u8;
    let t = f.number(x);
    if !s.equals(t, buf as str) || (s.to_float(t) != x && x == x) { println("BAD", t, buf as str); return 1; }
    return 0;
}
fn main() -> int {
    let buf = new u8[64];
    let bits = new int[1]; let fl = new float[1];
    let bad = 0;
    for i in 0..20000 {
        bits[0] = r.range(-9223372036854775807, 9223372036854775807);
        memcpy(fl as ptr, bits as ptr, 8);
        bad += check(fl[0], buf);
        let k = r.range(0, 1000000) as float;
        let d = 1.0; for j in 0..(i % 12) { d = d * 10.0; }
        bad += check(k / d, buf);
        bad += check(r.unit() * d, buf);
        bad += check(((r.range(0, 1000000000000000)) as float) / d, buf);
        if bad > 10 { break; }
    }
    println("bad", bad);
    return 0;
}
"#;
    assert_eq!(run_std_checked("fmt_fuzz", src), "bad 0\n");
}

#[test]
fn test_strbuf_builds_and_hands_over_text() {
    let src = r#"import std.strbuf { StrBuf, new_strbuf, strbuf_with_capacity };
fn main() -> int {
    let b = new_strbuf();
    b.append("héllo"); b.append_byte(' ' as u8); b.append_int(-42); b.append_byte(',' as u8); b.append_float(0.1);
    b.append_bytes([65 as u8, 66 as u8]); b.append_slice("0123456789", 3, 6); b.append(""); b.append_int(-9223372036854775807 - 1);
    println(b.to_str(), b.len);
    b.truncate(5); println(b.to_str());
    let s = b.finish();
    println(s, s.len);
    println(new_strbuf().finish().len);
    let e = strbuf_with_capacity(0);
    for i in 0..1000 { e.append_byte('x' as u8); }
    println(e.len, e.to_str().len); e.clear(); println(e.is_empty(), e.to_str());
    for i in 0..100 { e.append_int(i); }
    println(e.finish());
    let dropped = new_strbuf(); dropped.append("not finished");
    return 0;
}
"#;
    assert_eq!(run_std("strbuf", src), "héllo -42,0.1AB345-9223372036854775808 39\nhéll\nhéll 5\n0\n1000 1000\ntrue \n0123456789101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899\n");
}

/// audit app-speed/no-sort-builder-split-in-std: `s = s + piece` copies the
/// whole text each time. A million pieces would take minutes that way.
#[test]
fn test_strbuf_growth_is_linear() {
    let src = r#"import std.strbuf { new_strbuf };
fn main() -> int {
    let b = new_strbuf();
    for i in 0..1000000 { b.append("row "); b.append_int(i); b.append_byte('\n' as u8); }
    println(b.len);
    println(b.finish().len);
    return 0;
}
"#;
    let start = std::time::Instant::now();
    assert_eq!(run_std("strbuf_linear", src), "10888890\n10888890\n");
    assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
}

#[test]
fn test_url_components_and_parameters() {
    let src = r##"import std.url;
import std.result { Result };
fn d(s: str) { match url.decode(s) { Result.Ok(t) => { println("ok", f"[{t}]"); } Result.Err(e) => { match e { url.DecodeError.Invalid => { println("invalid"); } url.DecodeError.Nul => { println("nul"); } url.DecodeError.InvalidUtf8 => { println("utf8"); } } } } }
fn main() -> int {
    let a = url.encode("a b/ж~%"); println(a); let z = url.encode(""); println(f"[{z}]");
    d(a); d(""); d("a+b"); d("%"); d("%4"); d("%4z"); d("%00"); d("%ff"); d("%41%");
    for b in ["http://h/p", "http://h/p?", "http://h/p?a=1", "http://h/p?a=1&", "http://h/p#f", "http://h/p?a=1#f?x", "#f", "", "http://h/#a?b"] { let u = url.param(b, "k y", "v&"); println(u); }
    return 0;
}
"##;
    let expected = "\
a%20b%2F%D0%B6~%25\n[]\nok [a b/ж~%]\nok []\nok [a+b]\ninvalid\ninvalid\ninvalid\nnul\nutf8\ninvalid\n\
http://h/p?k%20y=v%26\nhttp://h/p?k%20y=v%26\nhttp://h/p?a=1&k%20y=v%26\nhttp://h/p?a=1&k%20y=v%26\n\
http://h/p?k%20y=v%26#f\nhttp://h/p?a=1&k%20y=v%26#f?x\n?k%20y=v%26#f\n?k%20y=v%26\nhttp://h/?k%20y=v%26#a?b\n";
    assert_eq!(run_std("url_parts", src), expected);
}

/// Where the digits come from a search, where an exponent starts, and numbers
/// next to a power of two.
#[test]
fn float_text_keeps_its_form_at_every_border() {
    let src = r#"
import std.fmt;
fn main() {
    for x in [1e15, 999999999999999.0, 1234567890123456.0, 12345678901234567.0, 123456789012345680.0, 0.0001, 0.00001, 0.1 + 0.2,
              9007199254740993.0, 9007199254740992.0, 1152921504606846976.0, 2.2250738585072014e-308, 5e-324, 1.7976931348623157e308,
              -0.0, 1e22, 1e23, 0.3, -123.456, 4.35, 100.0, 1e-7] { print(fmt.number(x)); print(" "); }
    println("");
}
"#;
    assert_eq!(run_std("fmt_borders", src), "1e+15 999999999999999 1234567890123456 12345678901234568 1.2345678901234568e+17 0.0001 1e-05 0.30000000000000004 9007199254740992 9007199254740992 1.152921504606847e+18 2.2250738585072014e-308 5e-324 1.7976931348623157e+308 -0 1e+22 1e+23 0.3 -123.456 4.35 100 1e-07 \n");
}
