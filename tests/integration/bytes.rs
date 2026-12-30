use super::*;

struct Cleanup(PathBuf);

impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_bytes_qed(name: &str, src: &str) -> String {
    let dir = temp_test_dir(name);
    let _cleanup = Cleanup(dir.clone());
    fs::write(dir.join("main.qed"), src).unwrap();
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        ..Default::default()
    };
    let (code, out) = compile_and_run(&dir, "main.qed", opts);
    assert_eq!(code, 0, "{} exited with status {}", name, code);
    out
}

#[test]
fn test_bytes_core_roundtrip_hex_text_and_slices() {
    let template = r#"^IMPORT^
import std.result { Result };

fn check_hex(r: Result<u8[], bytes.BytesError>) {
    match r {
        Result.Ok(b) => { println("ok", b.len, bytes.to_hex(b)); }
        Result.Err(e) => { println("err"); }
    }
}

fn check_text(r: Result<str, bytes.BytesError>, expected: str) {
    match r {
        Result.Ok(s) => { println("ok", s.len, s == expected); }
        Result.Err(e) => { println("err"); }
    }
}

fn main() -> int {
    let d: u8[] = [0 as u8, 255 as u8, 128 as u8];
    println(bytes.to_hex(d), d[0] as int, d[1] as int, d[2] as int);
    check_hex(bytes.from_hex(""));
    check_hex(bytes.from_hex("00fF10"));
    check_hex(bytes.from_hex("aBcDeF"));
    let u = bytes.from_str("AЯ🌍");
    println(u.len, bytes.to_hex(u));
    check_text(bytes.to_str(u), "AЯ🌍");
    check_text(bytes.to_str(bytes.from_str("")), "");
    let empty = bytes.from_str("");
    println(empty.len, bytes.to_hex(empty));
    let p: u8[] = [1 as u8, 2 as u8];
    let q: u8[] = [255 as u8];
    let pq = bytes.concat(p, q);
    prove(pq.len == 3);
    println(pq.len, bytes.to_hex(pq), bytes.equals(pq, [1 as u8, 2 as u8, 255 as u8]));
    println(bytes.equals(p, [1 as u8, 2 as u8]), bytes.equals(p, [1 as u8, 0 as u8]), bytes.equals(p, [1
        as u8, 2 as u8, 0 as u8]));
    println(bytes.concat(empty, q).len, bytes.to_hex(bytes.concat(empty, q)));
    println(bytes.concat(p, empty).len, bytes.to_hex(bytes.concat(p, empty)));
    let empties = bytes.concat(empty, bytes.from_str(""));
    println(empties.len, bytes.to_hex(empties));
    let lit: u8[] = [10 as u8, 20 as u8, 30 as u8, 40 as u8];
    let middle = bytes.slice(lit, 1, 3);
    prove(middle.len == 2);
    println(bytes.to_hex(middle));
    println(bytes.slice(lit, 0, 0).len, bytes.slice(lit, lit.len, lit.len).len,
        bytes.slice(lit, 0, lit.len).len, bytes.equals(empty, bytes.slice(lit, 0, 0)));
    println(bytes.to_hex(bytes.slice(lit, 0, lit.len)), bytes.equals(bytes.slice(lit, 0, lit.len), lit));
    return 0;
}
"#;

    let expected = concat!(
        "00ff80 0 255 128\n",
        "ok 0 \n",
        "ok 3 00ff10\n",
        "ok 3 abcdef\n",
        "7 41d0aff09f8c8d\n",
        "ok 7 true\n",
        "ok 0 true\n",
        "0 \n",
        "3 0102ff true\n",
        "true false false\n",
        "1 ff\n",
        "2 0102\n",
        "0 \n",
        "141e\n",
        "0 0 4 true\n",
        "0a141e28 true\n",
    );

    for (i, import) in ["import bytes;", "import std.bytes;"].iter().enumerate() {
        let src = template.replace("^IMPORT^", import);
        let out = run_bytes_qed(&format!("bytes_core_{}", i), &src);
        assert_eq!(out, expected, "import form: {}", import);
    }
}

#[test]
fn test_bytes_invalid_hex_utf8_and_nul_errors() {
    let src = r#"import bytes;
import std.result { Result };

fn err_name(e: bytes.BytesError) -> str {
    match e {
        bytes.BytesError.Nul => { return "nul"; }
        bytes.BytesError.InvalidUtf8 => { return "utf8"; }
        bytes.BytesError.InvalidHex => { return "hex"; }
        bytes.BytesError.OpenFailed => { return "open"; }
        bytes.BytesError.ReadFailed => { return "read"; }
    }
}

fn hex_err(h: str) -> str {
    match bytes.from_hex(h) {
        Result.Ok(b) => { return "ok"; }
        Result.Err(e) => { return err_name(e); }
    }
}

fn text_verdict(h: str) -> str {
    match bytes.from_hex(h) {
        Result.Ok(b) => {
            match bytes.to_str(b) {
                Result.Ok(s) => { return "ok"; }
                Result.Err(e) => { return err_name(e); }
            }
        }
        Result.Err(e) => { return "badhex"; }
    }
}

fn utf8_roundtrip(h: str) -> bool {
    match bytes.from_hex(h) {
        Result.Ok(b) => {
            match bytes.to_str(b) {
                Result.Ok(s) => { return bytes.equals(bytes.from_str(s), b); }
                Result.Err(e) => { return false; }
            }
        }
        Result.Err(e) => { return false; }
    }
}

fn main() -> int {
    println(hex_err(""), hex_err("00"), hex_err("0"), hex_err("abc"), hex_err("00 11"), hex_err(" 00"),
        hex_err("00 "), hex_err("00\n11"), hex_err("0x00"), hex_err("0X00"), hex_err("gg"),
        hex_err("00-11"), hex_err("+1"), hex_err("я"));
    println(text_verdict("00"), text_verdict("ff00"), text_verdict("ff"), text_verdict("c080"),
        text_verdict("80"), text_verdict("c2"), text_verdict("e282"), text_verdict("e08080"),
        text_verdict("f09f8c"), text_verdict("eda080"), text_verdict("f4908080"),
        text_verdict("f5808080"));
    println(utf8_roundtrip("7f"), utf8_roundtrip("c280"), utf8_roundtrip("dfbf"),
        utf8_roundtrip("e0a080"), utf8_roundtrip("ed9fbf"), utf8_roundtrip("ee8080"),
        utf8_roundtrip("f0908080"), utf8_roundtrip("f48fbfbf"));
    return 0;
}
"#;

    let expected = concat!(
        "ok ok hex hex hex hex hex hex hex hex hex hex hex hex\n",
        "nul nul utf8 utf8 utf8 utf8 utf8 utf8 utf8 utf8 utf8 utf8\n",
        "true true true true true true true true\n",
    );
    assert_eq!(run_bytes_qed("bytes_errors", src), expected);
}

#[test]
fn test_bytes_slice_bounds_and_ownership_independence() {
    let src = r#"import bytes;
import std.result { Result };
import std.str as s;

fn main() -> int {
    let src = bytes.from_str("01234567");
    assert(src.len == 8, "len");
    let e0 = bytes.slice(src, 0, 0);
    let e8 = bytes.slice(src, 8, 8);
    let full = bytes.slice(src, 0, 8);
    let mid = bytes.slice(src, 3, 5);
    let first = bytes.slice(src, 0, 1);
    let last = bytes.slice(src, 7, 8);
    src[0] = 65 as u8;
    println(src.len, bytes.to_hex(src));
    free(src);
    println(e0.len, bytes.to_hex(e0));
    println(e8.len, bytes.to_hex(e8));
    println(full.len, bytes.to_hex(full));
    println(mid.len, bytes.to_hex(mid));
    println(first.len, bytes.to_hex(first));
    println(last.len, bytes.to_hex(last));

    let a = bytes.from_str("ab");
    let b = bytes.from_str("cd");
    assert(a.len == 2, "len");
    assert(b.len == 2, "len");
    let c = bytes.concat(a, b);
    let double = bytes.concat(a, a);
    a[0] = 0 as u8;
    b[1] = 0 as u8;
    free(a);
    free(b);
    println(bytes.to_hex(c), bytes.to_hex(double));

    let text = s.concat("he", "llo");
    let copied = bytes.from_str(text);
    free(text as ptr);
    println(copied.len, bytes.to_hex(copied));

    let data = bytes.from_str("qed");
    assert(data.len == 3, "len");
    let back = bytes.to_str(data);
    data[0] = 88 as u8;
    free(data);
    match back {
        Result.Ok(t) => { println(t, t.len); }
        Result.Err(e) => { println("bad"); }
    }

    let hsrc = bytes.from_str("A");
    let h = bytes.to_hex(hsrc);
    free(hsrc);
    println(h);
    return 0;
}
"#;

    let expected = concat!(
        "8 4131323334353637\n",
        "0 \n",
        "0 \n",
        "8 3031323334353637\n",
        "2 3334\n",
        "1 30\n",
        "1 37\n",
        "61626364 61626162\n",
        "5 68656c6c6f\n",
        "qed 3\n",
        "41\n",
    );
    assert_eq!(run_bytes_qed("bytes_ownership", src), expected);
}

#[test]
fn test_bytes_slice_invalid_bounds_rejected_at_compile_time() {
    let dir = temp_test_dir("bytes_slice_bounds");
    let _cleanup = Cleanup(dir.clone());
    let cases = [
        ("negative_start", "-1", "1"),
        ("start_gt_end", "2", "1"),
        ("end_beyond_len", "0", "4"),
        ("start_end_beyond_len", "4", "4"),
    ];
    for (i, (name, start, end)) in cases.iter().enumerate() {
        let path = dir.join(format!("bad_{}.qed", i));
        fs::write(
            &path,
            format!(
                r#"import bytes;
fn main() {{
    let d = make u8[3];
    let s = bytes.slice(d, {}, {});
    println(s.len);
}}
"#,
                start, end
            ),
        )
        .unwrap();
        for mode in [VerifyMode::Hybrid, VerifyMode::Strict] {
            let err = qed::verify_file(&path, mode, true)
                .expect_err(&format!("slice bounds must be rejected: {}", name));
            assert_eq!(err.code, "E0402", "{}: {}", name, err.message);
        }
    }
}

#[test]
fn test_bytes_binary_file_io_in_temp_dir() {
    let dir = temp_test_dir("bytes_file");
    let _cleanup = Cleanup(dir.clone());
    fs::create_dir_all(dir.join("subdir")).unwrap();
    fs::write(dir.join("external.bin"), [0u8, 255, 0, 10, 13, 128]).unwrap();
    fs::write(dir.join("empty_read.bin"), []).unwrap();
    fs::write(dir.join("empty.bin"), b"truncate me").unwrap();

    let src = r#"import bytes;
import std.result { Result };

fn show_file(path: str) {
    match bytes.read_file(path) {
        Result.Ok(b) => { println("ok", b.len, bytes.to_hex(b)); }
        Result.Err(e) => {
            if e == bytes.BytesError.OpenFailed { println("err open"); }
            else if e == bytes.BytesError.ReadFailed { println("err read"); }
            else { println("unexpected error", e); }
        }
    }
}

fn main() -> int {
    let data: u8[] = [0 as u8, 1 as u8, 10 as u8, 13 as u8, 127 as u8, 128 as u8, 255 as u8];
    let empty = make u8[0];
    println(bytes.write_file("data.bin", data));
    println(bytes.write_file("empty.bin", empty));
    println(bytes.write_file("no_such_dir/x.bin", data));
    println(bytes.write_file("subdir", data));
    show_file("data.bin");
    show_file("empty.bin");
    show_file("external.bin");
    show_file("empty_read.bin");
    show_file("missing.bin");
    show_file("subdir");
    let held = bytes.read_file("external.bin");
    println(bytes.write_file("external.bin", data));
    match held {
        Result.Ok(b) => { println("held", b.len, bytes.to_hex(b)); }
        Result.Err(e) => { println("held err", e); }
    }
    return 0;
}
"#;
    let entry = dir.join("main.qed");
    fs::write(&entry, src).unwrap();
    let bin = bin_path(&dir, "bytes");
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        ..Default::default()
    };
    qed::compile_to_binary(&entry, &bin, &opts).unwrap();
    let output = Command::new(bin).current_dir(&dir).output().unwrap();
    assert!(output.status.success(), "{:?}", output);
    let out = String::from_utf8(output.stdout).unwrap().replace("\r\n", "\n");

    // Some platforms refuse to open a directory. Others fail on the first read.
    let dir_read_err = if fs::File::open(dir.join("subdir")).is_ok() {
        "read"
    } else {
        "open"
    };
    let expected = format!(
        concat!(
            "true\ntrue\nfalse\nfalse\n",
            "ok 7 00010a0d7f80ff\n",
            "ok 0 \n",
            "ok 6 00ff000a0d80\n",
            "ok 0 \n",
            "err open\n",
            "err {}\n",
            "true\n",
            "held 6 00ff000a0d80\n",
        ),
        dir_read_err
    );
    assert_eq!(out, expected);

    let data = [0u8, 1, 10, 13, 127, 128, 255];
    assert_eq!(fs::read(dir.join("data.bin")).unwrap(), data);
    assert_eq!(fs::read(dir.join("empty.bin")).unwrap(), Vec::<u8>::new());
    assert_eq!(fs::read(dir.join("external.bin")).unwrap(), data);
    assert!(!dir.join("no_such_dir").exists());
    assert!(dir.join("subdir").is_dir());
}

#[test]
fn test_bytes_temporary_lengths_and_print_order() {
    let dir = temp_test_dir("bytes_raii");
    let _cleanup = Cleanup(dir.clone());
    let entry = dir.join("main.qed");
    fs::write(&entry, r#"import bytes;
import result { Result };

fn width(i: int) -> u8[] {
    print(i);
    if i >= 3 { return make u8[0]; }
    return bytes.from_str("a");
}

fn encode(data: u8[]) -> str {
    print("b");
    return bytes.to_hex(data);
}

fn first() -> int { print("a"); return 1; }

fn main() {
    let input = [0 as u8, 255 as u8];
    let i = 0;
    while i < 6 && width(i).len > 0 { i += 1; }
    println();
    for j in 0..8 {
        println(first(), encode(input), bytes.to_hex(input),
            bytes.concat(input, input).len, bytes.to_hex(input).len);
        let bad = bytes.from_hex("ffgg");
        match bad {
            Result.Ok(b) => { assert(false, "accepted bad hex"); }
            Result.Err(e) => { assert(e == bytes.BytesError.InvalidHex, "wrong error"); }
        }
        let valid = bytes.from_hex("00FF");
        match move valid {
            Result.Ok(b) => { assert(bytes.equals(input, b), "round trip"); }
            Result.Err(e) => { assert(false, "invalid"); }
        }
    }
}
"#).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            protect: ProtectConfig { enabled, seed: Some(1337) },
            ..Default::default()
        };
        let (code, out) = compile_and_run(&dir, "main.qed", opts);
        assert_eq!(code, 0);
        assert_eq!(out, format!("0123\n{}", "ab1 00ff 00ff 4 4\n".repeat(8)));
        leaks::assert_no_leaks("bytes", &bin_path(&dir, "app_bin"));
    }
}

#[test]
fn test_bytes_ranges_compare_and_copy() {
    let dir = temp_test_dir("bytes_ranges");
    let _cleanup = Cleanup(dir.clone());
    fs::write(dir.join("main.qed"), r#"import std.bytes;

fn sign(n: int) -> int { return if n < 0 { -1 } else if n > 0 { 1 } else { 0 }; }

fn main() {
    let a: u8[] = [1, 2, 3];
    let b: u8[] = [9, 1, 2, 3, 200];
    let empty: u8[] = [];
    println(sign(bytes.compare_range(a, b, 1, 3)), sign(bytes.compare_range(a, b, 1, 2)), sign(bytes.compare_range(a, b, 1, 4)));
    println(sign(bytes.compare_range(a, b, 4, 1)), sign(bytes.compare(empty, a)), sign(bytes.compare(empty, empty)));
    println(sign(bytes.compare_range(empty, b, 5, 0)));
    let line = make u8[6];
    for i in 0..6 { line[i] = i as u8; }
    bytes.copy_range(line, 1, line, 0, 5);
    println(bytes.to_hex(line));
    bytes.copy_range(line, 0, line, 2, 4);
    println(bytes.to_hex(line));
    bytes.copy_range(line, 6, empty, 0, 0);
    bytes.copy_range(line, 3, a, 0, 3);
    println(bytes.to_hex(line));
}
"#).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            protect: ProtectConfig { enabled, seed: Some(1337) },
            ..Default::default()
        };
        let (code, out) = compile_and_run(&dir, "main.qed", opts);
        assert_eq!(code, 0);
        assert_eq!(out, "0 1 -1\n-1 -1 0\n0\n000001020304\n010203040304\n010203010203\n");
        leaks::assert_no_leaks("bytes_ranges", &bin_path(&dir, "app_bin"));
    }

    // A range outside of its buffer stops the program instead of touching other memory.
    for call in ["bytes.copy_range(a, 2, a, 0, n)", "bytes.copy_range(a, 0, a, 2, n)", "bytes.compare_range(a, a, 2, n)"] {
        fs::write(dir.join("main.qed"), format!("import std.bytes;\nfn main(argc: int, argv: *str) {{\n    let a: u8[] = [1, 2, 3];\n    let n = argc + 1;\n    {call};\n}}\n")).unwrap();
        let (code, _) = compile_and_run(&dir, "main.qed", BuildOptions::default());
        assert_ne!(code, 0, "{call}");
    }

    // The program contains a constant array, so C may not write there either.
    fs::write(dir.join("main.qed"), "import std.bytes;\nconst T: u8[] = [1, 2, 3];\nfn main() { bytes.copy_range(T, 0, T, 1, 2); }\n").unwrap();
    let error = qed::compile_to_c(&dir.join("main.qed"), &BuildOptions::default()).map(drop).unwrap_err();
    assert_eq!(error.code, "E0320");
}
