use super::*;

/// audit app-speed/stdin-reading: read_line cut long lines, could not tell an
/// empty line from the end of the input, and took 0.5 s for 50 MB.
#[test]
fn test_io_next_line_reads_every_line_once() {
    let src = r#"import std.io;
import std.option { Option };
import std.str as s;
fn main() -> int {
    let lines = 0;
    while true {
        match io.next_line() {
            Option.Some(l) => { lines += 1; if l.len > 50 { println("long", l.len); } else { println(f"[{l}]"); } }
            Option.None => { break; }
        }
    }
    println("lines", lines);
    io.eprintln("to stderr");
    return 0;
}
"#;
    let long = "x".repeat(100_000);
    for (input, expected) in [
        (format!("a\n\nb\r\n{long}\nend"), "[a]\n[]\n[b]\nlong 100000\n[end]\nlines 5\n"),
        ("жук\n".into(), "[жук]\nlines 1\n"),
        ("\n".into(), "[]\nlines 1\n"),
        ("".into(), "lines 0\n"),
    ] {
        assert_eq!(run_std_with("io_lines", src, VerifyMode::Strict, &[], &input), expected);
    }
    let dir = TestDir(temp_test_dir("io_stderr"));
    fs::write(dir.0.join("main.qed"), src).unwrap();
    let bin = build_std(&dir.0, "main", VerifyMode::Strict, true);
    let output = feed(&mut Command::new(bin), "a");
    assert_eq!(String::from_utf8_lossy(&output.stderr).replace("\r\n", "\n"), "to stderr\n");
}

#[test]
fn test_io_reads_all_of_a_pipe() {
    let text = r#"import std.io;
fn main() -> int {
    let first = io.read_line(100);
    let rest = io.read_all();
    println(first, rest.len);
    let nothing = io.read_all();
    println(nothing.len);
    return 0;
}
"#;
    let input = format!("head\n{}", "0123456789".repeat(50_000));
    assert_eq!(run_std_with("io_all", text, VerifyMode::Strict, &[], &input), "head 500000\n0\n");
    assert_eq!(run_std_with("io_all_empty", text, VerifyMode::Strict, &[], ""), " 0\n0\n");
    let bytes = r#"import std.io;
fn main() -> int {
    let data = io.read_all_bytes();
    let sum = 0;
    for b in data { sum += b as int; }
    println(data.len, sum);
    return 0;
}
"#;
    assert_eq!(run_std_with("io_bytes", bytes, VerifyMode::Strict, &[], "a\0b\n"), "4 205\n");
}

/// The old function keeps its rules: longer lines go on in the next call, and
/// only the line break is dropped.
#[test]
fn test_io_read_line_cuts_at_its_limit() {
    let src = r#"import std.io;
fn main() -> int {
    for i in 0..7 { let part = io.read_line(4); println(f"[{part}]"); }
    let none = io.read_line(0);
    let long = io.read_line(1000);
    let end = io.read_line(1000);
    println(none.len, long.len, end.len);
    return 0;
}
"#;
    let input = format!("abcdefghij\n\nabcd\nx\r\n{}", "y".repeat(700));
    // Text mode on Windows drops the \r before the program sees it.
    let cr = if cfg!(windows) { "" } else { "\r" };
    assert_eq!(
        run_std_with("io_read_line", src, VerifyMode::Strict, &[], &input),
        format!("[abcd]\n[efgh]\n[ij]\n[]\n[abcd]\n[]\n[x{cr}]\n0 700 0\n")
    );
}

/// The whole-file functions reported a pipe as an empty file.
#[cfg(unix)]
#[test]
fn test_file_functions_read_pipes_and_reject_directories() {
    let src = r#"import std.fs;
import std.bytes;
import std.result { Result };
fn main(argc: int, argv: *str) -> int {
    if argc > 2 {
        match bytes.read_file(argv[2]) { Result.Ok(b) => { println("bytes", b.len); } Result.Err(e) => { println("bytes failed"); } }
        return 0;
    }
    match fs.try_read_file(argv[1]) {
        Result.Ok(t) => { println("text", t.len); }
        Result.Err(e) => {
            match e { fs.IoError.NotFound => { println("not found"); } fs.IoError.ReadError => { println("read error"); } }
        }
    }
    return 0;
}
"#;
    let input = "0123456789".repeat(30_000);
    let run = |args: &[&str], input: &str| run_std_with("fs_pipe", src, VerifyMode::Strict, args, input);
    assert_eq!(run(&["/dev/stdin"], &input), "text 300000\n");
    assert_eq!(run(&["/dev/stdin", "/dev/stdin"], &input), "bytes 300000\n");
    assert_eq!(run(&["/dev/null"], ""), "text 0\n");
    assert_eq!(run(&["/"], ""), "read error\n");
    assert_eq!(run(&["/", "/"], ""), "bytes failed\n");
    assert_eq!(run(&["/no/such/file"], ""), "not found\n");
}

#[test]
fn test_files_append_report_errors_and_stream() {
    let src = r#"import std.io;
import std.strbuf { new_strbuf };
import std.fs;
import std.bytes;
import std.path;
import std.option { Option };
import std.result { Result };
import std.str as s;
fn reason(e: fs.WriteError) -> str {
    match e {
        fs.WriteError.NotFound => { return "not found"; }
        fs.WriteError.Denied => { return "denied"; }
        fs.WriteError.NoSpace => { return "no space"; }
        fs.WriteError.Failed => { return "failed"; }
    }
}
fn show(r: Result<int, fs.WriteError>) {
    match r { Result.Ok(n) => { println("wrote", n); } Result.Err(e) => { println(reason(e)); } }
}
fn main(argc: int, argv: *str) -> int {
    let dir = argv[1];
    let file = path.join(dir, "log.txt");
    println(fs.append_file(file, "one\n"), fs.append_file(file, "two\n"), fs.append_file(file, ""));
    show(fs.try_append_file(file, "three"));
    let got = fs.read_file(file);
    print(got); println("");
    println(fs.write_file(file, "fresh"), fs.read_file(file));
    show(fs.try_write_file(file, ""));
    println(fs.read_file(file).len, fs.read_file(path.join(dir, "none")).len);
    show(fs.try_write_file(path.join(dir, "no/such/dir.txt"), "x"));
    show(fs.try_write_file(dir, "x"));
    println(fs.write_file(dir, "x"), fs.append_file(path.join(dir, "no/f"), "x"));

    let out = path.join(dir, "table.txt");
    let opened1 = io.create(out);
    match move opened1 {
        Result.Ok(w) => {
            for i in 0..20000 { w.write_int(i); w.write_byte(' ' as u8); w.write_float(i as float / 4.0); w.write("\n"); }
            w.write_line("конец"); w.write_bytes([65 as u8]);
            println(w.close(), w.close());
        }
        Result.Err(e) => { println(reason(e)); }
    }
    let opened2 = io.append(out);
    match move opened2 { Result.Ok(w) => { w.write("BC"); println(w.close()); } Result.Err(e) => { println(reason(e)); } }
    let opened3 = io.create(path.join(dir, "no/such"));
    match move opened3 { Result.Ok(w) => { println("opened"); } Result.Err(e) => { println(reason(e)); } }
    let n = 0; let total = 0; let last = new_strbuf();
    let opened4 = io.open(out);
    match move opened4 {
        Result.Ok(r) => {
            while true {
                match r.next_line() {
                    Option.Some(l) => { n += 1; total += l.len; if n > 19999 { last.append(f"<{l}>"); } }
                    Option.None => { break; }
                }
            }
            r.close(); r.close();
        }
        Result.Err(e) => { println("cannot open"); }
    }
    println(n, total, last.finish());
    let opened5 = io.open(path.join(dir, "none"));
    match move opened5 { Result.Ok(r) => { println("opened"); } Result.Err(e) => { println("missing"); } }

    let w = io.stdout();
    print("a "); w.write("b "); w.flush(); print("c "); w.write_int(4); w.write_line("!"); w.flush(); println("end");
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("io_files"));
    fs::write(dir.0.join("main.qed"), src).unwrap();
    for (bin, optimize) in [("plain", false), ("fast", true)] {
        let bin = build_std(&dir.0, bin, VerifyMode::Strict, optimize);
        let data = dir.0.join("data");
        let _ = fs::remove_dir_all(&data);
        fs::create_dir(&data).unwrap();
        let out = capture(&bin, &[data.to_str().unwrap()], "");
        assert_eq!(out, "\
true true true\nwrote 5\none\ntwo\nthree\ntrue fresh\nwrote 0\n0 0\nnot found\ndenied\nfalse false\n\
true false\ntrue\nnot found\n20002 224463 <19999 4999.75><конец><ABC>\nmissing\na b c 4!\nend\n");
    }
}

/// fs.read_file returned a literal on one path and a buffer on the other, so
/// nobody freed the buffer.
#[test]
fn test_read_file_result_is_owned() {
    let src = r#"import std.fs;
fn main(argc: int, argv: *str) -> int {
    let total = 0;
    for i in 0..100 { let t = fs.read_file(argv[1]); total += t.len; }
    for i in 0..100 { let t = fs.read_file("/no/such/file"); total += t.len; }
    println(total);
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("read_owned_data"));
    let file = dir.0.join("t.txt");
    fs::write(&file, "x".repeat(1000)).unwrap();
    let out = run_std_with("read_owned", src, VerifyMode::Strict, &[file.to_str().unwrap()], "");
    assert_eq!(out, "100000\n");
}

#[test]
fn test_fs_rename_moves_and_replaces() {
    let src = r#"import std.fs;
import std.path;
fn main(argc: int, argv: *str) -> int {
    let a = path.join(argv[1], "a.txt");
    let b = path.join(argv[1], "b.txt");
    println(fs.write_file(a, "new"), fs.write_file(b, "old"), fs.rename(a, b), fs.exists(a));
    let text = fs.read_file(b);
    println(text, fs.rename(a, b));
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("fs_rename_data"));
    let out = run_std_with("fs_rename", src, VerifyMode::Strict, &[dir.0.to_str().unwrap()], "");
    assert_eq!(out, "true true true false\nnew false\n");
}
