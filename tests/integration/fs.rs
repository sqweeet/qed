use super::*;

fn build_fs_bin(dir: &Path, name: &str, src: &str) -> PathBuf {
    let entry = dir.join(format!("{}.qed", name));
    fs::write(&entry, src).unwrap();
    let bin = bin_path(dir, name);
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        ..Default::default()
    };
    qed::compile_to_binary(&entry, &bin, &opts)
        .unwrap_or_else(|e| panic!("compilation failed:\n{}", e));
    bin
}

fn run_fs_bin(dir: &Path, bin: &Path) -> String {
    let output = Command::new(bin).current_dir(dir).output().expect("run compiled binary");
    assert!(
        output.status.success(),
        "binary failed: {:?}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n")
}

#[test]
fn file_readers_distinguish_an_empty_file_from_a_directory() {
    let dir = TestDir(temp_test_dir("fs_read_directory"));
    fs::create_dir(dir.0.join("subdir")).unwrap();
    fs::write(dir.0.join("empty"), []).unwrap();
    let bin = build_fs_bin(&dir.0, "read_paths", r#"
import std.fs;
import std.bytes;
import std.result { Result };
fn check(path: str) {
    println(fs.read_file(path).len);
    match fs.try_read_file(path) {
        Result.Ok(s) => { println("text", s.len); }
        Result.Err(e) => { println("text error"); }
    }
    match bytes.read_file(path) {
        Result.Ok(data) => { println("bytes", data.len); }
        Result.Err(e) => { println("bytes error"); }
    }
}
fn main() { check("subdir"); check("empty"); }
"#);
    assert_eq!(run_fs_bin(&dir.0, &bin), "0\ntext error\nbytes error\n0\ntext 0\nbytes 0\n");
}

#[test]
fn test_fs_predicates_mkdir_and_remove() {
    let dir = temp_test_dir("fs_ops");
    let _cleanup = TestDir(dir.clone());
    let bin = build_fs_bin(
        &dir,
        "ops",
        r#"import std.fs;

fn main() -> int {
    println(fs.is_file("missing"), fs.is_dir("missing"));
    println(fs.mkdir("no_parent/child"), fs.is_dir("no_parent/child"));
    println(fs.mkdir("box"), fs.mkdir("box"), fs.is_dir("box"), fs.is_file("box"));
    println(fs.write_file("box/a.txt", "abc"), fs.is_file("box/a.txt"), fs.is_dir("box/a.txt"));
    println(fs.mkdir("box/a.txt"));
    println(fs.mkdir("box/inner"), fs.is_dir("box/inner"));
    println(fs.remove_dir("box"), fs.is_dir("box"));
    println(fs.remove_file("box"), fs.is_dir("box"));
    println(fs.remove_dir("box/inner"), fs.is_dir("box/inner"));
    println(fs.remove_file("box/a.txt"), fs.is_file("box/a.txt"), fs.remove_file("box/a.txt"));
    println(fs.remove_dir("box"), fs.is_dir("box"), fs.remove_dir("box"));
    println(fs.mkdir(""), fs.is_file(""), fs.is_dir(""), fs.remove_file(""), fs.remove_dir(""));
    return 0;
}
"#,
    );
    assert_eq!(
        run_fs_bin(&dir, &bin),
        concat!(
            "false false\n",
            "false false\n",
            "true true true false\n",
            "true true false\n",
            "false\n",
            "true true\n",
            "false true\n",
            "false true\n",
            "true false\n",
            "true false false\n",
            "true false false\n",
            "false false false false false\n",
        )
    );
    assert!(!dir.join("no_parent").exists());
    assert!(!dir.join("box").exists());
}

#[test]
fn test_fs_copy_file_binary_no_overwrite_and_same_file() {
    let dir = temp_test_dir("fs_copy");
    let _cleanup = TestDir(dir.clone());
    let data = vec![0u8, 1, 2, 10, 13, 127, 128, 200, 255, 0];
    fs::write(dir.join("src.bin"), &data).unwrap();
    fs::write(dir.join("keep.bin"), b"keep").unwrap();
    fs::create_dir(dir.join("box")).unwrap();
    let bin = build_fs_bin(
        &dir,
        "copy",
        r#"import std.fs;

fn main() -> int {
    println(fs.copy_file("src.bin", "out.bin"));
    println(fs.copy_file("src.bin", "keep.bin"), fs.copy_file("src.bin", "src.bin"),
        fs.copy_file("src.bin", "./src.bin"));
    println(fs.copy_file("missing.bin", "x.bin"), fs.copy_file("src.bin", "no_dir/x.bin"));
    println(fs.copy_file("box", "box_copy"), fs.copy_file("src.bin", "box"));
    println(fs.is_file("out.bin"), fs.is_dir("box"));
    return 0;
}
"#,
    );
    assert_eq!(
        run_fs_bin(&dir, &bin),
        concat!(
            "true\n",
            "false false false\n",
            "false false\n",
            "false false\n",
            "true true\n",
        )
    );
    assert_eq!(fs::read(dir.join("out.bin")).unwrap(), data);
    assert_eq!(fs::read(dir.join("keep.bin")).unwrap(), b"keep".to_vec());
    assert_eq!(fs::read(dir.join("src.bin")).unwrap(), data);
    assert!(!dir.join("x.bin").exists());
    assert!(!dir.join("no_dir").exists());
    assert!(!dir.join("box_copy").exists());
    assert!(dir.join("box").is_dir());
}

#[test]
fn test_fs_list_dir_names_errors_and_ownership() {
    let dir = temp_test_dir("fs_list");
    let _cleanup = TestDir(dir.clone());
    fs::create_dir(dir.join("empty")).unwrap();
    fs::create_dir(dir.join("pop")).unwrap();
    fs::create_dir(dir.join("pop/sub")).unwrap();
    fs::write(dir.join("file.txt"), b"x").unwrap();
    fs::write(dir.join("pop/.hidden"), b"").unwrap();
    fs::write(dir.join("pop/..dots"), b"").unwrap();
    let mut expected = vec![".hidden".to_string(), "..dots".to_string(), "sub".to_string()];
    for i in 0..10 {
        let name = format!("f{:02}", i);
        fs::write(dir.join("pop").join(&name), b"").unwrap();
        expected.push(name);
    }
    expected.sort();
    let bin = build_fs_bin(
        &dir,
        "list",
        r#"import std.fs;
import std.result { Result };
import std.vec { Vec, new_vec };

fn show(path: str) -> int {
    let r = fs.list_dir(path);
    match move r {
        Result.Ok(v) => {
            println("ok", v.len);
            for s in v { println("name", s); }
            free(v);
            return 0;
        }
        Result.Err(e) => {
            if e == fs.IoError.NotFound { println("err nf"); }
            else if e == fs.IoError.ReadError { println("err re"); }
            else { println("err other"); }
            return 1;
        }
    }
}

fn main() -> int {
    show("empty");
    show("pop");
    show("missing");
    show("file.txt");
    return 0;
}
"#,
    );
    let out = run_fs_bin(&dir, &bin);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[0], "ok 0");
    let pop_count: usize = lines[1]
        .strip_prefix("ok ")
        .expect("pop header")
        .parse()
        .unwrap();
    assert_eq!(pop_count, expected.len());
    let mut got: Vec<String> = lines[2..2 + pop_count]
        .iter()
        .map(|l| l.strip_prefix("name ").expect("entry line").to_string())
        .collect();
    got.sort();
    assert_eq!(got, expected);
    assert_eq!(lines[2 + pop_count..].to_vec(), vec!["err nf", "err re"]);
    assert!(dir.join("pop").is_dir());
}

#[test]
fn directory_entry_bounds_require_a_live_length_guard() {
    let dir = TestDir(temp_test_dir("dir_match"));
    fs::create_dir(dir.0.join("entries")).unwrap();
    fs::write(dir.0.join("entries/file.txt"), b"").unwrap();
    let src = r#"import fs;
import vec { Vec };
import result { Result };

fn main() {
    let listing = fs.list_dir("entries");
    match listing {
        Result.Ok(v) => {
            if v.len > 0 {
                // before get
                println(v.get(0));
            }
        }
        Result.Err(e) => { println("missing"); }
    }
}
"#;
    let clear = r#"fn clear_listing(list: Result<*Vec<str>, fs.IoError>) {
    match list {
        Result.Ok(v) => { v.clear(); }
        Result.Err(e) => {}
    }
}
fn main() {"#;
    let bin = build_fs_bin(&dir.0, "guarded", src);
    assert_eq!(run_fs_bin(&dir.0, &bin), "file.txt\n");

    let entry = dir.0.join("bad.qed");
    for invalid in [
        src.replace("v.len > 0", "true"),
        src.replace("match listing", "match move listing").replace("// before get", "v.clear();"),
        src.replace("fn main() {", clear).replace("// before get", "clear_listing(listing);"),
        src.replace("match listing", "match move listing").replace("// before get", "let alias = v; alias.clear();"),
    ] {
        fs::write(&entry, invalid).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0402", "{}", err.message);
    }
}
