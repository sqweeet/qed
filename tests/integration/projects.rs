//! The large programs in `examples/`: chess, gzip, indexer,
//! raytracer, rill and server. Every backend
//! has to print the same bytes, and their own `test` blocks have to pass.
use super::*;
use std::collections::{HashMap, HashSet};
use std::process::Output;

fn build(dir: &Path, project: &str) -> Vec<(&'static str, PathBuf)> {
    let modes: [(&str, &[&str]); 3] = [("c", &[]), ("asm", &["--backend", "asm"]), ("safe", &["--safe", "--safe-seed", "7"])];
    modes.into_iter().map(|(mode, flags)| {
        let bin = bin_path(dir, mode);
        let entry = format!("examples/{project}/main.qed");
        let out = Command::new(env!("CARGO_BIN_EXE_qedc"))
            .args(["build", &entry, "-lm", "-o"]).arg(&bin).args(flags).output().unwrap();
        assert!(out.status.success(), "{project} {mode}: {}", String::from_utf8_lossy(&out.stderr));
        (mode, bin)
    }).collect()
}

fn run(bin: &Path, args: &[&str]) -> Output {
    Command::new(bin).args(args).output().unwrap()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace("\r\n", "\n")
}

fn unit_tests(file: &str, strict: bool, passed: usize) {
    let mut args = vec!["test", file, "-lm"];
    if strict { args.push("--strict"); }
    let out = Command::new(env!("CARGO_BIN_EXE_qedc")).args(args).output().unwrap();
    let all = text(&out.stdout) + &text(&out.stderr);
    assert!(out.status.success() && all.contains(&format!("{passed} passed, 0 failed")), "{file}: {all}");
}

#[test]
fn project_unit_tests() {
    unit_tests("examples/chess/search.qed", false, 9);
    unit_tests("examples/gzip/format.qed", false, 8);
    unit_tests("examples/indexer/index.qed", false, 2);
    unit_tests("examples/raytracer/png.qed", false, 10);
    unit_tests("examples/raytracer/render.qed", false, 6);
    unit_tests("examples/rill/main.qed", false, 12);
    unit_tests("examples/server/main.qed", false, 3);
}

/// The parts that are proven completely.
#[test]
fn project_strict_modules() {
    unit_tests("examples/chess/bits.qed", true, 1);
    unit_tests("examples/gzip/checksum.qed", true, 1);
    unit_tests("examples/raytracer/vec3.qed", true, 1);
}

#[test]
fn chess_plays_the_same_everywhere() {
    let dir = temp_test_dir("chess");
    let mut games = Vec::new();
    for (mode, bin) in build(&dir, "chess") {
        let depth = if mode == "safe" { "2" } else { "4" };
        let count = if mode == "safe" { "400" } else { "197281" };
        assert_eq!(text(&run(&bin, &["perft", depth]).stdout).trim(), count, "{mode}");
        let out = run(&bin, &["bench", "3"]);
        assert_eq!(out.status.code(), Some(0), "{mode}");
        games.push(text(&out.stdout));
    }
    assert!(games[0].contains("nodes"), "{}", games[0]);
    assert!(games.iter().all(|g| *g == games[0]), "{games:#?}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn gzip_packs_the_same_everywhere() {
    let dir = temp_test_dir("gzip");
    let path = |name: &str| dir.join(name).to_str().unwrap().to_string();
    let mut plain = fs::read("examples/gzip/deflate.qed").unwrap();
    plain.extend(vec![0; 70000]);
    let mut state = 1u32;
    for _ in 0..70000 {
        state = state.wrapping_mul(1103515245).wrapping_add(12345);
        plain.push((state >> 16) as u8);
    }
    fs::write(path("plain"), &plain).unwrap();
    let mut packed: Vec<Vec<u8>> = Vec::new();
    for (mode, bin) in build(&dir, "gzip") {
        for (i, level) in ["-1", "-9"].into_iter().enumerate() {
            let out = run(&bin, &[level, &path("plain"), &path("packed.gz")]);
            assert_eq!(out.status.code(), Some(0), "{mode}: {}", text(&out.stderr));
            let bytes = fs::read(path("packed.gz")).unwrap();
            if mode == "c" { packed.push(bytes); } else { assert!(packed[i] == bytes, "{mode} {level}"); }
            let out = run(&bin, &["-d", &path("packed.gz"), &path("back")]);
            assert_eq!(out.status.code(), Some(0), "{mode}: {}", text(&out.stderr));
            assert!(fs::read(path("back")).unwrap() == plain, "{mode} {level}");
        }
        // Made by GNU gzip: `printf 'hello hello hello hello\n' | gzip -n`.
        fs::write(path("gnu.gz"), GNU).unwrap();
        assert_eq!(run(&bin, &["-d", &path("gnu.gz"), &path("back")]).status.code(), Some(0), "{mode}");
        assert_eq!(fs::read(path("back")).unwrap(), b"hello hello hello hello\n", "{mode}");
        fs::write(path("cut.gz"), &packed[1][..9000]).unwrap();
        let out = run(&bin, &["-d", &path("cut.gz"), &path("back")]);
        assert_eq!(out.status.code(), Some(1), "{mode}");
        assert!(text(&out.stderr).contains("Truncated"), "{mode}: {}", text(&out.stderr));
    }
    if cfg!(target_os = "linux") {
        let out = run(Path::new("gzip"), &["-dc", &path("packed.gz")]);
        assert!(out.status.success() && out.stdout == plain, "{}", text(&out.stderr));
    }
    let _ = fs::remove_dir_all(&dir);
}

const GNU: &[u8] = &[31, 139, 8, 0, 0, 0, 0, 0, 0, 3, 203, 72, 205, 201, 201, 87, 200, 64, 39, 185, 0, 0, 136, 89, 11, 24, 0, 0, 0];

/// Floats too: contracting `a * b + c` or another order would show here.
#[test]
fn raytracer_draws_the_same_everywhere() {
    let dir = temp_test_dir("raytracer");
    let mut images: Vec<Vec<u8>> = Vec::new();
    for (mode, bin) in build(&dir, "raytracer") {
        let image = dir.join(format!("{mode}.png"));
        let out = run(&bin, &["examples/raytracer/room.obj", image.to_str().unwrap(), "40", "32", "4"]);
        assert_eq!(out.status.code(), Some(0), "{mode}: {}", text(&out.stderr));
        images.push(fs::read(image).unwrap());
    }
    assert_eq!(images[0][..8], *b"\x89PNG\r\n\x1a\n");
    assert_eq!(images[0][16..24], [0, 0, 0, 40, 0, 0, 0, 32]);
    assert!(images.iter().all(|i| *i == images[0]), "the images differ");
    let _ = fs::remove_dir_all(&dir);
}

/// The scripts in `examples/rill/tests` with the output next to them, and the
/// interactive mode with typed lines.
#[test]
fn rill_runs_the_same_everywhere() {
    let dir = temp_test_dir("rill");
    let tests = Path::new("examples/rill/tests");
    let expected = |name: &str| text(&fs::read(tests.join(format!("{name}.txt"))).unwrap());
    for (mode, bin) in build(&dir, "rill") {
        for (name, code) in [("language", 0), ("memory", 0), ("mistakes", 1), ("trace", 1)] {
            let out = Command::new(&bin).arg(format!("{name}.rill")).current_dir(tests).output().unwrap();
            assert_eq!(text(&out.stdout), expected(name), "{mode} {name}");
            assert_eq!(out.status.code(), Some(code), "{mode} {name}");
        }
        let typed = fs::File::open(tests.join("repl.in")).unwrap();
        let out = Command::new(&bin).stdin(typed).output().unwrap();
        assert_eq!(text(&out.stdout), expected("repl"), "{mode} repl");
        // `a + a + ...` is a tree as high as it is long.
        let long = dir.join("long.rill");
        for (terms, code) in [(400, 0), (100_000, 1)] {
            fs::write(&long, format!("let a = 1; println({});", vec!["a"; terms].join(" + "))).unwrap();
            assert_eq!(run(&bin, &[long.to_str().unwrap()]).status.code(), Some(code), "{mode} {terms}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// `examples/server` answers clients at the same time, refuses what is
/// malformed and finishes when it is asked to stop.
#[test]
fn server_answers_the_same_everywhere() {
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::TcpStream;

    fn talk(port: &str, request: &str) -> String {
        let mut stream = TcpStream::connect(format!("127.0.0.1:{port}")).unwrap();
        stream.set_read_timeout(Some(std::time::Duration::from_secs(20))).unwrap();
        stream.write_all(request.as_bytes()).unwrap();
        let mut out = Vec::new();
        let _ = stream.read_to_end(&mut out);
        text(&out)
    }
    let ask = |port: &str, line: &str, more: &str| talk(port, &format!("{line} HTTP/1.1\r\nHost: test\r\nConnection: close\r\n{more}\r\n"));
    let json = |body: &str| format!("Content-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}", body.len());

    let dir = temp_test_dir("server");
    for (mode, bin) in build(&dir, "server") {
        let mut server = Command::new(&bin).args(["--port", "0", "--workers", "4", "--quiet"])
            .stdout(std::process::Stdio::piped()).spawn().unwrap();
        let mut lines = BufReader::new(server.stdout.take().unwrap()).lines();
        let first = lines.next().unwrap().unwrap();
        let port = first.rsplit(':').next().unwrap();

        let made = ask(port, "POST /api/notes", &json(r#"{"title":"first \"one\""}"#));
        assert!(made.starts_with("HTTP/1.1 201 Created\n") && made.contains("\nLocation: /api/notes/1\n"), "{mode}: {made}");
        assert!(made.ends_with("\n\n{\"id\":1,\"title\":\"first \\\"one\\\"\",\"done\":false}"), "{mode}: {made}");
        assert!(ask(port, "PATCH /api/notes/1", &json(r#"{"done":true}"#)).ends_with("\"done\":true}"), "{mode}");
        assert!(ask(port, "DELETE /api/notes/1", "").starts_with("HTTP/1.1 204 "), "{mode}");
        for (line, more, status) in [
            ("GET /api/notes/1", "", 404), ("PUT /api/notes", "", 405), ("GET /../main.qed", "", 404), ("GET /%2e%2e/main.qed", "", 404),
            ("POST /api/notes", "Content-Type: application/json\r\nContent-Length: 1\r\n\r\n{", 400), ("GET /", "Host: other\r\n", 400),
            ("POST /api/notes", "Content-Length: 1\r\nTransfer-Encoding: chunked\r\n", 400), ("POST /", "Content-Length: 9999999\r\n", 413),
            ("GET /hello/J%C3%BCrgen", "", 200), ("GET /style.css", "", 200),
        ] {
            let reply = ask(port, line, more);
            assert!(reply.starts_with(&format!("HTTP/1.1 {status} ")), "{mode} {line}: {reply}");
        }

        // Several requests at once on one connection, one with a body in chunks.
        let several = talk(port, "GET /health HTTP/1.1\r\nHost: x\r\n\r\nPOST /api/notes HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\n\
            Transfer-Encoding: chunked\r\n\r\n5\r\n{\"tit\r\n8\r\nle\":\"b\"}\r\n0\r\n\r\nGET /api/notes HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n");
        assert_eq!(several.matches("HTTP/1.1 20").count(), 3, "{mode}: {several}");
        assert!(several.ends_with("[{\"id\":2,\"title\":\"b\",\"done\":false}]"), "{mode}: {several}");

        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| for _ in 0..10 { assert!(ask(port, "POST /api/notes", &json(r#"{"title":"x"}"#)).contains(" 201 "), "{mode}"); });
            }
        });
        let list = ask(port, "GET /api/notes?after=2&limit=1000", "");
        assert_eq!(list.matches("\"title\":\"x\"").count(), 80, "{mode}: {list}");

        if cfg!(unix) {
            // A request that has begun is still answered.
            let mut late = TcpStream::connect(format!("127.0.0.1:{port}")).unwrap();
            late.write_all(b"POST /api/notes HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Type: application/json\r\nContent-Length: 13\r\n\r\n").unwrap();
            let mut reply = [0; 25];
            late.read_exact(&mut reply).unwrap();
            assert!(run(Path::new("kill"), &["-TERM", &server.id().to_string()]).status.success());
            std::thread::sleep(std::time::Duration::from_millis(100));
            late.write_all(b"{\"title\":\"z\"}").unwrap();
            let mut rest = String::new();
            late.read_to_string(&mut rest).unwrap();
            assert!(rest.starts_with("HTTP/1.1 201 ") && rest.contains("Connection: close"), "{mode}: {rest}");
            assert!(lines.next().unwrap().unwrap().starts_with("stopped after "), "{mode}");
            assert_eq!(server.wait().unwrap().code(), Some(0), "{mode}");
        } else {
            server.kill().unwrap();
            let _ = server.wait();
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// The files below a folder in the order of the indexer.
fn files(folder: &str, into: &mut Vec<String>) {
    let mut names: Vec<String> = fs::read_dir(folder).unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap()).filter(|n| !n.starts_with('.')).collect();
    names.sort();
    for path in names.into_iter().map(|n| format!("{folder}/{n}")) {
        if Path::new(&path).is_dir() { files(&path, into); } else { into.push(path); }
    }
}

/// The same answer from every backend and any number of threads, and the one
/// of a simple count here.
#[test]
fn indexer_finds_the_same_with_any_number_of_threads() {
    let asked = ["fn", "The", "self", "zebra_"];
    let mut paths = Vec::new();
    files("examples/rill", &mut paths);
    let counted: Vec<(String, HashMap<String, usize>)> = paths.into_iter().map(|path| {
        let data = fs::read(&path).unwrap();
        assert!(!data.contains(&0), "{path}");
        let mut words = HashMap::new();
        for word in data.split(|b| !(b.is_ascii_alphanumeric() || *b == b'_' || *b >= 128)).filter(|w| !w.is_empty()) {
            *words.entry(String::from_utf8_lossy(word).to_ascii_lowercase()).or_insert(0) += 1;
        }
        (path, words)
    }).collect();
    let all: HashSet<&String> = counted.iter().flat_map(|(_, words)| words.keys()).collect();
    let total: usize = counted.iter().flat_map(|(_, words)| words.values()).sum();
    let mut expected = format!("{} files, {total} words, {} different\n", counted.len(), all.len());
    for word in asked {
        let mut found: Vec<_> = counted.iter().filter_map(|(path, w)| Some((*w.get(&word.to_ascii_lowercase())?, path))).collect();
        found.sort_by_key(|(count, _)| std::cmp::Reverse(*count));
        expected += &format!("{word}: {} files\n", found.len());
        for (count, path) in found.iter().take(5) { expected += &format!("  {count} {path}\n"); }
    }

    let dir = temp_test_dir("indexer");
    for (mode, bin) in build(&dir, "indexer") {
        for threads in ["1", "2", "7", "0"] {
            let mut args = vec!["examples/rill", threads];
            args.extend(asked);
            let out = run(&bin, &args);
            assert_eq!(out.status.code(), Some(0), "{mode} {threads}: {}", text(&out.stderr));
            assert_eq!(text(&out.stdout), expected, "{mode} {threads}");
        }
        assert_eq!(run(&bin, &["examples/none", "2"]).status.code(), Some(1), "{mode}");
    }
    let _ = fs::remove_dir_all(&dir);
}
