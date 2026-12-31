//! A handler of `examples/server` that fails ends only its own request.
use super::*;
use server_crowd::{build, open, Stopped};
use std::io::{BufRead, BufReader, Read, Write};
use std::process::Stdio;
use std::time::{Duration, Instant};

const SERVER: &str = r#"
import std.os;
import std.io;
import std.tcp { Conn, listen };
import std.thread { Mutex, new_mutex };
import "http/input.qed" { usual_limits };
import "http/server.qed" { Options, serve };
import "http/request.qed" { Request };
import "http/response.qed" { Response, plain };
import "http/router.qed" { Router, new_router };

struct App { own count: *Mutex<int>; }

fn routes(app: *App) -> *Router {
    let r = new_router();
    let count = app.count.clone();
    let broken = app.count.clone();
    r.on("GET", "/health", fn(q: *Request) -> *Response { return plain(200, "ok\n"); });
    r.on("POST", "/divide", fn(q: *Request) -> *Response { return plain(200, f"{100 / q.body.len}\n"); });
    r.on("GET", "/divide", fn(q: *Request) -> *Response { return plain(200, f"{100 / q.body.len}\n"); });
    r.on("GET", "/count", move fn(q: *Request) -> *Response {
        let g = count.lock();
        g.value += 1;
        return plain(200, f"{g.value}\n");
    });
    r.on("GET", "/poison", move fn(q: *Request) -> *Response {
        let g = broken.lock();
        g.value += 1;
        if g.value > 0 { panic("while it holds the lock"); }
        return plain(200, "");
    });
    return r;
}

fn main() {
    os.catch_stop();
    let l = listen("127.0.0.1", 0).unwrap();
    println(l.port());
    io.flush();
    let workers = os.args()[0].parse_int().unwrap();
    let good = serve(l, new App { count: new_mutex(0) }, routes, Options { workers: workers, connections: 20, limits: usual_limits() }, fn(c: *Conn) -> bool => true);
    println(if good { "stopped" } else { "no worker" });
}
"#;

/// A copy of the server's code next to a program that uses it.
fn with_http(name: &str, program: &str) -> TestDir {
    let dir = TestDir(temp_test_dir(name));
    fs::create_dir(dir.0.join("http")).unwrap();
    for file in fs::read_dir("examples/server/http").unwrap() {
        let file = file.unwrap();
        fs::copy(file.path(), dir.0.join("http").join(file.file_name())).unwrap();
    }
    fs::write(dir.0.join("main.qed"), program).unwrap();
    dir
}

type Log = std::io::Lines<BufReader<std::process::ChildStdout>>;

/// Starts it. The first line of its output is the port, the rest is for later.
fn started(bin: &Path, workers: &str) -> (Stopped, String, Log) {
    let mut server = Stopped(Command::new(bin).arg(workers).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap());
    let mut lines = BufReader::new(server.0.stdout.take().unwrap()).lines();
    let port = lines.next().unwrap().unwrap();
    (server, port, lines)
}

/// The exit code of a program that ends by itself, or after it was asked.
fn end_of(server: &mut Stopped) -> Option<i32> {
    let asked = Instant::now();
    while asked.elapsed() < Duration::from_secs(8) {
        if let Some(status) = server.0.try_wait().unwrap() { return status.code(); }
        std::thread::sleep(Duration::from_millis(10));
    }
    panic!("the server goes on");
}

/// Asks the server to stop and gives the rest of its output. Windows has no
/// signal for one program without a console of its own, so there it is killed.
fn stop(server: &mut Stopped, lines: Log, limit: Duration) -> Vec<String> {
    let asked = Instant::now();
    if cfg!(unix) {
        assert!(Command::new("kill").arg(server.0.id().to_string()).status().unwrap().success());
        assert_eq!(end_of(server), Some(0));
        assert!(asked.elapsed() < limit, "{:?}", asked.elapsed());
    } else {
        assert_eq!(server.0.try_wait().unwrap(), None, "the server is gone");
        server.0.kill().unwrap();
    }
    let log: Vec<String> = lines.map(|line| line.unwrap()).collect();
    // The messages of the failures came before.
    if cfg!(unix) { assert_eq!(log.last().unwrap(), "stopped"); }
    log
}

/// The memory that the server uses.
fn kilobytes(server: &Stopped) -> usize {
    let id = server.0.id().to_string();
    let out = if cfg!(windows) {
        Command::new("tasklist").args(["/FI", &format!("PID eq {id}"), "/FO", "CSV", "/NH"]).output().unwrap()
    } else {
        Command::new("ps").args(["-o", "rss=", "-p", &id]).output().unwrap()
    };
    let text = String::from_utf8_lossy(&out.stdout);
    // The last column of `tasklist` is like "12,345 K".
    let digits: String = text.rsplit("\",\"").next().unwrap().chars().filter(|c| c.is_ascii_digit()).collect();
    digits.parse().unwrap_or_else(|_| panic!("no memory in {text:?}"))
}

fn reply(port: &str, request: &str) -> String {
    let mut out = String::new();
    open(port, request).read_to_string(&mut out).unwrap();
    out
}

fn get(port: &str, path: &str) -> String {
    reply(port, &format!("GET {path} HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"))
}

#[test]
fn server_contains_a_handler_that_fails() {
    let dir = with_http("server_failures", SERVER);
    let source = dir.0.join("main.qed");
    for (backend, workers) in [("c", "1"), ("c", "4"), ("asm", "2")] {
        let bin = bin_path(&dir.0, &format!("{backend}{workers}"));
        build(source.to_str().unwrap(), &bin, backend);
        let (mut server, port, lines) = started(&bin, workers);

        // A client that waits for its next request, or is in the middle of one, notices nothing.
        let mut idle = open(&port, "GET /health HTTP/1.1\r\nHost: x\r\n\r\n");
        let mut answer = [0; 8];
        idle.read_exact(&mut answer).unwrap();
        let mut half = open(&port, "POST /divide HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 5\r\n\r\n12");

        // More failures than connections may be open, one after another and at once.
        for _ in 0..25 {
            let failed = get(&port, "/divide");
            assert!(failed.starts_with("HTTP/1.1 500 ") && failed.contains("Connection: close"), "{failed}");
        }
        let at_once: Vec<_> = (0..10).map(|_| open(&port, "POST /divide HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n")).collect();
        for mut stream in at_once {
            let mut out = String::new();
            stream.read_to_string(&mut out).unwrap();
            assert!(out.starts_with("HTTP/1.1 500 "), "{out}");
        }
        // No body after HEAD, and nothing after a failure on the same connection.
        let head = reply(&port, "HEAD /divide HTTP/1.1\r\nHost: x\r\n\r\n");
        assert!(head.starts_with("HTTP/1.1 500 ") && head.ends_with("\r\n\r\n"), "{head}");
        let row = "GET /health HTTP/1.1\r\nHost: x\r\n\r\nGET /divide HTTP/1.1\r\nHost: x\r\n\r\nGET /health HTTP/1.1\r\nHost: x\r\n\r\n";
        let row = reply(&port, row);
        assert_eq!((row.matches("HTTP/1.1 ").count(), row.matches("HTTP/1.1 200 ").count()), (2, 1), "{row}");

        half.write_all(b"345").unwrap();
        let mut out = String::new();
        half.read_to_string(&mut out).unwrap();
        assert!(out.starts_with("HTTP/1.1 200 ") && out.ends_with("20\n"), "{out}");
        idle.write_all(b"GET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n").unwrap();
        out.clear();
        idle.read_to_string(&mut out).unwrap();
        assert_eq!(out.matches("HTTP/1.1 200 ").count(), 1, "{out}");

        // Nobody sees a value that was left half changed.
        assert!(get(&port, "/count").ends_with("\r\n1\n"));
        // Nor does a request run that comes after the last one, and a client that
        // stays after its answer does not keep its place.
        let last = "GET /count HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n";
        let mut stays = open(&port, &last.repeat(2));
        out.clear();
        stays.read_to_string(&mut out).unwrap();
        assert!(out.ends_with("\r\n2\n") && get(&port, "/count").ends_with("\r\n3\n"), "{out}");
        let started = Instant::now();
        while started.elapsed() < Duration::from_secs(10) && stays.write_all(b"a").is_ok() { std::thread::sleep(Duration::from_millis(50)); }
        assert!(started.elapsed() < Duration::from_secs(5), "{:?}", started.elapsed());
        for path in ["/poison", "/count", "/count"] { assert!(get(&port, path).starts_with("HTTP/1.1 500 "), "{path}"); }
        assert!(get(&port, "/health").ends_with("ok\n"));

        stop(&mut server, lines, Duration::from_secs(5));
    }
}

/// The router fails to build after a handler has poisoned a Mutex it needs.
#[test]
fn server_ends_if_no_worker_can_build_its_router() {
    let program = SERVER
        .replace("struct App { ", "struct App { own built: *AtomicInt; ")
        .replace("import std.thread { ", "import std.thread { AtomicInt, new_atomic, ")
        .replace("new App { ", "new App { built: new_atomic(0), ")
        .replace("    let r = new_router();\n", "    let r = new_router();\n    app.count.lock().value += 0;\n    let built = app.built.clone();\n")
        .replace("    return r;\n", "    r.on(\"GET\", \"/built\", move fn(q: *Request) -> *Response { return plain(200, f\"{built.load()}\\n\"); });\n    app.built.add(1);\n    return r;\n");
    let dir = with_http("server_routes", &program);
    let source = dir.0.join("main.qed");
    for (backend, workers) in [("c", "1"), ("c", "3"), ("asm", "1")] {
        let bin = bin_path(&dir.0, &format!("{backend}{workers}"));
        build(source.to_str().unwrap(), &bin, backend);
        let (mut server, port, lines) = started(&bin, workers);
        assert!(get(&port, "/health").ends_with("ok\n"));
        // A worker that begins later than the poison would never get a router.
        let asked = Instant::now();
        while !get(&port, "/built").ends_with(&format!("\r\n{workers}\n")) {
            assert!(asked.elapsed() < Duration::from_secs(10), "{backend}, {workers}");
            std::thread::sleep(Duration::from_millis(10));
        }
        assert!(get(&port, "/poison").starts_with("HTTP/1.1 500 "), "{backend}, {workers}");
        if workers == "3" {
            // The others have their routers already, so the server goes on. It
            // does not hang when it is asked to stop, and does not flood its log.
            for _ in 0..10 {
                assert!(get(&port, "/health").ends_with("ok\n"));
                std::thread::sleep(Duration::from_millis(100));
            }
            let log = stop(&mut server, lines, Duration::from_secs(2));
            assert!(log.len() < 12, "{log:?}");
            continue;
        }
        assert_eq!(end_of(&mut server), Some(0), "{backend}, {workers}");
        let log: Vec<String> = lines.map(|line| line.unwrap()).collect();
        assert!(log.last().unwrap() == "no worker" && log.len() < 12, "{log:?}");
    }
}

/// Routes that fail only for a while do not end the server.
#[test]
fn server_builds_its_router_again() {
    let program = SERVER
        .replace("struct App { ", "struct App { own tries: *AtomicInt; ")
        .replace("import std.thread { ", "import std.thread { AtomicInt, new_atomic, ")
        .replace("new App { ", "new App { tries: new_atomic(0), ")
        .replace("    let r = new_router();\n", "    let r = new_router();\n    if app.tries.add(1) <= 2 { panic(\"not yet\"); }\n");
    let dir = with_http("server_again", &program);
    let bin = bin_path(&dir.0, "app");
    build(dir.0.join("main.qed").to_str().unwrap(), &bin, "c");
    let (_server, port, _lines) = started(&bin, "1");
    // The client only waits until the third time.
    assert!(get(&port, "/health").ends_with("ok\n"));
    assert!(get(&port, "/divide").starts_with("HTTP/1.1 500 "));
    assert!(get(&port, "/health").ends_with("ok\n"));
}

/// Code of the server itself may fail as well, here its parser.
#[test]
fn server_contains_a_failure_of_its_own() {
    let dir = with_http("server_own", SERVER);
    let parser = dir.0.join("http/request.qed");
    // Git may have given the file the line ends of Windows.
    let text = fs::read_to_string(&parser).unwrap().replace("\r\n", "\n");
    let broken = text.replace("    let target = method_end + 1;\n", "    let target = method_end + 1;\n    if b[start] == 'X' { panic(\"a mistake of the server\"); }\n");
    assert_ne!(text, broken);
    fs::write(&parser, broken).unwrap();
    for backend in ["c", "asm"] {
        let bin = bin_path(&dir.0, backend);
        build(dir.0.join("main.qed").to_str().unwrap(), &bin, backend);
        let (_server, port, _lines) = started(&bin, "2");
        // More than may be open at once. The clients stay, and the server waits
        // half a second for them to leave. After that none may keep its place.
        let failed: Vec<_> = (0..30).map(|i| {
            let mut stream = open(&port, "X / HTTP/1.1\r\nHost: x\r\n\r\n");
            let mut out = String::new();
            stream.read_to_string(&mut out).unwrap();
            assert!(out.starts_with("HTTP/1.1 500 ") && out.contains("Connection: close"), "{backend}, {i}: {out}");
            if i % 15 == 14 { std::thread::sleep(Duration::from_millis(800)); }
            stream
        }).collect();
        assert!(get(&port, "/health").ends_with("ok\n"), "{backend}");
        drop(failed);
    }
}

/// The body of a request does not stay behind when its handler fails.
#[test]
fn server_keeps_no_bodies_of_failed_requests() {
    let program = SERVER.replace("100 / q.body.len", "100 / (q.body.len % 1000000)");
    let dir = with_http("server_memory", &program);
    let bin = bin_path(&dir.0, "app");
    build(dir.0.join("main.qed").to_str().unwrap(), &bin, "c");
    let (server, port, lines) = started(&bin, "2");
    let reader = std::thread::spawn(move || lines.count());
    let request = format!("POST /divide HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 1000000\r\n\r\n{}", "x".repeat(1_000_000));
    let fail = |times: usize| for _ in 0..times { assert!(reply(&port, &request).starts_with("HTTP/1.1 500 ")); };
    fail(30);
    let before = kilobytes(&server);
    fail(100);
    let after = kilobytes(&server);
    assert!(after < before + 20_000, "100 failures took {} KB", after - before);
    drop(server);
    reader.join().unwrap();
}

/// What is no request gets its answer at once, not when the time is over.
#[test]
fn server_refuses_wrong_heads_at_once() {
    let dir = with_http("server_heads", SERVER);
    let bin = bin_path(&dir.0, "app");
    build(dir.0.join("main.qed").to_str().unwrap(), &bin, "c");
    let (_server, port, _lines) = started(&bin, "2");
    let asked = Instant::now();
    for (head, status) in [
        ("GET /health HTTP/1.1\nHost: x\n\n", "400"),
        ("GET /health HTTP/1.1\r\nHost: x\n", "400"),
        ("GET /health HTTP/1.1\r\nHost: x\r\n\n", "400"),
        ("\nGET /health HTTP/1.1\r\n", "400"),
        ("\r\n\nGET /health", "400"),
        ("GET /health HTTP/1.1\rHost: x", "400"),
        ("GET /health HTTP/1.x\r\nHost: x\r\n\r\n", "400"),
        ("GET /health HTTP/x.1\r\nHost: x\r\n\r\n", "400"),
        ("GET /health HTTP/1:1\r\nHost: x\r\n\r\n", "400"),
        ("GET /health HTTP/1./\r\nHost: x\r\n\r\n", "400"),
        ("GET /health HTTP/2.0\r\nHost: x\r\n\r\n", "505"),
        // What was right stays right. A later 1.x is answered like 1.1.
        ("\r\nGET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n", "200"),
        ("GET /health HTTP/1.0\r\n\r\n", "200"),
        ("GET /health HTTP/1.2\r\nHost: x\r\nConnection: close\r\n\r\n", "200"),
        // The bytes of a body are free.
        ("POST /divide HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 4\r\n\r\n\n\r\n\n", "200"),
    ] {
        let answer = reply(&port, head);
        assert!(answer.starts_with(&format!("HTTP/1.1 {status} ")), "{head:?}: {answer}");
        // The same a byte at a time.
        let mut slow = open(&port, "");
        slow.set_nodelay(true).unwrap();
        for byte in head.as_bytes() { if slow.write_all(&[*byte]).is_err() { break; } }
        let mut out = Vec::new();
        let _ = slow.read_to_end(&mut out);
        let out = String::from_utf8_lossy(&out);
        assert!(out.starts_with(&format!("HTTP/1.1 {status} ")), "slowly {head:?}: {out}");
    }
    // Waiting for the end of a head takes 5 seconds each.
    assert!(asked.elapsed() < Duration::from_secs(4), "{:?}", asked.elapsed());
}
