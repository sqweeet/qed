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
    serve(l, new App { count: new_mutex(0) }, routes, Options { workers: workers, connections: 20, limits: usual_limits() }, fn(c: *Conn) -> bool => true);
    println("stopped");
}
"#;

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
    let dir = TestDir(temp_test_dir("server_failures"));
    fs::create_dir(dir.0.join("http")).unwrap();
    for file in fs::read_dir("examples/server/http").unwrap() {
        let file = file.unwrap();
        fs::copy(file.path(), dir.0.join("http").join(file.file_name())).unwrap();
    }
    let source = dir.0.join("main.qed");
    fs::write(&source, SERVER).unwrap();
    for (backend, workers) in [("c", "1"), ("c", "4"), ("asm", "2")] {
        let bin = bin_path(&dir.0, &format!("{backend}{workers}"));
        build(source.to_str().unwrap(), &bin, backend);
        let mut server = Stopped(Command::new(&bin).arg(workers).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap());
        let mut lines = BufReader::new(server.0.stdout.take().unwrap()).lines();
        let port = lines.next().unwrap().unwrap();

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

        #[cfg(unix)]
        {
            let asked = Instant::now();
            assert!(Command::new("kill").arg(server.0.id().to_string()).status().unwrap().success());
            // The messages of the failures came before.
            assert_eq!(lines.last().unwrap().unwrap(), "stopped");
            assert!(server.0.wait().unwrap().success() && asked.elapsed() < Duration::from_secs(5), "{:?}", asked.elapsed());
        }
    }
}
