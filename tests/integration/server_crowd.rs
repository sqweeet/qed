//! `examples/server` with more connections than workers: clients that are idle,
//! slow, half closed or gone must not keep anybody else waiting.
use super::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::process::{Child, Stdio};
use std::time::{Duration, Instant};

/// Opens many connections, says so, and uses all of them after a line of input.
/// A program of its own: the limit of open files of a test is too low.
const CROWD: &str = r#"
import std.tcp { connect, Conn, new_waiter, Waiter };
import std.io;
import std.os;
fn main() -> int {
    let more: *Waiter<int> = new_waiter();       // allows more open files
    let port = os.args()[0].parse_int().unwrap();
    let count = os.args()[1].parse_int().unwrap();
    let idle: *Vec<*Conn> = new_vec();
    for i in 0..count { idle.push(connect("127.0.0.1", port, 20000).unwrap()); }
    println("ready");
    io.flush();
    let _ = io.next_line();
    let good = 0;
    let buf = make u8[1024];
    for c in idle {
        c.set_deadline(20000);
        c.write("GET /health HTTP/1.1\r\nHost: x\r\n\r\n").unwrap();
        let n = c.read(buf).unwrap();
        if n > 12 && buf[9..12] == ['2', '0', '0'] { good += 1; }
    }
    println(good);
    io.flush();
    let end = io.next_line();                    // stays until the test is over
    return 0;
}
"#;

pub(super) struct Stopped(pub Child);
impl Drop for Stopped {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

pub(super) fn build(source: &str, bin: &Path, backend: &str) {
    let out = Command::new(env!("CARGO_BIN_EXE_qedc")).args(["build", source, "-lm", "--backend", backend, "-o"]).arg(bin).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

pub(super) fn open(port: &str, start: &str) -> TcpStream {
    let mut stream = TcpStream::connect(format!("127.0.0.1:{port}")).unwrap();
    stream.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
    stream.write_all(start.as_bytes()).unwrap();
    stream
}

fn all_of(mut stream: TcpStream) -> String {
    let mut out = Vec::new();
    let _ = stream.read_to_end(&mut out);
    String::from_utf8_lossy(&out).into_owned()
}

#[test]
fn server_keeps_a_crowd_with_two_workers() {
    let dir = TestDir(temp_test_dir("crowd"));
    let source = dir.0.join("crowd.qed");
    fs::write(&source, CROWD).unwrap();
    let crowd_bin = bin_path(&dir.0, "crowd");
    build(source.to_str().unwrap(), &crowd_bin, "c");
    for backend in ["c", "asm"] {
        let bin = bin_path(&dir.0, backend);
        build("examples/server/main.qed", &bin, backend);
        let mut server = Stopped(Command::new(&bin)
            .args(["--port", "0", "--workers", "2", "--timeout", "15000", "--connections", "1100", "--quiet"])
            .stdout(Stdio::piped()).spawn().unwrap());
        let mut lines = BufReader::new(server.0.stdout.take().unwrap()).lines();
        let first = lines.next().unwrap().unwrap();
        let port = first.rsplit(':').next().unwrap();
        let post = |length: usize| format!("POST /api/notes HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {length}\r\n\r\n");

        let mut crowd = Stopped(Command::new(&crowd_bin).args([port, "1000"]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap());
        let mut said = BufReader::new(crowd.0.stdout.take().unwrap()).lines();
        assert_eq!(said.next().unwrap().unwrap(), "ready", "{backend}");

        // Far more slow clients than workers: half a head, half a body, half a
        // chunk, and answers that nobody reads.
        let heads: Vec<_> = (0..8).map(|_| open(port, "GET /health HTTP/1.1\r\nHo")).collect();
        let bodies: Vec<_> = (0..8).map(|_| open(port, &(post(13) + "{\"title\""))).collect();
        let chunks: Vec<_> = (0..8).map(|_| open(port, "POST /api/notes HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n{\"t")).collect();
        let many = "GET /style.css HTTP/1.1\r\nHost: x\r\n\r\n".repeat(400);
        let deaf: Vec<_> = (0..8).map(|_| {
            let mut stream = open(port, "");
            stream.set_nonblocking(true).unwrap();
            for _ in 0..200 { if stream.write(many.as_bytes()).is_err() { break; } }
            stream
        }).collect();
        // Clients that vanish in the middle of everything.
        for i in 0..50 { drop(open(port, &post(100)[..20 + i])); }

        let started = Instant::now();
        for _ in 0..100 {
            let reply = all_of(open(port, "GET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n"));
            assert!(reply.starts_with("HTTP/1.1 200 "), "{backend}: {reply}");
        }
        assert!(started.elapsed() < Duration::from_secs(10), "{backend}: {:?}", started.elapsed());

        // Half closed: the client sends no more, but gets its answer.
        let half = open(port, "GET /health HTTP/1.1\r\nHost: x\r\n\r\n");
        half.shutdown(Shutdown::Write).unwrap();
        assert!(all_of(half).ends_with("ok\n"), "{backend}");
        let half = open(port, "GET /health HTTP/1.1\r\nHost: x");
        half.shutdown(Shutdown::Write).unwrap();
        assert_eq!(all_of(half), "", "{backend}");

        // The slow ones go on, a byte at a time, and get what they asked for.
        for mut stream in heads {
            for byte in b"st: x\r\nConnection: close\r\n\r\n" { stream.write_all(&[*byte]).unwrap(); }
            assert!(all_of(stream).ends_with("ok\n"), "{backend}");
        }
        for mut stream in bodies {
            stream.write_all(b":\"b\"").unwrap();
            stream.write_all(b"}").unwrap();
            assert!(all_of(stream).starts_with("HTTP/1.1 201 "), "{backend}");
        }
        for mut stream in chunks {
            for part in ["it", "\r", "\n8;x=1\r\nle\":\"", "c\"}\r\n0", "\r\nA: b\r\n\r", "\n"] {
                stream.write_all(part.as_bytes()).unwrap();
                std::thread::sleep(Duration::from_millis(5));
            }
            let reply = all_of(stream);
            assert!(reply.starts_with("HTTP/1.1 201 "), "{backend}: {reply}");
        }
        drop(deaf);

        crowd.0.stdin.as_mut().unwrap().write_all(b"go\n").unwrap();
        assert_eq!(said.next().unwrap().unwrap(), "1000", "{backend}");

        // Beyond the limit a client gets 503, and those before it stay.
        let more: Vec<_> = (0..160).map(|_| open(port, "")).collect();
        let last = all_of(open(port, ""));
        assert!(last.starts_with("HTTP/1.1 503 "), "{backend}: {last}");
        drop(more);

        #[cfg(unix)]
        {
            let started = Instant::now();
            assert!(Command::new("kill").args(["-TERM", &server.0.id().to_string()]).status().unwrap().success());
            assert!(lines.next().unwrap().unwrap().starts_with("stopped after "), "{backend}");
            assert_eq!(server.0.wait().unwrap().code(), Some(0), "{backend}");
            assert!(started.elapsed() < Duration::from_secs(10), "{backend}: idle connections held the server for {:?}", started.elapsed());
        }
    }
}

/// Each limit of time ends a connection without a worker waiting for it.
#[test]
fn server_ends_slow_clients_in_time() {
    let dir = TestDir(temp_test_dir("slow"));
    let bin = bin_path(&dir.0, "server");
    build("examples/server/main.qed", &bin, "c");
    let mut server = Stopped(Command::new(&bin).args(["--port", "0", "--workers", "1", "--timeout", "400", "--quiet"]).stdout(Stdio::piped()).spawn().unwrap());
    let first = BufReader::new(server.0.stdout.take().unwrap()).lines().next().unwrap().unwrap();
    let port = first.rsplit(':').next().unwrap().to_string();
    let silent = open(&port, "");
    let idle = open(&port, "GET /health HTTP/1.1\r\nHost: x\r\n\r\n");
    let half = open(&port, "GET / HTTP/1.1\r\nHost: x\r\n");
    let body = open(&port, "POST /api/notes HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nab");
    // A byte now and then does not stretch the limit.
    let mut drip = open(&port, "GET / HTTP/1.1\r\n");
    let started = Instant::now();
    while started.elapsed() < Duration::from_secs(10) && drip.write_all(b"a").is_ok() { std::thread::sleep(Duration::from_millis(20)); }
    assert!(started.elapsed() < Duration::from_secs(5), "{:?}", started.elapsed());
    assert_eq!(all_of(silent), "");
    let idle = all_of(idle);
    assert!(idle.starts_with("HTTP/1.1 200 ") && idle.ends_with("ok\n"), "{idle}");
    for stream in [half, body] {
        let reply = all_of(stream);
        assert!(reply.starts_with("HTTP/1.1 408 "), "{reply}");
    }
}
