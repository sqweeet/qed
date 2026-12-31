//! `std/tls`: certificates, host names and all that `std/tcp` promises.
use super::*;
use backend_audit::check_all;
use server_crowd::{build, open, Stopped};
use std::io::{BufRead, BufReader, Write};
use std::process::Stdio;
use std::time::{Duration, Instant};

/// A key and certificates made for this test: `good` and `other` are signed by
/// `ca`, `old` is over, and only `good` names this computer.
fn certificates(dir: &Path) {
    let homebrew = ["openssl@4", "openssl@3", "openssl"].map(|name| format!("/opt/homebrew/opt/{name}/bin/openssl"));
    let program = homebrew.iter().find(|path| Path::new(path).exists()).map_or("openssl", |path| path.as_str());
    let openssl = |line: &str| {
        let out = Command::new(program).args(line.split(' ')).current_dir(dir).output().expect("this test needs the program openssl");
        assert!(out.status.success(), "{line}\n{}", String::from_utf8_lossy(&out.stderr));
    };
    fs::write(dir.join("v3.cnf"), "[ca]\nbasicConstraints=critical,CA:TRUE\nkeyUsage=keyCertSign\n[good]\nsubjectAltName=DNS:localhost,IP:127.0.0.1\n[other]\nsubjectAltName=DNS:example.com,DNS:*.localhost\n").unwrap();
    for name in ["ca", "good", "other", "old"] {
        openssl(&format!("genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out {name}.key"));
        fs::write(dir.join("subject.cnf"), format!("[req]\nprompt=no\ndistinguished_name=n\n[n]\nCN=qed {name}\n")).unwrap();
        openssl(&format!("req -new -config subject.cnf -key {name}.key -out {name}.csr"));
    }
    openssl("x509 -req -in ca.csr -signkey ca.key -days 30 -extfile v3.cnf -extensions ca -out ca.pem");
    for name in ["good", "other"] {
        openssl(&format!("x509 -req -in {name}.csr -CA ca.pem -CAkey ca.key -set_serial 7 -days 30 -extfile v3.cnf -extensions {name} -out {name}.pem"));
    }
    // `x509` takes a time in the past only since OpenSSL 3.4, `ca` always did.
    fs::write(dir.join("issued.txt"), "").unwrap();
    fs::write(dir.join("ca.cnf"), "[ca]\ndefault_ca=here\n[here]\ndatabase=issued.txt\nnew_certs_dir=.\nrand_serial=yes\ndefault_md=sha256\npolicy=any\n[any]\ncommonName=supplied\n").unwrap();
    openssl("ca -batch -notext -config ca.cnf -in old.csr -cert ca.pem -keyfile ca.key -startdate 20200101000000Z -enddate 20200102000000Z -extfile v3.cnf -extensions good -out old.pem");
}

const HEAD: &str = r#"
import std.tcp { listen, connect, new_waiter, Listener, Conn, NetError, Waiter, Parked, Event };
import std.tls { tls_client, tls_client_with, tls_server, TlsClient, TlsServer };
import std.thread { spawn, start, new_atomic };
import std.time;
fn trusting() -> *TlsClient { return tls_client_with("DIR/ca.pem").unwrap(); }
fn with(name: str) -> *TlsServer { return tls_server(f"DIR/{name}.pem", f"DIR/{name}.key").unwrap(); }
fn opened() -> *Listener { return listen("127.0.0.1", 0).unwrap(); }
"#;

fn runs(name: &str, body: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    certificates(&dir.0);
    let path = dir.0.to_str().unwrap().replace('\\', "/");
    check_all(name, &format!("{HEAD}{body}").replace("DIR", &path), expected);
}

#[test]
fn tls_talks_and_refuses_the_wrong_server() {
    runs("tls_talks", r#"
fn show<T>(own r: Result<T, str>) {
    match move r { Ok(x) => println("connected"), Err(e) => println(e) }
}
fn main() {
    let l = opened();
    let port = l.port();
    let echo = spawn(move fn() -> int {
        let ends = 0;
        for i in 0..6 {
            let s = with(if i == 2 { "other" } else if i == 3 { "old" } else { "good" });
            let c = l.accept_for(20000).unwrap();
            c.set_deadline(20000);
            s.secure(c).unwrap();
            let buf = make u8[64];
            loop {
                let Ok(n) = c.read(buf) else { break; };
                if n == 0 { ends += 1; break; }
                if let Err(e) = c.write_bytes(buf[..n]) { break; }
            }
        }
        return ends;
    });
    let client = trusting();
    let c = client.connect("localhost", port, 20000).unwrap();
    c.set_deadline(20000);
    println(c.write("hello"));
    let two = make u8[2];
    println(c.read(two), two);
    println(c.wait_readable(0), c.try_read(two, 0), c.read(two));   // what is left of a record
    println(c.try_read(two, 0));
    c.finish();
    println(c.write("more").is_err(), c.read(two));
    show<*Conn>(client.connect("127.0.0.1", port, 20000));
    show<*Conn>(client.connect("localhost", port, 20000));          // for example.com
    show<*Conn>(client.connect("localhost", port, 20000));          // its time is over
    show<*Conn>(tls_client().unwrap().connect("localhost", port, 20000));
    show<*Conn>(client.connect(".localhost", port, 20000));
    show<*Conn>(client.connect("", port, 20000));

    // Not every server talks TLS, and not every client.
    let plain = connect("127.0.0.1", port, 20000).unwrap();
    plain.write("GET / HTTP/1.1\r\n\r\n").unwrap();
    println(echo.join());
    let l2 = opened();
    let p2 = l2.port();
    let wrong = spawn(move fn() -> bool { return l2.accept_for(20000).unwrap().write("HTTP/1.1 400 Bad\r\n\r\n").is_ok(); });
    println(client.connect("localhost", p2, 20000).is_err(), wrong.join());

    // What a client wrote before it left must arrive, even if it read nothing.
    let l4 = opened();
    let p4 = l4.port();
    let all = spawn(move fn() -> int {
        let whole = 0;
        let buf = make u8[64];
        for i in 0..20 {
            let c = l4.accept_for(20000).unwrap();
            c.set_deadline(20000);
            with("good").secure(c).unwrap();
            if c.read(buf) == Ok(5) && c.read(buf) == Ok(0) { whole += 1; }
        }
        return whole;
    });
    for i in 0..20 { client.connect("127.0.0.1", p4, 20000).unwrap().write("hello").unwrap(); }
    println(all.join());
    let l3 = opened();
    show<*Conn>(client.connect("localhost", l3.port(), 100));       // nobody answers

    show<*TlsServer>(tls_server("DIR/good.pem", "DIR/ca.key"));
    show<*TlsServer>(tls_server("DIR/none.pem", "DIR/ca.key"));
    show<*TlsClient>(tls_client_with("DIR/good.key"));
    let twice = connect("127.0.0.1", l3.port(), 20000).unwrap();
    let s = with("good");
    show<bool>(s.secure(twice));
    show<bool>(s.clone().secure(twice));
}
"#, "\
Ok(5)
Ok(2) [104, 101]
true Ok(Some(2)) Ok(1)
Ok(None)
true Ok(0)
connected
the certificate is not trusted: hostname mismatch
the certificate is not trusted: certificate has expired
the certificate is not trusted: unable to get local issuer certificate
this is no host name
this is no host name
2
true true
20
timeout
cannot read the key: key values mismatch
cannot read the certificate: No such file or directory
cannot read the trusted certificates: no certificate or crl found
connected
the connection has TLS already
");
}

/// `localhost.` is the same host as `localhost`, and the check is as strict.
#[test]
fn tls_takes_a_name_with_a_dot_at_the_end() {
    runs("tls_dot", r#"
fn show<T>(own r: Result<T, str>) {
    match move r { Ok(x) => println("connected"), Err(e) => println(e) }
}
fn main() {
    let l = opened();
    let port = l.port();
    let t = start(move fn() {
        for i in 0..4 {
            let c = l.accept_for(20000).unwrap();
            c.set_deadline(20000);
            with(if i == 1 { "other" } else { "good" }).secure(c).unwrap();
            let buf = make u8[8];
            let _ = c.read(buf);
        }
    });
    let client = trusting();
    for i in 0..2 { show<*Conn>(client.connect("localhost.", port, 20000)); }
    show<*Conn>(client.connect("localhost", port, 20000));
    show<*Conn>(tls_client().unwrap().connect("localhost.", port, 20000));
    t.join();
    for name in [".", "..", ".localhost."] { show<*Conn>(client.connect(name, port, 20000)); }
}
"#, "\
connected
the certificate is not trusted: hostname mismatch
connected
the certificate is not trusted: unable to get local issuer certificate
this is no host name
this is no host name
this is no host name
");
}

/// A missing name of a file is an error. It must not mean what the system trusts.
#[test]
fn tls_takes_no_missing_files() {
    runs("tls_null", r#"
fn why<T>(own r: Result<T, str>) -> bool {
    match move r { Ok(x) => { println("accepted"); }, Err(e) => { println(e); } }
    return true;
}
fn main() {
    let none: str = null;
    why<*TlsClient>(tls_client_with(none));
    why<*TlsClient>(tls_client_with(null));
    why<*TlsServer>(tls_server(none, "DIR/good.key"));
    why<*TlsServer>(tls_server("DIR/good.pem", none));
    why<*TlsClient>(tls_client());
}
"#, "\
no file with trusted certificates was given
no file with trusted certificates was given
no file with a certificate was given
no file with a key was given
accepted
");
}

/// Large answers, slow readers and records that are larger than the buffer.
#[test]
fn tls_works_with_a_waiter() {
    runs("tls_waiter", r#"
struct Job { got: int; own out: *StrBuf; sent: int; }
fn turn(w: *Waiter<*Job>, own p: *Parked<*Job>) {
    if p.event != Event.Ready { println(p.event); return; }
    let j = p.value;
    let buf = make u8[7];
    if j.out.len == 0 {
        match p.conn.try_read(buf, 0) {
            Ok(None) => {}
            Ok(Some(0)) => return,
            Ok(Some(n)) => {
                j.got += n;
                if j.got == 1000 { for i in 0..100000 { j.out.append("0123456789"); } }
            }
            Err(e) => { if e != NetError.Closed || j.got > 0 { println(e); } return; }   // the silent ones
        }
        if j.out.len == 0 { w.park_read(move p.conn, move p.value); return; }
    }
    match p.conn.try_write_buf(j.out, j.sent) {
        Ok(n) => { j.sent += n; }
        Err(e) => { println(e); return; }
    }
    if j.sent < j.out.len { w.park_write(move p.conn, move p.value); return; }
    p.conn.finish();
    j.out.clear();
    w.park_read(move p.conn, move p.value);
}
fn main() {
    let l = opened();
    let port = l.port();
    let w: *Waiter<*Job> = new_waiter();
    let left = new_atomic(0);
    for i in 0..2 {
        let mine = w.clone();
        let done = left.clone();
        start(move fn() {
            while let Some(p) = mine.next() { turn(mine, p); }
            done.add(1);
        });
    }
    let clients = spawn(move fn() -> int {
        let silent: *Vec<*Conn> = new_vec();
        for i in 0..20 { silent.push(connect("127.0.0.1", port, 20000).unwrap()); }
        let client = trusting();
        let open: *Vec<*Conn> = new_vec();
        for i in 0..10 {
            let c = client.connect("localhost", port, 20000).unwrap();
            c.set_deadline(60000);
            let text = new_strbuf();
            for k in 0..100 { text.append("abcdefghij"); }
            c.write_buf(text).unwrap();
            open.push(c);
        }
        time.sleep_ms(50);                      // nobody reads: the servers have to wait
        let total = 0;
        let buf = make u8[50000];
        for c in open {
            loop {
                let n = c.read(buf).unwrap();
                if n == 0 { break; }
                for b in buf[..n] { total += (b - '0') as int; }
            }
        }
        return total;
    });
    let server = with("good");
    for i in 0..30 {
        let c = l.accept_for(20000).unwrap();
        c.set_deadline(60000);
        server.secure(c).unwrap();
        w.park_read(c, new Job { got: 0, out: new_strbuf(), sent: 0 });
    }
    println(clients.join());
    while w.len() > 0 { time.sleep_ms(5); }
    w.close();
    while left.load() < 2 { time.sleep_ms(5); }
}
"#, "45000000\n");
}

/// Somebody between the two who cuts the connection must not make a part of the
/// answer look like all of it.
#[test]
fn tls_tells_a_cut_from_an_end() {
    runs("tls_cut", r#"
fn pass(from: *Conn, to: *Conn, buf: u8[]) -> bool {
    while let Ok(Some(n)) = from.try_read(buf, 0) {
        if n == 0 { return false; }
        to.write_bytes(buf[..n]).unwrap();
    }
    return true;
}
fn main() {
    let l = opened();
    let middle = opened();
    let port = l.port();
    let front = middle.port();
    let server = spawn(move fn() -> bool {
        let c = l.accept_for(20000).unwrap();
        c.set_deadline(20000);
        with("good").secure(c).unwrap();
        let buf = make u8[10];
        let n = c.read(buf).unwrap();
        c.write("a part").unwrap();
        return c.read(buf) == Err(NetError.Closed);
    });
    let between = spawn(move fn() -> bool {
        let a = middle.accept_for(20000).unwrap();
        let b = connect("127.0.0.1", port, 20000).unwrap();
        a.set_deadline(20000);
        b.set_deadline(20000);
        let buf = make u8[4096];
        while pass(a, b, buf) && pass(b, a, buf) { time.sleep_ms(1); if a.wait_readable(300) || b.wait_readable(300) { continue; } break; }
        return true;
    });
    let c = trusting().connect("localhost", front, 20000).unwrap();
    c.set_deadline(20000);
    c.write("go").unwrap();
    let buf = make u8[100];
    println(c.read(buf), c.read(buf));
    println(between.join(), server.join());
}
"#, "Ok(6) Err(Closed)\ntrue true\n");
}

#[test]
fn tls_server_answers_many_and_ends_slow_handshakes() {
    let dir = TestDir(temp_test_dir("tls_server"));
    certificates(&dir.0);
    let path = dir.0.to_str().unwrap().replace('\\', "/");
    let source = dir.0.join("client.qed");
    fs::write(&source, format!("{HEAD}{}", r#"
import std.os;
fn main() -> int {
    let port = os.args()[0].parse_int().unwrap();
    let client = trusting();
    let open: *Vec<*Conn> = new_vec();
    for i in 0..60 { open.push(client.connect("localhost", port, 20000).unwrap()); }
    let good = 0;
    let buf = make u8[1024];
    for round in 0..5 {
        for c in open {
            c.set_deadline(20000);
            c.write("GET /health HTTP/1.1\r\nHost: x\r\n\r\n").unwrap();
            let n = c.read(buf).unwrap();
            if n > 12 && buf[9..12] == ['2', '0', '0'] { good += 1; }
        }
    }
    println(good);
    return 0;
}
"#).replace("DIR", &path)).unwrap();
    let client = bin_path(&dir.0, "client");
    build(source.to_str().unwrap(), &client, "c");
    let bin = bin_path(&dir.0, "server");
    build("examples/server/tls.qed", &bin, "c");
    let start = |timeout: &str| {
        let mut server = Stopped(Command::new(&bin)
            .args(["--port", "0", "--workers", "2", "--timeout", timeout, "--quiet", "--cert", &format!("{path}/good.pem"), "--key", &format!("{path}/good.key")])
            .stdout(Stdio::piped()).spawn().unwrap());
        let first = BufReader::new(server.0.stdout.take().unwrap()).lines().next().unwrap().unwrap();
        assert!(first.starts_with("listening on https://"), "{first}");
        (server, first.rsplit(':').next().unwrap().to_string())
    };
    let (_server, port) = start("15000");
    let hello = "\u{16}\u{3}\u{1}\u{2}\0\u{1}\0\u{1}";
    let slow: Vec<_> = (0..10).flat_map(|_| ["", hello]).map(|begin| open(&port, begin)).collect();
    for i in 0..20 { drop(open(&port, &hello[..i % 9])); }
    let out = Command::new(&client).arg(&port).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "300", "{}", String::from_utf8_lossy(&out.stderr));
    drop(slow);

    // A handshake that goes on and on has one limit as a whole.
    let (_server, port) = start("400");
    let mut drip = open(&port, hello);
    let started = Instant::now();
    while started.elapsed() < Duration::from_secs(10) && drip.write_all(b"a").is_ok() { std::thread::sleep(Duration::from_millis(20)); }
    assert!(started.elapsed() < Duration::from_secs(5), "{:?}", started.elapsed());
}

/// Only programs that import the module need OpenSSL, and they say so.
#[cfg(target_os = "linux")]
#[test]
fn tls_is_linked_only_on_demand() {
    use std::os::unix::fs::PermissionsExt;
    let dir = TestDir(temp_test_dir("tls_link"));
    let compile = |name: &str, body: &str, path: &str| {
        let source = dir.0.join(format!("{name}.qed"));
        fs::write(&source, body).unwrap();
        Command::new(env!("CARGO_BIN_EXE_qedc")).arg("build").arg(&source).arg("-o").arg(dir.0.join(name)).env("PATH", path).output().unwrap()
    };
    let path = std::env::var("PATH").unwrap();
    let tcp = "import std.tcp;\nfn main() { println(tcp.connect(\"127.0.0.1\", 1, 1000).is_ok()); }";
    let tls = "import std.tls;\nfn main() { println(tls.tls_client().is_ok()); }";
    for (name, body, linked) in [("tcp", tcp, false), ("tls", tls, true)] {
        let out = compile(name, body, &path);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let libraries = Command::new("ldd").arg(dir.0.join(name)).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&libraries.stdout).contains("libssl"), linked, "{name}");
    }
    // A computer without the headers.
    let cc = dir.0.join("cc");
    fs::write(&cc, "#!/bin/sh\necho 'fatal error: openssl/ssl.h: No such file or directory' >&2\nexit 1\n").unwrap();
    fs::set_permissions(&cc, fs::Permissions::from_mode(0o755)).unwrap();
    let out = compile("none", tls, &format!("{}:{path}", dir.0.display()));
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && said.contains("install libssl-dev"), "{said}");
}
