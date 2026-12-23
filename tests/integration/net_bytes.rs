use super::*;
use std::io::Write;
use std::time::Duration;

#[path = "net_fixture.rs"]
mod fixture;
use fixture::*;

#[test]
fn test_net_bytes_get_binary_headers_status_errors_and_validation() {
    let dir = temp_test_dir("net_bytes_get");
    let _cleanup = TestDir(dir.clone());
    let server = NbServer::start(|req, stream| match req.path() {
        "/bin" => nb_send(
            stream,
            "200 OK",
            &[
                ("X-Qed-Test", "binary"),
                ("Content-Type", "application/octet-stream"),
            ],
            &[0, 255, 16, 128, 0],
        ),
        "/empty" => nb_send(stream, "200 OK", &[("X-Empty", "1")], &[]),
        "/redirect" => nb_send(stream, "302 Found", &[("Location", "/bin")], b"moved"),
        "/missing" => nb_send(stream, "404 Not Found", &[], &[255, 0]),
        "/custom" => nb_send(
            stream,
            "202 Accepted",
            &[("X-Method", req.method.as_str())],
            &[0, 1, 255],
        ),
        _ => nb_send(stream, "404 Not Found", &[], &[]),
    });
    let src = nb_render(
        r#"import net;
fn main() -> int {
    let base = "http://127.0.0.1:__PORT__";
    let r = net.get_bytes(base + "/bin");
    println("bin", r.ok(), r.status, r.body.len, r.body[0] as int, r.body[1] as int,
        r.body[2] as int, r.body[3] as int, r.body[4] as int, r.error.len,
        r.header("x-qed-test"), r.header("content-type"), r.header("nope").len);

    let e = net.get_bytes(base + "/empty");
    println("empty", e.ok(), e.status, e.body.len, e.error.len);

    let red = net.get_bytes(base + "/redirect");
    println("redir", red.ok(), red.status, red.error.len, red.body.len, red.header("location"));

    let nf = net.get_bytes(base + "/missing");
    println("missing", nf.ok(), nf.status, nf.error.len, nf.body.len,
        nf.body[0] as int, nf.body[1] as int);

    let data: u8[] = [0 as u8, 255 as u8, 66 as u8];
    let h = ["X-Qed: ok"];
    let put = net.request_bytes("PUT", base + "/custom", h, data, 2000);
    println("put", put.ok(), put.status, put.error.len, put.body.len,
        put.body[0] as int, put.body[1] as int, put.body[2] as int, put.header("x-method"));

    let bad_url = net.get_bytes("ftp://127.0.0.1/bad");
    println("badurl", bad_url.ok(), bad_url.status, bad_url.error, bad_url.body.len);

    let empty = make u8[0];
    let bad_h = ["X-Bad: ok\r\nInjected: yes"];
    let bh = net.request_bytes("GET", base + "/bin", bad_h, empty, 1000);
    println("badhdr", bh.ok(), bh.status, bh.error);
    let bad_host = ["Host: evil"];
    let bh2 = net.request_bytes("GET", base + "/bin", bad_host, empty, 1000);
    println("badhost", bh2.ok(), bh2.status, bh2.error);
    return 0;
}
"#,
        server.port,
        &[],
    );
    let out = nb_run_qed(&dir, "get_bytes", &src, Duration::from_secs(10));
    assert_eq!(
        out,
        concat!(
            "bin true 200 5 0 255 16 128 0 0 binary application/octet-stream 0\n",
            "empty true 200 0 0\n",
            "redir false 302 0 5 /bin\n",
            "missing false 404 0 2 255 0\n",
            "put true 202 0 3 0 1 255 PUT\n",
            "badurl false 0 invalid_url 0\n",
            "badhdr false 0 invalid_header\n",
            "badhost false 0 invalid_header\n",
        )
    );
    let requests = server.requests();
    assert_eq!(requests.len(), 5, "unexpected requests: {:?}", requests);
    let paths: Vec<&str> = requests.iter().map(|r| r.path()).collect();
    assert_eq!(paths, ["/bin", "/empty", "/redirect", "/missing", "/custom"]);
    let custom = requests.iter().find(|r| r.path() == "/custom").unwrap();
    assert_eq!(custom.method, "PUT");
    assert_eq!(custom.body, [0u8, 255, 66]);
    assert_eq!(custom.header("x-qed"), Some("ok"));
}

#[test]
fn test_net_bytes_binary_post_and_multipart_upload() {
    let dir = temp_test_dir("net_bytes_post");
    let _cleanup = TestDir(dir.clone());
    let source_dir = dir.join("in");
    fs::create_dir_all(&source_dir).unwrap();
    let source_path = source_dir.join("payload.bin");
    let payload = [0u8, 1, 255, 13, 10, 65, 0];
    fs::write(&source_path, payload).unwrap();
    let missing_path = dir.join("absent.bin");

    let server = NbServer::start(|req, stream| match req.path() {
        "/echo" => {
            let ct = req.header("content-type").unwrap_or("").to_string();
            nb_send(stream, "201 Created", &[("X-CT", ct.as_str())], &req.body)
        }
        "/empty-post" => nb_send(stream, "200 OK", &[], &[]),
        "/upload" => nb_send(stream, "200 OK", &[("X-Done", "yes")], &[0, 255]),
        _ => nb_send(stream, "404 Not Found", &[], &[]),
    });
    let src = nb_render(
        r#"import net;
fn main() -> int {
    let base = "http://127.0.0.1:__PORT__";
    let data: u8[] = [0 as u8, 255 as u8, 13 as u8, 10 as u8, 0 as u8, 65 as u8, 66 as u8];
    let r = net.post_bytes(base + "/echo", data, "application/x-qed-binary");
    println("post", r.ok(), r.status, r.error.len, r.body.len,
        r.body[0] as int, r.body[1] as int, r.body[2] as int, r.body[3] as int,
        r.body[4] as int, r.body[5] as int, r.body[6] as int, r.header("x-ct"));

    let empty = make u8[0];
    let e = net.post_bytes(base + "/empty-post", empty, "application/octet-stream");
    println("empty-post", e.ok(), e.status, e.error.len, e.body.len);

    let up = net.upload_file(base + "/upload", "file", __SOURCE__);
    println("upload", up.ok(), up.status, up.error.len, up.body.len,
        up.body[0] as int, up.body[1] as int, up.header("x-done"));

    let bad_type = net.post_bytes(base + "/echo", data, "");
    println("badtype", bad_type.ok(), bad_type.status, bad_type.error);
    let bad_type2 = net.post_bytes(base + "/echo", data, "text/plain\r\nX: y");
    println("badtype2", bad_type2.ok(), bad_type2.status, bad_type2.error);
    let bad_f1 = net.upload_file(base + "/upload", "", __SOURCE__);
    println("badfield1", bad_f1.ok(), bad_f1.status, bad_f1.error);
    let bad_f2 = net.upload_file(base + "/upload", "a\r\nb", __SOURCE__);
    println("badfield2", bad_f2.ok(), bad_f2.status, bad_f2.error);
    let bad_p1 = net.upload_file(base + "/upload", "file", "");
    println("badpath1", bad_p1.ok(), bad_p1.status, bad_p1.error);
    let bad_p2 = net.upload_file(base + "/upload", "file", "a\r\nb");
    println("badpath2", bad_p2.ok(), bad_p2.status, bad_p2.error);
    let missing = net.upload_file(base + "/upload?x=missing", "file", __MISSING__);
    println("missing", missing.ok(), missing.status, missing.error, missing.body.len);
    return 0;
}
"#,
        server.port,
        &[
            ("__SOURCE__", nb_qstr(&source_path)),
            ("__MISSING__", nb_qstr(&missing_path)),
        ],
    );
    let out = nb_run_qed(&dir, "post_upload", &src, Duration::from_secs(10));
    assert_eq!(
        out,
        concat!(
            "post true 201 0 7 0 255 13 10 0 65 66 application/x-qed-binary\n",
            "empty-post true 200 0 0\n",
            "upload true 200 0 2 0 255 yes\n",
            "badtype false 0 invalid_argument\n",
            "badtype2 false 0 invalid_argument\n",
            "badfield1 false 0 invalid_argument\n",
            "badfield2 false 0 invalid_argument\n",
            "badpath1 false 0 invalid_argument\n",
            "badpath2 false 0 invalid_argument\n",
            "missing false 0 file 0\n",
        )
    );
    let requests = server.requests();
    assert_eq!(
        requests.iter().filter(|r| r.target == "/echo").count(),
        1,
        "unexpected echo requests: {:?}",
        requests
    );
    assert_eq!(
        requests.iter().filter(|r| r.target == "/empty-post").count(),
        1,
        "unexpected empty-post requests: {:?}",
        requests
    );
    let echo = requests.iter().find(|r| r.target == "/echo").unwrap();
    assert_eq!(echo.method, "POST");
    assert_eq!(echo.header("content-type"), Some("application/x-qed-binary"));
    assert_eq!(echo.body, [0u8, 255, 13, 10, 0, 65, 66]);

    let empty = requests.iter().find(|r| r.target == "/empty-post").unwrap();
    assert_eq!(empty.method, "POST");
    assert_eq!(empty.header("content-type"), Some("application/octet-stream"));
    assert!(empty.body.is_empty());

    assert_eq!(
        requests.iter().filter(|r| r.target == "/upload").count(),
        1,
        "invalid upload arguments must not reach the server: {:?}",
        requests
    );
    let upload = requests.iter().find(|r| r.target == "/upload").unwrap();
    assert_eq!(upload.method, "POST");
    nb_assert_multipart(upload, "file", "payload.bin", &payload);
}

#[test]
fn test_net_download_streams_large_atomic_and_preserves_file_on_errors() {
    let dir = temp_test_dir("net_download");
    let _cleanup = TestDir(dir.clone());
    let success_dir = dir.join("success");
    let empty_dir = dir.join("empty");
    let err_dir = dir.join("err");
    fs::create_dir_all(&success_dir).unwrap();
    fs::create_dir_all(&empty_dir).unwrap();
    fs::create_dir_all(&err_dir).unwrap();

    let big_target = success_dir.join("target.bin");
    let empty_target = empty_dir.join("target.bin");
    let http_keep = err_dir.join("http.bin");
    let drop_keep = err_dir.join("drop.bin");
    let redirect_keep = err_dir.join("redirect.bin");
    let absent_target = err_dir.join("absent.bin");
    let missing_parent = dir.join("no_such_dir").join("out.bin");
    fs::write(&big_target, b"STALE").unwrap();
    fs::write(&empty_target, b"OLD-204").unwrap();
    fs::write(&http_keep, b"KEEP-HTTP").unwrap();
    fs::write(&drop_keep, b"KEEP-DROP").unwrap();
    fs::write(&redirect_keep, b"KEEP-REDIR").unwrap();

    let big_size = 4 * 1024 * 1024 + 12345;
    let server = NbServer::start(move |req, stream| match req.path() {
        "/big" => nb_send_pattern(stream, "200 OK", &[("X-Big", "yes")], big_size),
        "/204" => nb_send(stream, "204 No Content", &[("X-Empty", "yes")], &[]),
        "/missing" => nb_send(stream, "404 Not Found", &[], &[0, 255, 0]),
        "/redirect" => nb_send(stream, "302 Found", &[("Location", "/big")], b"moved"),
        "/drop" => {
            stream.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Length: 65536\r\nConnection: close\r\n\r\n",
            )?;
            stream.write_all(&[0x5Au8; 4096])?;
            stream.flush()
        }
        _ => nb_send(stream, "404 Not Found", &[], &[]),
    });
    let src = nb_render(
        r#"import net;
fn main() -> int {
    let base = "http://127.0.0.1:__PORT__";
    let big = net.download(base + "/big", __BIG_TARGET__);
    println("big", big.ok(), big.status, big.error.len, big.body.len, big.header("x-big"));
    let empty = net.download(base + "/204", __EMPTY_TARGET__);
    println("204", empty.ok(), empty.status, empty.error.len, empty.body.len, empty.header("x-empty"));
    let http = net.download(base + "/missing", __HTTP_KEEP__);
    println("http", http.ok(), http.status, http.error.len, http.body.len);
    let absent = net.download(base + "/missing", __ABSENT_TARGET__);
    println("absent", absent.ok(), absent.status, absent.error.len, absent.body.len);
    let redir = net.download(base + "/redirect", __REDIRECT_KEEP__);
    println("redir", redir.ok(), redir.status, redir.error.len, redir.body.len, redir.header("location"));
    let drop = net.download(base + "/drop", __DROP_KEEP__);
    println("drop", drop.ok(), drop.status, drop.error, drop.body.len);
    let file = net.download(base + "/204?x=file", __MISSING_PARENT__);
    println("file", file.ok(), file.status, file.error, file.body.len);
    let badpath = net.download(base + "/204?x=badpath", "");
    println("badpath", badpath.ok(), badpath.status, badpath.error);
    let badcrlf = net.download(base + "/204?x=badcrlf", "a\r\nb");
    println("badcrlf", badcrlf.ok(), badcrlf.status, badcrlf.error);
    return 0;
}
"#,
        server.port,
        &[
            ("__BIG_TARGET__", nb_qstr(&big_target)),
            ("__EMPTY_TARGET__", nb_qstr(&empty_target)),
            ("__HTTP_KEEP__", nb_qstr(&http_keep)),
            ("__ABSENT_TARGET__", nb_qstr(&absent_target)),
            ("__REDIRECT_KEEP__", nb_qstr(&redirect_keep)),
            ("__DROP_KEEP__", nb_qstr(&drop_keep)),
            ("__MISSING_PARENT__", nb_qstr(&missing_parent)),
        ],
    );
    let out = nb_run_qed(&dir, "download", &src, Duration::from_secs(20));
    assert_eq!(
        out,
        concat!(
            "big true 200 0 0 yes\n",
            "204 true 204 0 0 yes\n",
            "http false 404 0 0\n",
            "absent false 404 0 0\n",
            "redir false 302 0 0 /big\n",
            "drop false 0 network 0\n",
            "file false 0 file 0\n",
            "badpath false 0 invalid_argument\n",
            "badcrlf false 0 invalid_argument\n",
        )
    );

    let big_data = fs::read(&big_target).unwrap();
    assert_eq!(big_data.len(), big_size);
    for (i, b) in big_data.iter().enumerate() {
        assert_eq!(*b, (i % 251) as u8, "big download mismatch at {}", i);
    }
    assert_eq!(nb_dir_names(&success_dir), ["target.bin"]);
    assert_eq!(fs::read(&empty_target).unwrap(), Vec::<u8>::new());
    assert_eq!(nb_dir_names(&empty_dir), ["target.bin"]);
    assert_eq!(fs::read(&http_keep).unwrap(), b"KEEP-HTTP");
    assert_eq!(fs::read(&drop_keep).unwrap(), b"KEEP-DROP");
    assert_eq!(fs::read(&redirect_keep).unwrap(), b"KEEP-REDIR");
    assert!(!absent_target.exists());
    assert_eq!(nb_dir_names(&err_dir), ["drop.bin", "http.bin", "redirect.bin"]);
    assert!(!missing_parent.exists());
    assert!(!missing_parent.parent().unwrap().exists());

    let requests = server.requests();
    assert!(
        !requests.iter().any(|r| r.target.contains("badpath") || r.target.contains("badcrlf")),
        "invalid download paths must not reach the server: {:?}",
        requests
    );
}

#[test]
fn test_net_get_bytes_exact_4mib_limit_and_overflow() {
    let dir = temp_test_dir("net_bytes_limit");
    let _cleanup = TestDir(dir.clone());
    let exact_size = 4 * 1024 * 1024;
    let over_size = exact_size + 1;
    let server = NbServer::start(move |req, stream| match req.path() {
        "/exact" => nb_send_pattern(stream, "200 OK", &[("X-Limit", "exact")], exact_size),
        "/over" => nb_send_pattern(stream, "200 OK", &[("X-Limit", "over")], over_size),
        _ => nb_send(stream, "404 Not Found", &[], &[]),
    });
    let src = nb_render(
        r#"import net;
fn main() -> int {
    let base = "http://127.0.0.1:__PORT__";
    let exact = net.get_bytes(base + "/exact");
    let sum = 0;
    for i in 0..exact.body.len {
        sum += exact.body[i] as int;
    }
    println("exact", exact.ok(), exact.status, exact.error.len, exact.body.len,
        sum, exact.header("x-limit"));
    let over = net.get_bytes(base + "/over");
    println("over", over.ok(), over.status, over.error, over.body.len);
    return 0;
}
"#,
        server.port,
        &[],
    );
    let out = nb_run_qed(&dir, "limit", &src, Duration::from_secs(20));
    assert_eq!(
        out,
        format!(
            "exact true 200 0 {} {} exact\nover false 0 too_large 0\n",
            exact_size,
            nb_pattern_sum(exact_size)
        )
    );
}

#[test]
fn binary_response_ownership_survives_nested_wrappers() {
    let dir = TestDir(temp_test_dir("net_bytes_lifetime"));
    let server = NbServer::start(|req, stream| nb_send(stream, "200 OK", &[], &req.body));
    let entry = dir.0.join("main.qed");
    let src = r#"import net;
import bytes;

fn post(url: str, data: u8[]) -> *net.ByteResponse {
    return net.post_bytes(url, data, "application/octet-stream");
}
fn relay(url: str, data: u8[]) -> *net.ByteResponse { return post(url, data); }
fn main() {
    let data = [0 as u8, 255 as u8];
    for i in 0..5 {
        let ok = relay("http://127.0.0.1:__PORT__/echo", data);
        let err = relay("invalid", data);
        assert(ok.ok() && bytes.equals(ok.body, data), "echo");
        assert(err.error == "invalid_url" && err.body.len == 0, "error response");
    }
}
"#;
    fs::write(&entry, nb_render(src, server.port, &[])).unwrap();
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        ..Default::default()
    };
    let (code, _) = compile_and_run(&dir.0, "main.qed", opts);
    assert_eq!(code, 0);
    assert_eq!(server.requests().len(), 5);
    #[cfg(target_os = "macos")]
    if Path::new("/usr/bin/leaks").is_file() {
        let out = Command::new("/usr/bin/leaks")
            .args(["-atExit", "--"])
            .arg(bin_path(&dir.0, "app_bin"))
            .output().unwrap();
        let report = String::from_utf8_lossy(&out.stdout);
        assert!(report.contains("0 leaks for 0 total leaked bytes"), "{}", report);
    }
}
