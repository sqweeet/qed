use super::*;

use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::Stdio;
use std::sync::atomic::{AtomicBool, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub(super) struct NbRequest {
    pub(super) method: String,
    pub(super) target: String,
    headers: Vec<(String, String)>,
    pub(super) body: Vec<u8>,
}

impl NbRequest {
    pub(super) fn path(&self) -> &str {
        self.target.split('?').next().unwrap_or(&self.target)
    }

    pub(super) fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

fn nb_find(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn nb_read_chunked(stream: &mut TcpStream, mut data: Vec<u8>) -> Vec<u8> {
    let mut tmp = [0u8; 4096];
    let mut pos = 0usize;
    let mut out = Vec::new();
    loop {
        while nb_find(&data[pos..], b"\r\n").is_none() {
            match stream.read(&mut tmp) {
                Ok(0) | Err(_) => return out,
                Ok(n) => data.extend_from_slice(&tmp[..n]),
            }
        }
        let line_end = pos + nb_find(&data[pos..], b"\r\n").unwrap();
        let line = String::from_utf8_lossy(&data[pos..line_end]);
        let size = usize::from_str_radix(line.split(';').next().unwrap_or("").trim(), 16)
            .unwrap_or(0);
        pos = line_end + 2;
        if size == 0 {
            return out;
        }
        while data.len() < pos + size + 2 {
            match stream.read(&mut tmp) {
                Ok(0) | Err(_) => return out,
                Ok(n) => data.extend_from_slice(&tmp[..n]),
            }
        }
        out.extend_from_slice(&data[pos..pos + size]);
        pos += size + 2;
    }
}

fn nb_read_request(stream: &mut TcpStream) -> Option<NbRequest> {
    let mut buf = Vec::new();
    let mut tmp = [0u8; 4096];
    let head_end = loop {
        if let Some(pos) = nb_find(&buf, b"\r\n\r\n") {
            break pos + 4;
        }
        if buf.len() > 65536 {
            return None;
        }
        match stream.read(&mut tmp) {
            Ok(0) | Err(_) => return None,
            Ok(n) => buf.extend_from_slice(&tmp[..n]),
        }
    };
    let head = String::from_utf8_lossy(&buf[..head_end - 4]).to_string();
    let mut lines = head.split("\r\n");
    let mut first = lines.next()?.split_whitespace();
    let method = first.next()?.to_string();
    let target = first.next()?.to_string();
    let mut headers = Vec::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.push((k.trim().to_ascii_lowercase(), v.trim().to_string()));
        }
    }
    if headers.iter().any(|(k, v)| {
        k == "expect" && v.to_ascii_lowercase().contains("100-continue")
    }) {
        let _ = stream.write_all(b"HTTP/1.1 100 Continue\r\n\r\n");
        let _ = stream.flush();
    }
    let initial_body = buf[head_end..].to_vec();
    let chunked = headers
        .iter()
        .any(|(k, v)| k == "transfer-encoding" && v.to_ascii_lowercase().contains("chunked"));
    let body = if chunked {
        nb_read_chunked(stream, initial_body)
    } else {
        let need = headers
            .iter()
            .find(|(k, _)| k == "content-length")
            .and_then(|(_, v)| v.parse::<usize>().ok())
            .unwrap_or(0);
        let mut b = initial_body;
        while b.len() < need {
            match stream.read(&mut tmp) {
                Ok(0) | Err(_) => break,
                Ok(n) => b.extend_from_slice(&tmp[..n]),
            }
        }
        b.truncate(need.min(b.len()));
        b
    };
    Some(NbRequest { method, target, headers, body })
}

pub(super) struct NbServer {
    pub(super) port: u16,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
    log: Arc<Mutex<Vec<NbRequest>>>,
}

impl NbServer {
    pub(super) fn start<F>(handler: F) -> Self
    where
        F: Fn(&NbRequest, &mut TcpStream) -> io::Result<()> + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let port = listener.local_addr().unwrap().port();
        let stop = Arc::new(AtomicBool::new(false));
        let stop_thread = stop.clone();
        let log = Arc::new(Mutex::new(Vec::new()));
        let log_thread = log.clone();
        let handler = Arc::new(handler);
        let handle = thread::spawn(move || {
            while !stop_thread.load(AtomicOrdering::SeqCst) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_millis(1500)));
                        let _ = stream.set_write_timeout(Some(Duration::from_millis(2000)));
                        if let Some(req) = nb_read_request(&mut stream) {
                            log_thread.lock().unwrap().push(req.clone());
                            let _ = handler(&req, &mut stream);
                            let _ = stream.flush();
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => break,
                }
            }
        });
        NbServer { port, stop, handle: Some(handle), log }
    }

    pub(super) fn requests(&self) -> Vec<NbRequest> {
        self.log.lock().unwrap().clone()
    }
}

impl Drop for NbServer {
    fn drop(&mut self) {
        self.stop.store(true, AtomicOrdering::SeqCst);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

pub(super) fn nb_send(
    stream: &mut TcpStream,
    status: &str,
    headers: &[(&str, &str)],
    body: &[u8],
) -> io::Result<()> {
    let mut head = format!("HTTP/1.1 {}\r\n", status);
    for (k, v) in headers {
        head.push_str(&format!("{}: {}\r\n", k, v));
    }
    if !status.starts_with("204") && !status.starts_with("304") {
        head.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    head.push_str("Connection: close\r\n\r\n");
    stream.write_all(head.as_bytes())?;
    if !body.is_empty() {
        stream.write_all(body)?;
    }
    stream.flush()
}

pub(super) fn nb_send_pattern(
    stream: &mut TcpStream,
    status: &str,
    headers: &[(&str, &str)],
    size: usize,
) -> io::Result<()> {
    let mut head = format!("HTTP/1.1 {}\r\n", status);
    for (k, v) in headers {
        head.push_str(&format!("{}: {}\r\n", k, v));
    }
    head.push_str(&format!(
        "Content-Length: {}\r\nConnection: close\r\n\r\n",
        size
    ));
    stream.write_all(head.as_bytes())?;
    let mut chunk = vec![0u8; 65536];
    let mut offset = 0usize;
    while offset < size {
        let n = chunk.len().min(size - offset);
        for (j, b) in chunk[..n].iter_mut().enumerate() {
            *b = ((offset + j) % 251) as u8;
        }
        stream.write_all(&chunk[..n])?;
        offset += n;
    }
    stream.flush()
}

pub(super) fn nb_pattern_sum(size: usize) -> i64 {
    let full = (size / 251) as i64;
    let rem = (size % 251) as i64;
    full * (0..251i64).sum::<i64>() + (0..rem).sum::<i64>()
}

pub(super) fn nb_qstr(path: &Path) -> String {
    format!("{:?}", path.to_string_lossy())
}

pub(super) fn nb_render(template: &str, port: u16, replacements: &[(&str, String)]) -> String {
    let mut src = template.replace("__PORT__", &port.to_string());
    for (key, value) in replacements {
        src = src.replace(key, value);
    }
    src
}

pub(super) fn nb_run_qed(dir: &Path, name: &str, src: &str, timeout: Duration) -> String {
    let entry = dir.join(format!("{}.qed", name));
    fs::write(&entry, src).unwrap();
    let bin = bin_path(dir, &format!("{}_bin", name));
    qed::compile_to_binary(&entry, &bin, &BuildOptions::default())
        .unwrap_or_else(|e| panic!("compile {} failed:\n{}", name, e));
    let stdout_path = dir.join(format!("{}.stdout", name));
    let stderr_path = dir.join(format!("{}.stderr", name));
    let stdout_file = fs::File::create(&stdout_path).unwrap();
    let stderr_file = fs::File::create(&stderr_path).unwrap();
    let mut child = Command::new(&bin)
        .stdout(Stdio::from(stdout_file))
        .stderr(Stdio::from(stderr_file))
        .spawn()
        .unwrap_or_else(|e| panic!("spawn {} failed: {}", name, e));
    let start = Instant::now();
    let status = loop {
        match child.try_wait().unwrap() {
            Some(status) => break status,
            None => {
                if start.elapsed() > timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!(
                        "{} timed out after {:?}; stdout:\n{}\nstderr:\n{}",
                        name,
                        timeout,
                        fs::read_to_string(&stdout_path).unwrap_or_default(),
                        fs::read_to_string(&stderr_path).unwrap_or_default()
                    );
                }
                thread::sleep(Duration::from_millis(20));
            }
        }
    };
    let stdout = fs::read_to_string(&stdout_path)
        .unwrap_or_default()
        .replace("\r\n", "\n");
    let stderr = fs::read_to_string(&stderr_path).unwrap_or_default();
    assert!(
        status.success(),
        "{} exited with {:?}\nstdout:\n{}\nstderr:\n{}",
        name,
        status.code(),
        stdout,
        stderr
    );
    stdout
}

pub(super) fn nb_dir_names(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

pub(super) fn nb_assert_multipart(req: &NbRequest, field: &str, filename: &str, payload: &[u8]) {
    let content_type = req.header("content-type").expect("missing content-type");
    assert!(
        content_type.to_ascii_lowercase().starts_with("multipart/form-data"),
        "unexpected content-type: {}",
        content_type
    );
    let boundary = content_type
        .split(';')
        .find_map(|part| {
            let part = part.trim();
            part.strip_prefix("boundary=")
                .or_else(|| part.strip_prefix("BOUNDARY="))
        })
        .expect("missing multipart boundary")
        .trim()
        .trim_matches('"');
    let marker = format!("--{}", boundary);
    assert!(
        req.body.starts_with(marker.as_bytes()),
        "multipart body must start with boundary"
    );
    let head_end = nb_find(&req.body, b"\r\n\r\n").expect("missing part header end") + 4;
    let part_head = String::from_utf8_lossy(&req.body[..head_end]).to_ascii_lowercase();
    assert_eq!(
        part_head.matches("content-disposition").count(),
        1,
        "expected exactly one multipart part: {}",
        part_head
    );
    assert!(
        part_head.contains(&format!("name=\"{}\"", field.to_ascii_lowercase())),
        "missing field name: {}",
        part_head
    );
    let filename_pos = part_head
        .find("filename=\"")
        .expect("missing filename attribute")
        + "filename=\"".len();
    let filename_len = part_head[filename_pos..]
        .find('"')
        .expect("unterminated filename attribute");
    let seen_filename = &part_head[filename_pos..filename_pos + filename_len];
    assert_eq!(seen_filename, filename.to_ascii_lowercase());
    assert!(
        !seen_filename.contains('/') && !seen_filename.contains('\\'),
        "filename must be basename only: {}",
        seen_filename
    );
    assert!(
        part_head.contains("content-type: application/octet-stream"),
        "missing octet-stream content type: {}",
        part_head
    );
    let closing = format!("\r\n--{}--", boundary);
    let part_len = nb_find(&req.body[head_end..], closing.as_bytes())
        .expect("missing closing multipart boundary");
    assert_eq!(&req.body[head_end..head_end + part_len], payload);
    assert_eq!(
        req.body
            .windows(marker.len())
            .filter(|w| *w == marker.as_bytes())
            .count(),
        2,
        "expected exactly one multipart part"
    );
}
