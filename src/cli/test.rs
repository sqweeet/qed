//! `qedc test`: runs the tests of a compiled test binary.
//!
//! The binary runs all tests in one process and reports each one that passes.
//! When it stops early, the next test in order is the one that failed, and the
//! binary starts again with the test after it. So a failure costs a restart,
//! and a crash cannot take the other tests with it.
use std::io::{self, Read};
use std::ops::Range;
use std::path::Path;
use std::process::{Command, ExitStatus};

use crate::diagnostics::escape_json;
use crate::prover::TestCase;

use super::stdout_bytes;

pub(super) struct Outcome<'a> {
    pub passed: usize,
    pub failed: Vec<&'a TestCase>,
}

pub(super) fn run<'a>(
    binary: &Path,
    args: &[String],
    tests: &'a [TestCase],
    filter: Option<&str>,
) -> io::Result<Outcome<'a>> {
    let mut outcome = Outcome { passed: 0, failed: Vec::new() };
    for mut range in chosen(tests, filter) {
        while !range.is_empty() {
            let (passed, status) = run_range(binary, args, tests, &range)?;
            outcome.passed += passed;
            range.start += passed;
            if range.is_empty() {
                break;
            }
            let test = &tests[range.start];
            stdout_bytes(format!("[FAIL] {} ({}:{}){}\n", test.name, test.file, test.line, reason(status)).as_bytes());
            outcome.failed.push(test);
            range.start += 1;
        }
    }
    Ok(outcome)
}

/// The tests whose name contains the filter, as ranges of neighbours.
fn chosen(tests: &[TestCase], filter: Option<&str>) -> Vec<Range<usize>> {
    let mut ranges: Vec<Range<usize>> = Vec::new();
    for (index, test) in tests.iter().enumerate() {
        if !filter.is_none_or(|text| test.name.contains(text)) {
            continue;
        }
        match ranges.last_mut() {
            Some(last) if last.end == index => last.end += 1,
            _ => ranges.push(index..index + 1),
        }
    }
    ranges
}

/// Runs neighbours in one process and passes their output on as it comes.
fn run_range(
    binary: &Path,
    args: &[String],
    tests: &[TestCase],
    range: &Range<usize>,
) -> io::Result<(usize, ExitStatus)> {
    // One pipe for both streams keeps the message of a failure in its place. The
    // command is gone after this statement, so only the child can write.
    let (mut output, both) = io::pipe()?;
    let mut child = Command::new(binary)
        .args(args)
        .env("QED_TESTS", format!("{}:{}", range.start, range.end))
        .stdout(both.try_clone()?)
        .stderr(both)
        .spawn()?;
    let (mut passed, mut unread, mut chunk) = (0, Vec::new(), [0; 8192]);
    loop {
        let n = match output.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        stdout_bytes(&chunk[..n]);
        unread.extend_from_slice(&chunk[..n]);
        while passed < range.len() {
            let mark = format!("[PASS] {}", tests[range.start + passed].name);
            let Some(end) = find_line_end(&unread, mark.as_bytes()) else { break };
            unread.drain(..end);
            passed += 1;
        }
        // Only the last line can still grow into a mark.
        let line = unread.iter().rposition(|&b| b == b'\n').map_or(0, |at| at + 1);
        if !tests[range.clone()].iter().any(|test| test.name.contains('\n')) {
            unread.drain(..line);
        }
    }
    Ok((passed, child.wait()?))
}

/// The end of the first line that ends with `mark`.
fn find_line_end(text: &[u8], mark: &[u8]) -> Option<usize> {
    let ends = |at: usize| {
        let rest = &text[at + mark.len()..];
        let line = rest.strip_prefix(b"\r").unwrap_or(rest);
        line.starts_with(b"\n").then(|| text.len() - line.len() + 1)
    };
    (0..(text.len() + 1).saturating_sub(mark.len()))
        .filter(|&at| text[at..].starts_with(mark))
        .find_map(ends)
}

/// Why a test failed, unless its own message says so.
fn reason(status: ExitStatus) -> String {
    if let Some(fault) = super::fault::of(status) {
        return format!(": {}", fault.text);
    }
    match status.code() {
        Some(1) => String::new(),
        Some(code) => format!(": ended the program with exit code {code}"),
        None => ": stopped".to_string(),
    }
}

impl Outcome<'_> {
    pub fn text(&self) -> String {
        let (sign, failed) = (if self.failed.is_empty() { "Q.E.D. " } else { "" }, self.failed.len());
        let mut text = format!("{sign}Tests: {} passed, {failed} failed.\n", self.passed);
        for test in &self.failed {
            text += &format!("  {} ({}:{})\n", test.name, test.file, test.line);
        }
        text
    }

    pub fn failures_to_json(&self) -> String {
        let failed = self.failed.iter().map(|test| {
            let (name, file) = (escape_json(&test.name), escape_json(&test.file));
            format!("{{\"name\":\"{name}\",\"file\":\"{file}\",\"line\":{}}}", test.line)
        });
        let failed = failed.collect::<Vec<_>>().join(",");
        format!("{{\"ok\":false,\"tests\":{{\"passed\":{},\"failed\":[{failed}]}}}}", self.passed)
    }
}
