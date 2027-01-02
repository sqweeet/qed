use std::collections::HashSet;

use crate::diagnostics::escape_json;
use crate::memory::UncheckedFree;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationStatus {
    Proven,
    RuntimeChecked,
    /// An `assert`, `panic`, `unwrap` or `expect` of the program that may stop
    /// it. Strict mode allows it.
    Asserted,
    /// The same inside of the standard library.
    LibraryCheck,
    Disproven,
}

#[derive(Debug, Clone)]
pub struct ProofObligation {
    pub function: String,
    pub kind: String,
    pub description: String,
    pub file: String,
    pub line: usize,
    pub status: ObligationStatus,
    pub counterexample: Option<Vec<(String, i128)>>,
    /// The part of an unproven goal that does not follow from what is known.
    pub missing: Option<String>,
}

#[derive(Debug, Clone)]
pub struct VerificationReport {
    pub obligations: Vec<ProofObligation>,
    /// Reads and writes through raw pointers whose allocation is not known:
    /// function, position in the source, and whether it writes. Nothing checks
    /// them, so the report has to say how many there are.
    pub raw_accesses: HashSet<(String, usize, usize, bool)>,
    /// Plain pointers that are freed or get an owner, one entry per place.
    pub unchecked_frees: Vec<UncheckedFree>,
    /// The tests of the program, in the order they run.
    pub tests: Vec<TestCase>,
    /// The file and line of a question, see `prover::facts_at`, and what is
    /// known in front of it in each function that has it.
    pub asked: Option<(String, usize)>,
    pub facts: Vec<(String, Vec<String>)>,
}

#[derive(Debug, Clone)]
pub struct TestCase {
    pub name: String,
    pub file: String,
    pub line: usize,
}

impl VerificationReport {
    pub fn new() -> Self {
        Self {
            obligations: Vec::new(),
            raw_accesses: HashSet::new(),
            unchecked_frees: Vec::new(),
            tests: Vec::new(),
            asked: None,
            facts: Vec::new(),
        }
    }

    pub fn proven_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Proven)
            .count()
    }

    /// The obligations that are left to the running program. `assert_count` has
    /// the checks that the program asked for.
    pub fn runtime_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::RuntimeChecked)
            .count()
    }

    /// Something the program states about itself is not proven.
    pub(super) fn leaves_a_claim(&self) -> bool {
        self.obligations.iter().any(|o| {
            let stated = ["prove", "ensures", "invariant"].iter().any(|kind| o.kind.starts_with(kind));
            stated && o.status == ObligationStatus::RuntimeChecked
        })
    }

    pub fn assert_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Asserted)
            .count()
    }

    /// The checks and the asserts of the program that are not proven.
    pub(super) fn open_count(&self) -> (usize, usize) {
        (self.runtime_count(), self.assert_count())
    }

    pub fn library_check_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::LibraryCheck)
            .count()
    }

    /// The line below a summary for the checks that `Q.E.D.` does not cover.
    pub fn library_note(&self) -> String {
        match self.library_check_count() {
            0 => String::new(),
            1 => "\n  1 check inside the standard library stays at run time".into(),
            n => format!("\n  {n} checks inside the standard library stay at run time"),
        }
    }

    /// What the program itself leaves to run time, for the end of a summary.
    pub fn runtime_note(&self) -> String {
        let all = self.runtime_count() + self.assert_count();
        match self.assert_count() {
            0 => format!("{all} runtime-checked"),
            n => format!("{all} runtime-checked ({n} by assert)"),
        }
    }

    /// `Q.E.D.` only if every claim and check of the program itself is proven.
    /// `library_note` and `unchecked_note` say what it does not cover.
    pub fn verdict(&self) -> &'static str {
        match (self.disproven_count(), self.runtime_count(), self.assert_count()) {
            (0, 0, 0) => "Q.E.D.",
            (0, 0, _) => "OK (asserts remain)",
            (0, ..) => "OK (hybrid)",
            _ => "FAILED",
        }
    }

    pub fn disproven_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Disproven)
            .count()
    }

    /// The number of unchecked places for the end of a summary, if any.
    pub fn unchecked_note(&self) -> String {
        let accesses = match self.raw_accesses.len() {
            0 => String::new(),
            1 => ", 1 unchecked raw access".into(),
            n => format!(", {n} unchecked raw accesses"),
        };
        match self.unchecked_frees.len() {
            0 => accesses,
            1 => accesses + ", 1 unchecked free of a plain pointer",
            n => format!("{accesses}, {n} unchecked frees of plain pointers"),
        }
    }

    pub fn format_text(&self, title: &str) -> String {
        let mut out = String::new();
        out.push_str(&format!("Verification report ({}):\n", title));
        for o in &self.obligations {
            let tag = match o.status {
                ObligationStatus::Proven => "[PROVEN] ",
                ObligationStatus::RuntimeChecked | ObligationStatus::Asserted => "[RUNTIME]",
                ObligationStatus::LibraryCheck => "[LIBRARY]",
                ObligationStatus::Disproven => "[FAILED] ",
            };
            out.push_str(&format!(
                "  {} {}: {} ({}) [{}:{}]\n",
                tag, o.function, o.kind, o.description, o.file, o.line
            ));
            if let Some(ce) = &o.counterexample {
                let parts: Vec<String> = ce.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
                out.push_str(&format!("             counterexample: {}\n", parts.join(", ")));
            }
            if let Some(missing) = &o.missing {
                out.push_str(&format!("             not known here: {missing}\n"));
            }
        }
        for place in &self.unchecked_frees {
            let what = if place.freed { "is freed" } else { "gets an owner that frees it" };
            let name = place.pointer.as_ref().map(|name| format!(" '{name}'")).unwrap_or_default();
            out.push_str(&format!(
                "  [UNCHECKED] {}: plain pointer{name} {what} [{}:{}]\n",
                place.function, place.file, place.line
            ));
        }
        out.push_str(&format!(
            "Summary: {} proven, {}, {} disproven{} — {}{}\n",
            self.proven_count(),
            self.runtime_note(),
            self.disproven_count(),
            self.unchecked_note(),
            self.verdict(),
            self.library_note()
        ));
        out
    }

    pub fn to_json(&self) -> String {
        let items: Vec<String> = self
            .obligations
            .iter()
            .map(|o| {
                let status = match o.status {
                    ObligationStatus::Proven => "proven",
                    ObligationStatus::RuntimeChecked | ObligationStatus::Asserted => "runtime_checked",
                    ObligationStatus::LibraryCheck => "library_check",
                    ObligationStatus::Disproven => "disproven",
                };
                let ce = match &o.counterexample {
                    Some(entries) => {
                        let pairs: Vec<String> = entries
                            .iter()
                            .map(|(k, v)| format!("\"{}\":{}", escape_json(k), v))
                            .collect();
                        format!("{{{}}}", pairs.join(","))
                    }
                    None => "null".to_string(),
                };
                let missing = match &o.missing {
                    Some(text) => format!("\"{}\"", escape_json(text)),
                    None => "null".to_string(),
                };
                format!(
                    "{{\"function\":\"{}\",\"kind\":\"{}\",\"description\":\"{}\",\"file\":\"{}\",\"line\":{},\"status\":\"{}\",\"counterexample\":{},\"missing\":{}}}",
                    escape_json(&o.function),
                    escape_json(&o.kind),
                    escape_json(&o.description),
                    escape_json(&o.file),
                    o.line,
                    status,
                    ce,
                    missing
                )
            })
            .collect();
        let frees = self.unchecked_frees.iter().map(|place| {
            format!(
                "{{\"function\":\"{}\",\"pointer\":\"{}\",\"file\":\"{}\",\"line\":{}}}",
                escape_json(&place.function),
                escape_json(place.pointer.as_deref().unwrap_or_default()),
                escape_json(&place.file),
                place.line
            )
        });
        let frees: Vec<String> = frees.collect();
        format!(
            "{{\"ok\":{},\"proven\":{},\"runtime_checked\":{},\"asserts\":{},\"library_checks\":{},\"disproven\":{},\"unchecked_raw_accesses\":{},\"unchecked_frees\":[{}],\"obligations\":[{}]}}",
            self.disproven_count() == 0,
            self.proven_count(),
            self.runtime_count() + self.assert_count(),
            self.assert_count(),
            self.library_check_count(),
            self.disproven_count(),
            self.raw_accesses.len(),
            frees.join(","),
            items.join(",")
        )
    }
}

impl Default for VerificationReport {
    fn default() -> Self {
        Self::new()
    }
}
