use std::collections::HashSet;

use crate::diagnostics::escape_json;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationStatus {
    Proven,
    RuntimeChecked,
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
    pub counterexample: Option<Vec<(String, i64)>>,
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
    /// The tests of the program, in the order they run.
    pub tests: Vec<TestCase>,
    /// Assertions that are not proven. The program checks them, and what comes
    /// after relies on them.
    pub asserts: Vec<Assertion>,
    /// The file and line of a question, see `prover::facts_at`, and what is
    /// known in front of it in each function that has it.
    pub asked: Option<(String, usize)>,
    pub facts: Vec<(String, Vec<String>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Assertion {
    pub function: String,
    pub file: String,
    pub line: usize,
    pub text: String,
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
            tests: Vec::new(),
            asserts: Vec::new(),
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

    pub fn disproven_count(&self) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Disproven)
            .count()
    }

    /// The number of unchecked accesses for the end of a summary, if any.
    pub fn unchecked_note(&self) -> String {
        match self.raw_accesses.len() {
            0 => String::new(),
            1 => ", 1 unchecked raw access".into(),
            n => format!(", {n} unchecked raw accesses"),
        }
    }

    pub fn format_text(&self, title: &str) -> String {
        let mut out = String::new();
        out.push_str(&format!("Q.E.D. Verification Report ({}):\n", title));
        for o in &self.obligations {
            let tag = match o.status {
                ObligationStatus::Proven => "[PROVEN] ",
                ObligationStatus::RuntimeChecked => "[RUNTIME]",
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
        for a in &self.asserts {
            out.push_str(&format!("  [ASSERT]  {}: {} [{}:{}]\n", a.function, a.text, a.file, a.line));
        }
        let status_tail = if self.disproven_count() == 0 && self.runtime_count() == 0 {
            "Q.E.D."
        } else if self.disproven_count() == 0 {
            "OK (hybrid)"
        } else {
            "FAILED"
        };
        out.push_str(&format!(
            "Summary: {} proven, {} runtime-checked, {} disproven{} — {}\n",
            self.proven_count(),
            self.runtime_count(),
            self.disproven_count(),
            self.unchecked_note(),
            status_tail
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
                    ObligationStatus::RuntimeChecked => "runtime_checked",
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
        let asserts: Vec<String> = self
            .asserts
            .iter()
            .map(|a| {
                format!(
                    "{{\"function\":\"{}\",\"text\":\"{}\",\"file\":\"{}\",\"line\":{}}}",
                    escape_json(&a.function),
                    escape_json(&a.text),
                    escape_json(&a.file),
                    a.line
                )
            })
            .collect();
        format!(
            "{{\"ok\":{},\"proven\":{},\"runtime_checked\":{},\"disproven\":{},\"unchecked_raw_accesses\":{},\"asserts\":[{}],\"obligations\":[{}]}}",
            self.disproven_count() == 0,
            self.proven_count(),
            self.runtime_count(),
            self.disproven_count(),
            self.raw_accesses.len(),
            asserts.join(","),
            items.join(",")
        )
    }
}

impl Default for VerificationReport {
    fn default() -> Self {
        Self::new()
    }
}
