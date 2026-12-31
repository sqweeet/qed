//! The kinds of claims, and what reports and errors say about each.
use crate::prover::empty::Source;
use crate::syntax::ast::Type;

pub(super) enum Claim<'t> {
    Prove { text: &'t str, message: Option<&'t str> },
    Contract { code: &'static str, kind: &'t str, text: &'t str },
    /// The contract behind `v[i]` of a `Vec` or a text, which follows the rule of slices.
    Element { kind: &'t str, text: &'t str },
    Bounds,
    /// The ends or the step of a range: the condition and what a program says
    /// when it does not hold.
    Range { text: &'t str, failure: &'t str },
    Length,
    Divisor,
    /// A cast to an enum, or a match that relies on its variants.
    Cast { ty: &'t Type },
    Match { ty: &'t Type },
    /// Something was stored in the value before it is used.
    Filled { ty: &'t Type, source: &'t Source },
}

impl Claim<'_> {
    pub(super) fn code(&self) -> &'static str {
        match self {
            Claim::Prove { .. } => "E0400",
            Claim::Contract { code, .. } => code,
            Claim::Element { .. } => "E0402",
            Claim::Bounds | Claim::Range { .. } | Claim::Length => "E0405",
            Claim::Divisor => "E0404",
            Claim::Cast { .. } => "E0314",
            Claim::Match { .. } => "E0319",
            Claim::Filled { .. } => "E0409",
        }
    }

    /// The kind and description shown in the report.
    pub(super) fn title(&self) -> (&str, &str) {
        match self {
            Claim::Prove { text, .. } => ("prove", text),
            Claim::Contract { kind, text, .. } | Claim::Element { kind, text } => (kind, text),
            Claim::Bounds => ("array bounds", "0 <= idx && idx < len"),
            Claim::Range { text, .. } => ("range bounds", text),
            Claim::Length => ("allocation size", "len >= 0"),
            Claim::Divisor => ("division safety", "divisor != 0"),
            Claim::Cast { .. } => ("enum cast", "value is a variant"),
            Claim::Match { .. } => ("exhaustive match", "value is a variant"),
            Claim::Filled { .. } => ("empty value", "something was stored in it"),
        }
    }

    /// The message and hint for a goal with a counterexample.
    pub(super) fn refuted(&self, function: &str) -> (String, &'static str) {
        match self {
            Claim::Prove { text, message } => {
                let extra = message.map(|m| format!(" ({m})")).unwrap_or_default();
                (
                    format!("proof failed: '{text}' is disproven{extra}"),
                    "strengthen preconditions ('requires'), add a branch check, or fix the logic",
                )
            }
            Claim::Contract { kind, text, .. } | Claim::Element { kind, text } => (
                format!("{kind} '{text}' disproven in '{function}'"),
                "fix the logic or strengthen preconditions to eliminate the counterexample",
            ),
            Claim::Bounds => (
                "array index out of bounds (0 <= idx && idx < len)".into(),
                "guard with `if i >= 0 && i < arr.len` or add a loop `invariant`",
            ),
            Claim::Range { failure, .. } => (
                failure.to_string(),
                "check the range with `if` before, or add `requires` for it",
            ),
            Claim::Length => (
                "allocation length must be non-negative (len >= 0)".into(),
                "add `requires len >= 0` or guard with `if len >= 0`",
            ),
            Claim::Divisor => (
                "possible division by zero".into(),
                "add `requires divisor != 0` or guard with `if divisor != 0`",
            ),
            Claim::Cast { .. } | Claim::Match { .. } | Claim::Filled { .. } => self.unproven(),
        }
    }

    /// The claim as the program states it.
    pub(super) fn text(&self) -> Option<&str> {
        match self {
            Claim::Prove { text, .. } | Claim::Contract { text, .. } | Claim::Element { text, .. } => Some(text),
            _ => None,
        }
    }

    /// The message and hint for a goal that strict mode cannot leave to a check.
    pub(super) fn unproven(&self) -> (String, &'static str) {
        match self {
            Claim::Prove { text, .. } => (
                format!("proof obligation '{text}' could not be proven statically"),
                "add linear 'requires'/'invariant' facts or use runtime 'assert(...)'",
            ),
            Claim::Contract { kind, text, .. } | Claim::Element { kind, text } => (
                format!("{kind} '{text}' could not be statically proven in strict mode"),
                "simplify to linear integer arithmetic or run without --strict",
            ),
            Claim::Bounds => (
                "cannot statically prove array bounds in strict mode".into(),
                "add a loop `invariant i >= 0 && i <= arr.len` or `requires` clause",
            ),
            Claim::Range { text, .. } => (
                format!("cannot statically prove in strict mode that the range fits: {text}"),
                "check the range with `if` before, or add `requires` for it",
            ),
            Claim::Length => (
                "cannot statically prove allocation length >= 0 in strict mode".into(),
                "add `requires len >= 0` or guard with `if len >= 0`",
            ),
            Claim::Divisor => (
                "cannot statically prove divisor != 0 in strict mode".into(),
                "guard with `if divisor != 0` or add a `requires` clause",
            ),
            Claim::Cast { ty } => (
                format!("the number may not be a variant of '{ty}'"),
                "compare it with the numbers of the variants first, or use `match` on the `int`",
            ),
            Claim::Match { ty } => (
                format!("match on '{ty}' may get a value that is not one of its variants"),
                "add a `_ => { ... }` arm: zeroed storage, C code and pointer casts can hold any number",
            ),
            Claim::Filled { ty, .. } => (
                format!("this value of type '{ty}' may be empty: nothing shows that something was stored in it"),
                "write the values as a list `[a, b]`, add them to a `Vec`, or store an `Option` of the type",
            ),
        }
    }
}
