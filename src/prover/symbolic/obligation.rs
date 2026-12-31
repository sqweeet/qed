//! What a statement has to prove, and what happens when it cannot.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::linear::Form;
use crate::prover::replay::{Inputs, Replay, Site};
use crate::prover::report::{ObligationStatus, ProofObligation};
use crate::prover::solver::{Counterexample, ProveOutcome};
use crate::prover::walk::each_expr;
use crate::prover::VerifyMode;
use crate::sema::ir::{TExpr, TExprKind};
use crate::sema::names::is_written;
use crate::syntax::ast::{BinOp, Type};
use crate::syntax::reserved::is_made_up;

use super::{FnVerifier, SymState, SymVal};

/// The kind of the claim that an iteration keeps an invariant.
pub(super) const PRESERVED: &str = "invariant (preserved)";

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
        }
    }

    /// The message and hint for a goal with a counterexample.
    fn refuted(&self, function: &str) -> (String, &'static str) {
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
            Claim::Cast { .. } | Claim::Match { .. } => self.unproven(),
        }
    }

    /// The claim as the program states it.
    fn text(&self) -> Option<&str> {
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
        }
    }
}

/// Could the evaluation end the program or never end?
fn may_stop(cond: &TExpr) -> bool {
    let mut found = false;
    each_expr(cond, &mut |e| {
        found |= match &e.kind {
            TExprKind::Binary { op: BinOp::Div | BinOp::Mod, rhs, .. } => {
                e.ty.is_integer() && !matches!(rhs.kind, TExprKind::IntLit(divisor) if divisor != 0)
            }
            TExprKind::IndexLoad { is_slice, .. } => *is_slice,
            TExprKind::Call { .. } | TExprKind::CallIndirect { .. } => true,
            TExprKind::NewArray { .. } | TExprKind::MakeSlice { .. } => true,
            _ => false,
        }
    });
    found
}

impl<'a> FnVerifier<'a> {
    pub(super) fn oblige(
        &mut self,
        state: &mut SymState,
        goal: Form,
        claim: Claim,
        span: Span,
        site: Site,
    ) -> Result<(), CompileError> {
        self.is_kept(state, goal, claim, span, site).map(drop)
    }

    /// Proves a goal or leaves its check in the program. Either way the goal
    /// holds afterwards, except for a cast: the checks are in every `match`.
    /// True if the program certainly keeps the check.
    fn is_kept(
        &mut self,
        state: &mut SymState,
        goal: Form,
        claim: Claim,
        span: Span,
        site: Site,
    ) -> Result<bool, CompileError> {
        // Nothing stops the program right after a cast that is wrong.
        let holds_after = !matches!(claim, Claim::Cast { .. });
        if !self.is_recording() {
            if holds_after {
                state.assume(goal);
            }
            return Ok(false);
        }
        let outcome = self.prove(state, &goal);
        self.checks.visit(site.0, site.1, matches!(outcome, ProveOutcome::Proven));
        if matches!(outcome, ProveOutcome::Proven) {
            self.record(&claim, span, ObligationStatus::Proven, None);
            if matches!(claim, Claim::Prove { .. }) {
                // Other goals follow from facts of the path. This one may be
                // the step a later proof needs.
                state.assume(goal);
            }
            return Ok(false);
        }
        let mut allowed = Vec::new();
        if let ProveOutcome::Disproven(model) = &outcome {
            if self.refutes(model, &claim, state, &goal) {
                let failing = match (site.1, &claim) {
                    _ if self.inside.is_some() => self.inside.as_ref().map_or(site, |inside| inside.site),
                    (Check::Invariant(i), Claim::Contract { kind: PRESERVED, .. }) => (site.0, Check::Preserved(i)),
                    _ => site,
                };
                // Only a number that is no variant gets to the last arm of a
                // match in vain. Nothing here says that there is one.
                let is_doubt = matches!(claim, Claim::Match { .. });
                if let Some(values) = self.replay(model, state, &goal, failing, is_doubt) {
                    return Err(self.refuted(&claim, values, span));
                }
            }
            allowed = self.format_model(model, state);
        }
        let missing = self.missing(state, &goal).filter(|part| Some(part.as_str()) != claim.text());
        if self.mode == VerifyMode::Strict {
            let (message, hint) = claim.unproven();
            let mut hints: Vec<String> = Vec::new();
            hints.extend(missing.map(|part| format!("not known here: {part}")));
            hints.extend(describe(&allowed).map(|values| format!("what is known here still allows {values}")));
            hints.push(hint.to_string());
            let hint = hints.join("; ");
            return Err(self.error(claim.code(), span, message).with_hint(hint));
        }
        self.record(&claim, span, ObligationStatus::RuntimeChecked, None);
        if let Some(last) = self.report.obligations.last_mut() {
            last.missing = missing;
        }
        if holds_after {
            state.assume(goal);
        }
        Ok(true)
    }

    /// `oblige` for the condition of a `prove`. Once it is proven, the program
    /// does not evaluate it. A call in it that never returns, or a check in it
    /// that would stop the program, then tells nothing about what follows.
    pub(super) fn oblige_apart(
        &mut self,
        state: &mut SymState,
        cond: &'a TExpr,
        claim: Claim,
        site: Site,
    ) -> Result<(), CompileError> {
        let before = may_stop(cond).then(|| state.clone());
        let goal = self.eval(cond, state)?.form();
        let Some(mut before) = before else { return self.oblige(state, goal, claim, site.0, site) };
        before.skipped = true;
        if self.unreachable(state) {
            // Certainly no value: that is not a proof.
            *state = before.clone();
        }
        if !self.is_kept(state, goal, claim, site.0, site)? {
            *state = before;
        }
        Ok(())
    }

    fn refuted(&mut self, claim: &Claim, values: Vec<(String, i64)>, span: Span) -> CompileError {
        self.record(claim, span, ObligationStatus::Disproven, Some(values.clone()));
        let (message, hint) = claim.refuted(&self.func.name);
        self.error(claim.code(), span, message).with_counterexample(values).with_hint(hint)
    }

    /// The values with which the check really fails. Where the function cannot
    /// be run here, the model has to be about its inputs alone, or the check
    /// has to fail each time the program gets there, whatever the values are.
    /// With `is_doubt` only a run that fails counts.
    fn replay(&mut self, model: &Counterexample, state: &SymState, goal: &Form, site: Site, is_doubt: bool) -> Option<Vec<(String, i64)>> {
        let given = model.values.range(..self.inputs);
        let inputs: Inputs = given.map(|(&var, &value)| (self.solver.symbol(var).name.clone(), value)).collect();
        let shown = self.format_model(model, state);
        match self.machine.as_mut()?.replay(self.func, &inputs, site) {
            Replay::Holds => None,
            Replay::Unknown if is_doubt => None,
            Replay::Unknown if model.inputs_only && !state.skipped => Some(shown),
            Replay::Unknown => self.proven(state, &goal.negate()).then(Vec::new),
            Replay::Fails { inputs, locals } => {
                let mut values = inputs;
                values.retain(|(name, value)| *value != 0 || shown.iter().any(|(other, _)| other == name));
                // The state of a callee's contract is about other variables.
                if self.inside.as_ref().is_some_and(|inside| inside.callee.is_some()) {
                    return Some(values);
                }
                // A parameter may have another value by now than its input.
                let is_param = |slot| self.func.params.iter().any(|(_, param, _)| *param == slot);
                for (slot, value) in locals.into_iter().filter(|(slot, _)| !is_param(*slot)) {
                    let name = &self.func.slot_names[slot];
                    let name = match state.env.get(&slot) {
                        Some(SymVal::Lin(_)) => name.clone(),
                        Some(SymVal::Slice(_) | SymVal::Str(_)) => format!("{name}.len"),
                        _ => continue,
                    };
                    if is_visible(&name) && values.iter().all(|(other, _)| *other != name) {
                        values.push((name, value));
                    }
                }
                Some(values)
            }
        }
    }

    /// Records a goal that holds by the way the compiler built the code.
    pub(super) fn given(
        &mut self,
        state: &mut SymState,
        goal: Form,
        claim: Claim,
        span: Span,
        site: Site,
    ) {
        if self.is_recording() {
            self.checks.visit(site.0, site.1, true);
            self.record(&claim, span, ObligationStatus::Proven, None);
        }
        state.assume(goal);
    }

    /// An `assert` stays in the program and strict mode allows it, but the
    /// report has to say that it can stop the program, unless it always holds.
    /// Those of the standard library are no claims of the program: they have
    /// their own count.
    /// The ones in a `test` block are the test.
    pub(super) fn count_assert(&mut self, state: &mut SymState, goal: &Form, message: &str, span: Span) {
        if !self.is_recording() || self.func.is_test {
            return;
        }
        let status = match self.prove(state, goal) {
            ProveOutcome::Proven => ObligationStatus::Proven,
            _ if self.func.is_library => ObligationStatus::LibraryCheck,
            _ => ObligationStatus::Asserted,
        };
        let line = self.func.source.get(span.start..).and_then(|rest| rest.lines().next()).unwrap_or_default();
        let call = line.split(';').next().unwrap_or_default().trim_end();
        let inside = |name: &str| {
            let args = call.strip_prefix(name)?.strip_prefix('(')?;
            Some(args.strip_suffix([')', ',']).unwrap_or(args))
        };
        // The compiler writes some of them itself, for example for `step`.
        let (kind, text) = match (inside("assert"), inside("panic").or_else(|| inside("__qed_panic"))) {
            (Some(text), _) => ("assert", text),
            (_, Some(text)) => ("panic", text.strip_suffix(", at").unwrap_or(text)),
            _ => ("assert", message),
        };
        // A `defer` runs on several ways out. One open way is enough.
        let same = |o: &&mut ProofObligation| o.kind == kind && o.line == span.line && o.description == text;
        if let Some(known) = self.report.obligations.iter_mut().find(same) {
            if known.status == ObligationStatus::Proven {
                known.status = status;
            }
            return;
        }
        let missing = (kind == "assert" && status == ObligationStatus::Asserted).then(|| self.missing(state, goal)).flatten();
        let missing = missing.filter(|part| !text.starts_with(part.as_str()));
        let count = self.report.obligations.len();
        self.record_as(kind, text, span, status, None);
        if let Some(added) = self.report.obligations.get_mut(count) {
            added.missing = missing;
        }
    }

    /// Strict mode has to reject any counterexample. Hybrid mode has a runtime
    /// check to fall back on where the counterexample may never happen.
    fn refutes(
        &mut self,
        model: &Counterexample,
        claim: &Claim,
        state: &SymState,
        goal: &Form,
    ) -> bool {
        if self.mode == VerifyMode::Strict {
            return true;
        }
        match claim {
            // The caller cannot be blamed for a field of a borrowed object, nor
            // for a value that a loop may never reach, unless no value will do.
            Claim::Contract { code: "E0402", .. } => {
                !model.uses_fields && !model.uses_loops || self.proven(state, &goal.negate())
            }
            Claim::Prove { .. } | Claim::Contract { .. } => true,
            _ => self.proven(state, &goal.negate()),
        }
    }

    pub(super) fn error(&self, code: &'static str, span: Span, message: impl Into<String>) -> CompileError {
        let (span, message) = match &self.inside {
            Some(inside) => (inside.span, format!("{}: {}", inside.claim, message.into())),
            None => (span, message.into()),
        };
        CompileError::with_span(code, &self.func.file, &self.func.source, span, message)
    }

    fn record(
        &mut self,
        claim: &Claim,
        span: Span,
        status: ObligationStatus,
        counterexample: Option<Vec<(String, i64)>>,
    ) {
        let (kind, description) = claim.title();
        self.record_as(kind, description, span, status, counterexample);
    }

    pub(super) fn record_as(
        &mut self,
        kind: &str,
        description: &str,
        span: Span,
        status: ObligationStatus,
        counterexample: Option<Vec<(String, i64)>>,
    ) {
        // The program does not contain these functions.
        if is_written(&self.func.name) && status == ObligationStatus::Proven {
            return;
        }
        self.report.obligations.push(ProofObligation {
            function: self.func.name.clone(),
            kind: kind.to_string(),
            description: description.to_string(),
            file: self.func.file.clone(),
            line: self.inside.as_ref().map_or(span, |inside| inside.span).line,
            status,
            counterexample,
            missing: None,
        });
    }

    /// Values for the visible unknowns of the model and of the current locals.
    /// A local no assumption speaks about can hold anything in its range.
    pub(super) fn format_model(
        &self,
        model: &Counterexample,
        state: &SymState,
    ) -> Vec<(String, i64)> {
        let mut values = model.values.clone();
        for val in state.env.values() {
            let len = match val {
                SymVal::Lin(e) | SymVal::Slice(e) => Some(e),
                SymVal::Str(id) => state.text.get(id),
                _ => None,
            };
            for &(var, _) in len.iter().flat_map(|e| &e.terms) {
                let (lo, hi) = self.solver.symbol(var).range;
                values.entry(var).or_insert(0i128.clamp(lo, hi) as i64);
            }
        }
        // A name may stand for several values: what the caller passed is the one
        // to show, or else the last.
        let mut shown: Vec<(bool, String, i64)> = Vec::new();
        for (var, value) in values {
            let name = &self.solver.symbol(var).name;
            match shown.iter_mut().find(|(_, other, _)| other == name) {
                Some((is_input, _, old)) if !*is_input => *old = value,
                Some(_) => {}
                None if is_visible(name) => shown.push((var < self.inputs, name.clone(), value)),
                None => {}
            }
        }
        shown.into_iter().map(|(_, name, value)| (name, value)).collect()
    }
}

/// `i = 5 and n = 4`, for the few values a reader can take in.
fn describe(values: &[(String, i64)]) -> Option<String> {
    let shown: Vec<String> = values.iter().take(6).map(|(name, value)| format!("{name} = {value}")).collect();
    (!shown.is_empty()).then(|| shown.join(" and "))
}

/// A program can use the name. The compiler makes others up.
pub(super) fn is_visible(name: &str) -> bool {
    !is_made_up(name) && !name.contains(' ')
}
