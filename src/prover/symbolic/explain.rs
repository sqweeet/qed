//! Says what is known in the words of the program: at a line someone asks
//! about, and which part of a goal is missing where a proof failed.
use crate::diagnostics::Span;
use crate::prover::hash::HashMap;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::report::Assertion;
use crate::sema::names::is_written;
use crate::sema::ir::{TExpr, TFunction, TStmt};
use crate::syntax::ast::BinOp;

use super::obligation::is_visible;
use super::{FnVerifier, SymState, SymVal};

/// Longer sums help nobody.
const MAX_TERMS: usize = 4;

/// The unknowns that have a name here: `var = name - shift`.
type Names = HashMap<usize, (String, i128)>;

impl FnVerifier<'_> {
    /// Notes what is known in front of the statement, if someone asks.
    pub(super) fn note_facts(&mut self, stmt: &TStmt, state: &SymState) {
        let Some((file, line)) = &self.report.asked else { return };
        if !self.is_recording() || self.func.file != *file || line_of(stmt) != Some(*line) {
            return;
        }
        let facts = self.facts(state);
        let entry = (self.func.name.clone(), facts);
        if !self.report.facts.contains(&entry) {
            self.report.facts.push(entry);
        }
    }

    /// Lists an assertion that later proofs rely on. Those of a test are what
    /// it is for.
    pub(super) fn note_assert(&mut self, cond: &TExpr, span: Span, state: &SymState, form: &Form) {
        if !self.is_recording() || self.func.is_test || is_written(&self.func.name) || self.proven(state, form) {
            return;
        }
        let line = self.func.source.lines().nth(cond.span.line.saturating_sub(1)).unwrap_or_default().trim();
        let found = Assertion {
            function: self.func.name.clone(),
            file: self.func.file.clone(),
            line: span.line,
            text: line.to_string(),
        };
        // A `defer` runs on several ways out.
        if !self.report.asserts.contains(&found) {
            self.report.asserts.push(found);
        }
    }

    /// The parts of a goal that do not follow from what is known here. None if
    /// they have no short form in the words of the program.
    pub(super) fn missing(&mut self, state: &SymState, goal: &Form) -> Option<String> {
        let names = self.names(state);
        let mut parts = Vec::new();
        conjuncts(goal, &mut parts);
        parts.retain(|part| !self.proven(state, part));
        let shown: Option<Vec<String>> = parts.iter().map(|part| self.show(part, &names)).collect();
        shown.filter(|shown| !shown.is_empty()).map(|shown| shown.join(" and "))
    }

    fn facts(&self, state: &SymState) -> Vec<String> {
        let names = self.names(state);
        let mut facts = Vec::new();
        let mut add = |fact: String| {
            if !facts.contains(&fact) {
                facts.push(fact);
            }
        };
        let mut slots: Vec<_> = state.env.iter().filter(|(slot, _)| is_visible(&self.func.slot_names[**slot])).collect();
        slots.sort_unstable_by_key(|(slot, _)| **slot);
        for (slot, val) in slots {
            let name = &self.func.slot_names[*slot];
            match val {
                SymVal::Lin(e) => self.value_fact(name, e, &names).into_iter().for_each(&mut add),
                SymVal::Slice(e) => self.value_fact(&format!("{name}.len"), e, &names).into_iter().for_each(&mut add),
                SymVal::Str(id) => {
                    let len = state.text.get(id).and_then(|e| self.value_fact(&format!("{name}.len"), e, &names));
                    len.into_iter().for_each(&mut add);
                }
                SymVal::Null => add(format!("{name} == null")),
                SymVal::NonNull => add(format!("{name} != null")),
                _ => {}
            }
        }
        // The fields in use, by their own names.
        let mut named: Vec<_> = names.iter().filter(|(_, (name, shift))| name.contains('.') && *shift == 0).collect();
        named.sort_unstable();
        for (var, (name, _)) in named {
            self.value_fact(name, &LinExpr::var(*var), &names).into_iter().for_each(&mut add);
        }
        let mut rows = Vec::new();
        state.path.iter().for_each(|cond| conjuncts(cond.form(), &mut rows));
        let equal = |row: &Form| match row {
            Form::Le(row) => row.expr.scale(-1).is_some_and(|other| rows.contains(&Form::le(&other, &LinExpr::constant(0)))),
            _ => false,
        };
        for row in &rows {
            // `i >= -1` says nothing new next to `i >= 0`.
            let stronger = |other: &Form| match (row, other) {
                (Form::Le(a), Form::Le(b)) => a.expr.terms == b.expr.terms && a.expr.constant < b.expr.constant,
                _ => false,
            };
            if rows.iter().any(stronger) {
                continue;
            }
            let shown = match row {
                // Each side of an equation has a row, one is enough.
                Form::Le(sum) if equal(row) && sum.expr.terms.first().is_some_and(|(_, factor)| *factor < 0) => None,
                Form::Le(sum) if equal(row) => self.relation(&sum.expr, &names, true),
                row => self.show(row, &names),
            };
            shown.into_iter().for_each(&mut add);
        }
        facts
    }

    /// `i == 5`, `k == i + 1`, or the range of an unknown if its type has a
    /// wider one.
    fn value_fact(&self, name: &str, value: &LinExpr, names: &Names) -> Option<String> {
        match value.terms[..] {
            [] => Some(format!("{name} == {}", value.constant)),
            [(var, 1)] if value.constant == 0 && names.get(&var).is_some_and(|(known, _)| known == name) => {
                let (lo, hi) = self.solver.symbol(var).range;
                let (wide_lo, wide_hi) = (i128::from(i64::MIN), i128::from(i64::MAX));
                match (lo > wide_lo, hi < wide_hi && !name.ends_with(".len")) {
                    (true, true) => Some(format!("{lo} <= {name} <= {hi}")),
                    (true, false) => Some(format!("{name} >= {lo}")),
                    (false, true) => Some(format!("{name} <= {hi}")),
                    (false, false) => None,
                }
            }
            _ => {
                let sum = self.sum(value, names)?;
                (sum != name).then(|| format!("{name} == {sum}"))
            }
        }
    }

    /// A name for each unknown that the program can write down at this point.
    /// What a variable held before it changed has none.
    fn names(&self, state: &SymState) -> Names {
        let mut names = Names::default();
        let mut found: Vec<(String, &LinExpr)> = Vec::new();
        let mut slots: Vec<_> = state.env.iter().collect();
        slots.sort_unstable_by_key(|(slot, _)| **slot);
        for (slot, val) in slots {
            let name = &self.func.slot_names[*slot];
            match val {
                SymVal::Lin(e) => found.push((name.clone(), e)),
                SymVal::Slice(e) => found.push((format!("{name}.len"), e)),
                SymVal::Str(id) => found.extend(state.text.get(id).map(|e| (format!("{name}.len"), e))),
                _ => {}
            }
        }
        let mut fields: Vec<_> = state.fields.iter().collect();
        fields.sort_unstable_by_key(|(place, _)| **place);
        for (_, val) in fields {
            if let SymVal::Lin(e) | SymVal::Slice(e) = val {
                if let [(var, 1)] = e.terms[..] {
                    // An unknown read from a field is named after its place.
                    let name = &self.solver.symbol(var).name;
                    if e.constant == 0 && name.contains('.') {
                        found.push((name.clone(), e));
                    }
                }
            }
        }
        // The variable itself is a better name than another one plus one.
        for exact in [true, false] {
            for (name, value) in &found {
                if let [(var, 1)] = value.terms[..] {
                    if is_visible(name) && (value.constant == 0) == exact {
                        names.entry(var).or_insert_with(|| (name.clone(), value.constant));
                    }
                }
            }
        }
        names
    }

    fn show(&self, form: &Form, names: &Names) -> Option<String> {
        match form {
            Form::Le(row) => self.relation(&row.expr, names, false),
            Form::And(a, b) => Some(format!("{} and {}", self.show(a, names)?, self.show(b, names)?)),
            Form::Or(a, b) => {
                let side = |form: &Form| {
                    let text = self.show(form, names)?;
                    Some(if text.contains(" and ") { format!("({text})") } else { text })
                };
                let text = format!("{} or {}", side(a)?, side(b)?);
                (text.len() <= 100).then_some(text)
            }
            Form::True | Form::False | Form::Opaque => None,
        }
    }

    /// `sum <= 0` with every term on the side where it is positive.
    fn relation(&self, sum: &LinExpr, names: &Names, equal: bool) -> Option<String> {
        if sum.terms.is_empty() || sum.terms.len() > MAX_TERMS {
            return None;
        }
        let (mut left, mut right) = (Vec::new(), Vec::new());
        let mut constant = sum.constant;
        for &(var, factor) in &sum.terms {
            let (name, shift) = self.name(var, names)?;
            constant = constant.checked_sub(factor.checked_mul(shift)?)?;
            let term = if factor.abs() == 1 { name } else { format!("{} * {name}", factor.abs()) };
            if factor > 0 { left.push(term) } else { right.push(term) }
        }
        let sign = |strict: &'static str, other: &'static str| if equal { "==" } else if constant == 1 { strict } else { other };
        // `a - b + 1 <= 0` is `a < b`.
        let rest = if constant == 1 && !equal { 0 } else { constant };
        let side = |terms: &[String], number: i128| match (terms.is_empty(), number) {
            (true, n) => n.to_string(),
            (false, 0) => terms.join(" + "),
            (false, n) if n < 0 => format!("{} - {}", terms.join(" + "), n.unsigned_abs()),
            (false, n) => format!("{} + {n}", terms.join(" + ")),
        };
        Some(if left.is_empty() {
            format!("{} {} {}", side(&right, 0), sign(">", ">="), rest)
        } else if right.is_empty() {
            format!("{} {} {}", side(&left, 0), sign("<", "<="), -rest)
        } else if rest <= 0 {
            format!("{} {} {}", side(&left, 0), sign("<", "<="), side(&right, -rest))
        } else {
            format!("{} {} {}", side(&left, rest), sign("<", "<="), side(&right, 0))
        })
    }

    fn sum(&self, value: &LinExpr, names: &Names) -> Option<String> {
        if value.terms.len() > MAX_TERMS {
            return None;
        }
        let mut text = String::new();
        let mut constant = value.constant;
        for &(var, factor) in &value.terms {
            let (name, shift) = self.name(var, names)?;
            constant = constant.checked_sub(factor.checked_mul(shift)?)?;
            text += match (text.is_empty(), factor < 0) {
                (true, true) => "-",
                (true, false) => "",
                (false, true) => " - ",
                (false, false) => " + ",
            };
            if factor.abs() != 1 {
                text += &format!("{} * ", factor.abs());
            }
            text += &name;
        }
        match constant {
            0 => {}
            n if n < 0 => text += &format!(" - {}", n.unsigned_abs()),
            n => text += &format!(" + {n}"),
        }
        Some(text)
    }

    /// The name of an unknown, or the product or quotient that it stands for.
    fn name(&self, var: usize, names: &Names) -> Option<(String, i128)> {
        if let Some(name) = names.get(&var) {
            return Some(name.clone());
        }
        // Terms are made of older unknowns, so this ends.
        let is_this = |value: &LinExpr| value.constant == 0 && value.terms == [(var, 1)];
        let (term, _) = self.terms.iter().find(|(_, value)| is_this(value))?;
        let sign = match term.op {
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            _ => return None,
        };
        let side = |e: &LinExpr| {
            let text = if e.terms.is_empty() { e.constant.to_string() } else { self.sum(e, names)? };
            Some(if text.contains(' ') { format!("({text})") } else { text })
        };
        Some((format!("{} {sign} {}", side(&term.args.0)?, side(&term.args.1)?), 0))
    }
}

fn conjuncts(form: &Form, parts: &mut Vec<Form>) {
    match form {
        Form::And(a, b) => {
            conjuncts(a, parts);
            conjuncts(b, parts);
        }
        Form::True => {}
        form => parts.push(form.clone()),
    }
}

/// Where the statement starts, as far as it is known.
fn line_of(stmt: &TStmt) -> Option<usize> {
    Some(match stmt {
        TStmt::StoreLocal { span, .. }
        | TStmt::StoreIndex { span, .. }
        | TStmt::StoreField { span, .. }
        | TStmt::Prove { span, .. }
        | TStmt::Assert { span, .. }
        | TStmt::If { span, .. }
        | TStmt::While { span, .. }
        | TStmt::For { span, .. }
        | TStmt::Return { span, .. }
        | TStmt::Defer { span, .. }
        | TStmt::Arena { span, .. } => span.line,
        TStmt::Expr(expr) => expr.span.line,
        TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. }
        | TStmt::Block(_)
        | TStmt::StateMachine { .. } => return None,
    })
}

/// The program has a statement here that the prover could have been asked about.
pub(crate) fn has_statement(func: &TFunction, line: usize) -> bool {
    let mut found = false;
    crate::prover::walk::each_stmt(&func.body, &mut |stmt| found |= line_of(stmt) == Some(line));
    found
}
