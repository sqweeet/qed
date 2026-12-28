//! Calls: arguments, the effects of the callee, and the result.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::state::Except;
use super::super::summary::{param_of, Summary};
use super::super::types::{add_types, TyId};
use super::super::value::{Cause, Held, Loan, Owns, Reach, Root, Val};
use super::super::walk::{direct_local, substitute};
use super::store::Holder;
use super::take::Taker;
use super::{Analyzer, Res};

impl Analyzer<'_> {
    pub(super) fn call(&mut self, whole: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let TExprKind::Call { target_sym, callee_key, args, ret_is_i32, runtime_requires } = &whole.kind
        else {
            unreachable!("called for a call");
        };
        let summary = self.summaries.get(callee_key).cloned();
        let name = match self.ctx.registry.get(callee_key) {
            Some(callee) => short_name(&callee.display_name),
            None => target_sym.trim_start_matches('_').to_string(),
        };
        let sources: Vec<&TExpr> = args.iter().collect();
        let parts = self.sequence(&sources, out)?;
        let parts = self.pass(&sources, parts, summary.as_ref(), &name, out)?;
        let (mut args, vals): (Vec<_>, Vec<_>) = parts.into_iter().map(|r| (r.expr, r.val)).unzip();

        let mut checks = Vec::with_capacity(runtime_requires.len());
        if !runtime_requires.is_empty() {
            // The checks read the arguments again.
            for arg in &mut args {
                *arg = self.spill(arg.clone(), out);
            }
            for (check, message) in runtime_requires {
                let mut check = check.clone();
                substitute(&mut check, &args);
                checks.push((self.operand(&check, out)?.expr, message.clone()));
            }
        }
        let val = self.call_effects(summary.as_ref(), &sources, vals, &name, whole)?;
        let kind = TExprKind::Call {
            target_sym: target_sym.clone(),
            callee_key: callee_key.clone(),
            args,
            ret_is_i32: *ret_is_i32,
            runtime_requires: checks,
        };
        Ok(Res { expr: TExpr { kind, ..whole.clone() }, val })
    }

    pub(super) fn call_indirect(
        &mut self,
        callee: &TExpr,
        args: &[TExpr],
        whole: &TExpr,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        if let Some(source) = whole.taken_field() {
            let field = self.expr(source, out)?;
            return self.take_field(source, field, out);
        }
        let mut summary: Option<Summary> = None;
        for target in self.ctx.indirect.targets(&callee.ty) {
            let Some(found) = self.summaries.get(target) else { continue };
            match &mut summary {
                Some(all) => all.merge(found),
                None => summary = Some(found.clone()),
            }
        }
        let mut sources = vec![callee];
        sources.extend(args);
        let mut parts = self.sequence(&sources, out)?;
        let name = "a function value";
        let callee_value = parts.remove(0).expr;
        let mut callee_value = [callee_value];
        let mut setup = Vec::new();
        let parts = self.pass(&sources[1..], parts, summary.as_ref(), name, &mut setup)?;
        if !setup.is_empty() {
            self.save_all(&mut callee_value, out);
        }
        out.append(&mut setup);
        let (args, vals): (Vec<_>, Vec<_>) = parts.into_iter().map(|r| (r.expr, r.val)).unzip();
        let val = self.call_effects(summary.as_ref(), &sources[1..], vals, name, whole)?;
        let [callee] = callee_value;
        let kind = TExprKind::CallIndirect { callee: Box::new(callee), args };
        Ok(Res { expr: TExpr { kind, ..whole.clone() }, val })
    }

    /// Moves, copies or lends every argument.
    fn pass(
        &mut self,
        sources: &[&TExpr],
        parts: Vec<Res>,
        summary: Option<&Summary>,
        callee: &str,
        out: &mut Vec<TStmt>,
    ) -> Result<Vec<Res>, CompileError> {
        self.give_each(sources, parts, out, &mut |this, index, part, setup| {
            let source = sources[index];
            this.check_contents(&part.val, source.span)?;
            let effect = summary.and_then(|s| s.params.get(index));
            if effect.is_some_and(|e| e.consumes) {
                this.take(source, part, Taker::Argument(callee), setup)
            } else if effect.is_some_and(|e| e.leaks) {
                this.give_plain(source, part, Holder::default(), setup)
            } else {
                Ok(this.keep_temp(part, setup))
            }
        })
    }

    /// Applies what the callee may do and describes its result.
    fn call_effects(
        &mut self,
        summary: Option<&Summary>,
        sources: &[&TExpr],
        vals: Vec<Val>,
        callee: &str,
        whole: &TExpr,
    ) -> Result<Val, CompileError> {
        let span = whole.span;
        let tracked = self.ctx.types.tracks(&whole.ty);
        let Some(summary) = summary else {
            // An `extern` function: nothing is known about its result.
            let id = self.fresh_id();
            return Ok(if tracked { Val { id, ..Val::raw() } } else { Val::none() });
        };
        let first = self.pending.len();
        self.pending.extend(vals.into_iter().map(Rc::new));
        for (index, effect) in summary.params.iter().enumerate().take(sources.len()) {
            let target = self.pending[first + index].clone();
            self.end_iterations(&target, &effect.changes, span);
            if effect.fills {
                self.lend_strings(sources[index], &target, callee)?;
            }
            self.give_reached(sources[index], &target, &effect.takes_via, callee)?;
            if effect.releases.is_empty() && effect.releases_via.is_empty() {
                continue;
            }
            if target.tied().any(|l| self.is_arena(l.root)) && !effect.releases.is_empty() {
                return Err(self.arena_release_error(sources[index], callee));
            }
            let except = Except { slot: direct_local(sources[index]), id: target.id };
            self.release(&target, None, &effect.releases, Cause::Changed, span, except);
            self.release_reached(&target, &effect.releases_via, span);
        }
        let vals: Vec<Rc<Val>> = self.pending.split_off(first);
        for (index, val) in vals.iter().enumerate() {
            if let Some(dead) = &val.dead {
                return Err(self.argument_conflict_error(sources[index], dead, callee));
            }
            let effect = summary.params.get(index);
            if effect.is_some_and(|e| e.escapes) {
                for loan in val.tied() {
                    match loan.root {
                        Root::Slot(_) => return Err(self.outlives_error(loan, sources[index].span)),
                        Root::Param(param) => self.summary.params[param].escapes = true,
                    }
                }
            }
        }
        for (into, held) in &summary.stores {
            for entry in self.held_of_call(held, &vals) {
                self.hold_entry(&vals[*into], entry, span)?;
            }
        }
        // Borrows inside a consumed argument live on wherever it went.
        let mut inside = Vec::new();
        for (index, val) in vals.iter().enumerate().filter(|(_, v)| v.is_owned()) {
            for entry in val.held.iter().filter(|h| h.loan.is_some()) {
                let entry = Held { offset: None, ..entry.clone() };
                for (other, object) in vals.iter().enumerate() {
                    if other != index && object.tied().next().is_some() {
                        self.hold_entry(object, entry.clone(), span)?;
                    }
                }
                inside.push(entry);
            }
            vals.iter().for_each(|object| self.add_loops(object, &val.loops));
        }
        if !tracked {
            return Ok(Val::none());
        }
        Ok(self.call_result(summary, &vals, inside, &whole.ty))
    }

    /// The callee gives pointers from plain fields of `target` to an owner.
    fn give_reached(&mut self, source: &TExpr, target: &Val, types: &[TyId], callee: &str) -> Result<(), CompileError> {
        for loan in &target.loans {
            for &ty in types {
                let mut found = Val::none();
                self.load_held(loan.root, None, ty, &mut found);
                let owner = found.tied().next().copied();
                if let Some(owner) = owner {
                    return Err(self.reached_take_error(source, &owner, callee));
                }
            }
            if let Root::Param(index) = loan.root {
                add_types(&mut self.summary.params[index].takes_via, types);
            }
        }
        Ok(())
    }

    /// The callee stores strings it does not own through this pointer.
    fn lend_strings(&mut self, source: &TExpr, target: &Val, callee: &str) -> Result<(), CompileError> {
        if target.loans.iter().any(|l| self.ctx.types.is_str_slice(l.ty)) {
            return Err(self.fill_error(source, callee));
        }
        for loan in &target.loans {
            if let Root::Param(index) = loan.root {
                self.summary.params[index].fills = true;
            }
        }
        Ok(())
    }

    fn call_result(&mut self, summary: &Summary, vals: &[Rc<Val>], inside: Vec<Held>, ty: &Type) -> Val {
        let result = &summary.result;
        let mut out = Val { raw: result.raw, literal: result.literal, lent: result.lent, ..Val::none() };
        for loan in &result.loans {
            self.map_loan(loan, vals, &mut out);
        }
        for held in &result.held {
            for entry in self.held_of_call(held, vals) {
                out.hold(entry);
            }
        }
        out.owns = result.owns;
        out.text = result.text;
        out.loops = result.loops.clone();
        if out.owns == Owns::Yes {
            inside.into_iter().for_each(|entry| out.hold(entry));
            if !self.ctx.types.has_drop(ty) {
                out.owns = Owns::No;
                out.raw = true;
            }
        }
        out.id = match result.loans.as_slice() {
            [Loan { root: Root::Param(index), reach: Reach::Whole, .. }] if !out.raw && !out.literal => {
                vals.get(*index).map_or(0, |v| v.id)
            }
            _ => 0,
        };
        if out.id == 0 {
            out.id = self.fresh_id();
        }
        out
    }

    /// Translates a loan on a parameter into loans of the caller.
    fn map_loan(&self, loan: &Loan, vals: &[Rc<Val>], out: &mut Val) {
        let Some(arg) = param_of(loan).and_then(|index| vals.get(index)) else { return };
        out.raw |= arg.raw || arg.is_owned();
        if loan.reach == Reach::Whole {
            arg.loans.iter().for_each(|l| out.add_loan(*l));
            out.literal |= arg.literal;
            return;
        }
        for object in &arg.loans {
            if object.reach == Reach::Via {
                out.add_loan(Loan { ty: loan.ty, ..*object });
            } else if loan.reach == Reach::Via {
                self.load_plain(object, None, loan.ty, out);
            } else {
                let field = if object.reach == Reach::Whole { loan.field } else { object.field };
                out.add_loan(Loan { root: object.root, field, ..*loan });
            }
        }
    }

    /// Translates a borrow kept by the callee.
    fn held_of_call(&self, held: &Held, vals: &[Rc<Val>]) -> Vec<Held> {
        let Some(loan) = &held.loan else { return Vec::new() };
        let mut mapped = Val::none();
        self.map_loan(loan, vals, &mut mapped);
        mapped.tied().map(|l| Held { loan: Some(*l), ..held.clone() }).collect()
    }

    /// The callee released contents of objects that `target` refers to through
    /// plain pointers.
    fn release_reached(&mut self, target: &Val, types: &[TyId], span: Span) {
        if types.is_empty() {
            return;
        }
        for loan in &target.loans {
            if let Root::Param(index) = loan.root {
                add_types(&mut self.summary.params[index].releases_via, types);
            }
            let held: Vec<Loan> =
                self.state.root(loan.root).held.iter().filter_map(|h| h.loan).collect();
            // The way back may lead to the argument itself, so it is not spared.
            if !self.state.root(loan.root).loops.is_empty() {
                self.release_inside(loan.root, None, types, Cause::Changed, span, Except::default());
            }
            for object in held {
                self.release_inside(object.root, None, types, Cause::Changed, span, Except::default());
            }
        }
    }
}

/// `vec.Vec<ptr, _m0_User>.push` as the programmer wrote it: `Vec.push`.
fn short_name(display: &str) -> String {
    let mut depth = 0;
    let plain: String = display
        .chars()
        .filter(|c| {
            depth += i32::from(*c == '<');
            let keep = depth == 0;
            depth -= i32::from(*c == '>');
            keep
        })
        .collect();
    let mut parts: Vec<&str> = plain.rsplit('.').take(2).collect();
    parts.reverse();
    parts.join(".")
}
