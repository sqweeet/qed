//! Calls: how arguments are passed. `effects` has the rest.

use crate::diagnostics::CompileError;
use crate::sema::closures::is_closure_call;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::summary::{join_results, Summary};
use super::super::walk::substitute;
use super::store::Holder;
use super::take::Taker;
use super::{Analyzer, Res};

impl Analyzer<'_> {
    pub(super) fn call(&mut self, whole: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let TExprKind::Call { target_sym, callee_key, args, ret_is_i32, by_index, runtime_requires } = &whole.kind
        else {
            unreachable!("called for a call");
        };
        let summary = self.summaries.get(callee_key).cloned();
        let name = match self.ctx.registry.get(callee_key) {
            _ if is_closure_call(callee_key) => "the closure".to_string(),
            Some(callee) => short_name(&callee.display_name),
            None => target_sym.trim_start_matches('_').to_string(),
        };
        let fixed = self.fixed_args(args, summary.as_ref());
        let args = fixed.as_ref().unwrap_or(args);
        let sources: Vec<&TExpr> = args.iter().collect();
        // A method can be called on a struct stored by value. It gets the
        // address inside of a stack frame or of another object.
        let params = self.ctx.registry.get(callee_key).map_or(&[][..], |callee| &callee.param_types);
        let by_address = |index: usize| {
            args[index].ty.is_value_struct() && matches!(params.get(index), Some(Type::Pointer(_)))
        };
        let consumes = |index: usize| summary.as_ref().is_some_and(|s| s.params.get(index).is_some_and(|p| p.consumes));
        if let Some(index) = (0..args.len()).find(|&index| by_address(index) && consumes(index)) {
            return Err(self.value_take_error(&args[index], &name));
        }
        let parts = self.sequence_by(&sources, &by_address, out)?;
        for (index, part) in parts.iter().enumerate().filter(|(index, _)| by_address(*index)) {
            self.check_method(&part.expr, index, summary.as_ref(), &name)?;
        }
        let parts = self.pass(&sources, parts, (summary.as_ref(), &by_address), &name, out)?;
        let (mut args, vals): (Vec<_>, Vec<_>) = parts.into_iter().map(|r| (r.expr, r.val)).unzip();

        let mut checks = Vec::with_capacity(runtime_requires.len());
        if !runtime_requires.is_empty() {
            // The checks read the arguments again.
            for (index, arg) in args.iter_mut().enumerate() {
                *arg = if by_address(index) { self.settled(arg.clone(), out) } else { self.spill(arg.clone(), out) };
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
            by_index: *by_index,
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
        if let Some(source) = whole.taken_place() {
            if let TExprKind::IndexLoad { .. } = source.kind {
                return self.take_element(source, out);
            }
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
        // With no function of the program it is like any other C function.
        let is_foreign = summary.is_some() && self.ctx.indirect.may_be_foreign(&callee.ty);
        let mut sources = vec![callee];
        sources.extend(args);
        let mut parts = self.sequence(&sources, out)?;
        let name = "a function value";
        let callee_value = parts.remove(0).expr;
        let mut callee_value = [callee_value];
        let mut setup = Vec::new();
        let parts = self.pass(&sources[1..], parts, (summary.as_ref(), &|_| false), name, &mut setup)?;
        if !setup.is_empty() {
            self.save_all(&mut callee_value, out);
        }
        out.append(&mut setup);
        let (args, vals): (Vec<_>, Vec<_>) = parts.into_iter().map(|r| (r.expr, r.val)).unzip();
        if is_foreign {
            for (source, val) in sources[1..].iter().zip(&vals) {
                self.check_contents(val, source.span)?;
            }
        }
        let given = if is_foreign { vals.clone() } else { Vec::new() };
        let mut val = self.call_effects(summary.as_ref(), &sources[1..], vals, name, whole)?;
        if is_foreign {
            let result = self.call_effects(None, &sources[1..], given, name, whole)?;
            val = join_results(&val, &result);
        }
        let [callee] = callee_value;
        let kind = TExprKind::CallIndirect { callee: Box::new(callee), args };
        Ok(Res { expr: TExpr { kind, ..whole.clone() }, val })
    }

    /// Moves, copies or lends every argument.
    fn pass(
        &mut self,
        sources: &[&TExpr],
        parts: Vec<Res>,
        (summary, by_address): (Option<&Summary>, &dyn Fn(usize) -> bool),
        callee: &str,
        out: &mut Vec<TStmt>,
    ) -> Result<Vec<Res>, CompileError> {
        let mut parts = self.give_each_by(sources, parts, by_address, out, &mut |this, index, part, setup| {
            let source = sources[index];
            let effect = summary.and_then(|s| s.params.get(index));
            if effect.is_none_or(|e| e.consumes || e.leaks || e.escapes) {
                this.check_contents(&part.val, source.span)?;
            }
            if effect.is_some_and(|e| e.writes) {
                this.note_write(&part.val, &source.ty, source.span)?;
            }
            if effect.is_none_or(|e| e.raw) {
                this.note_raw(&part.val);
            }
            if effect.is_some_and(|e| e.consumes) {
                this.take(source, part, Taker::Argument(callee), setup)
            } else if effect.is_some_and(|e| e.leaks) {
                this.give_plain(source, part, Holder::default(), setup)
            } else {
                Ok(this.keep_temp(part, setup))
            }
        })?;
        for (index, part) in parts.iter_mut().enumerate().filter(|(index, _)| !by_address(*index)) {
            self.exact_arg(sources[index], &mut part.val)?;
        }
        Ok(parts)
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
