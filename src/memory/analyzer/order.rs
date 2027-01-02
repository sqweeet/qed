//! Evaluation order: operands run from left to right, also when some of them
//! need setup code or give their value away.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};

use super::super::build::int;
use super::super::value::Val;
use super::super::walk::each_expr;
use super::below::pointer_slot;
use super::stmt::is_constant;
use super::{Analyzer, Operand, Res};

impl Analyzer<'_> {
    /// Evaluates operands in source order. If the setup code of an operand has
    /// effects, the earlier operands are saved first. An operand released by a
    /// later one is an error.
    pub(super) fn sequence(
        &mut self,
        exprs: &[&TExpr],
        out: &mut Vec<TStmt>,
    ) -> Result<Vec<Res>, CompileError> {
        self.sequence_by(exprs, &|_| false, out)
    }

    /// The same if some operands are structs passed by address.
    pub(super) fn sequence_by(
        &mut self,
        exprs: &[&TExpr],
        by_address: &dyn Fn(usize) -> bool,
        out: &mut Vec<TStmt>,
    ) -> Result<Vec<Res>, CompileError> {
        self.sequence_places(exprs, (by_address, by_address), out)
    }

    /// `is_place` has the operands that are written to. Saving one of them
    /// keeps the path to it, because a write into a saved copy would be lost.
    pub(super) fn sequence_places(
        &mut self,
        exprs: &[&TExpr],
        (by_address, is_place): (&dyn Fn(usize) -> bool, &dyn Fn(usize) -> bool),
        out: &mut Vec<TStmt>,
    ) -> Result<Vec<Res>, CompileError> {
        let first = self.pending.len();
        let result = self.sequence_values(exprs, (by_address, is_place), out);
        let vals = self.pending.split_off(first);
        let done = result?;
        let mut results = Vec::with_capacity(done.len());
        for ((expr, val), source) in done.into_iter().zip(vals).zip(exprs) {
            let val = val.val;
            if let Some(dead) = &val.dead {
                self.lend_at(dead.span);
                return Err(self.operand_released_error(source, dead));
            }
            self.note_use(&val);
            results.push(Res { expr, val: Rc::unwrap_or_clone(val) });
        }
        Ok(results)
    }

    fn sequence_values(
        &mut self,
        exprs: &[&TExpr],
        (by_address, is_place): (&dyn Fn(usize) -> bool, &dyn Fn(usize) -> bool),
        out: &mut Vec<TStmt>,
    ) -> Result<Vec<TExpr>, CompileError> {
        let mut done: Vec<TExpr> = Vec::with_capacity(exprs.len());
        for (index, expr) in exprs.iter().enumerate() {
            let mut setup = Vec::new();
            let res = if by_address(index) { self.address(expr, &mut setup)? } else { self.expr(expr, &mut setup)? };
            self.check_alive(&res.val, expr.span)?;
            if self.disturbs(&setup, done.iter()) {
                self.save_args(&mut done, (by_address, is_place), out);
            }
            out.append(&mut setup);
            // The callee changes the struct where it is, not a saved copy.
            done.push(if by_address(index) { self.settled(res.expr, out) } else { res.expr });
            self.pending.push(Operand::new(res.val, pointer_slot(expr)));
        }
        Ok(done)
    }

    /// Saves operands in temporaries so that later code cannot change them.
    pub(super) fn save_all(&mut self, exprs: &mut [TExpr], out: &mut Vec<TStmt>) {
        for expr in exprs {
            if !is_constant(expr) && !matches!(expr.kind, TExprKind::LoadLocal(_)) {
                *expr = self.spill(expr.clone(), out);
            }
        }
    }

    fn save_args(
        &mut self,
        exprs: &mut [TExpr],
        (by_address, is_place): (&dyn Fn(usize) -> bool, &dyn Fn(usize) -> bool),
        out: &mut Vec<TStmt>,
    ) {
        for (index, expr) in exprs.iter_mut().enumerate().filter(|(index, _)| !by_address(*index)) {
            if is_place(index) {
                *expr = self.settled(expr.clone(), out);
            } else {
                self.save_all(std::slice::from_mut(expr), out);
            }
        }
    }

    /// Must `earlier` operands be evaluated before this setup code runs?
    fn disturbs<'e>(&self, setup: &[TStmt], mut earlier: impl Iterator<Item = &'e TExpr>) -> bool {
        !setup.is_empty()
            && (self.changes_places(setup)
                || setup.iter().any(|s| matches!(s, TStmt::StoreLocal { value, .. } if has_calls(value)))
                || earlier.any(has_calls))
    }

    /// Code that only fills temporaries leaves everything else as it was.
    fn changes_places(&self, setup: &[TStmt]) -> bool {
        !setup.iter().all(|s| matches!(s, TStmt::StoreLocal { slot, .. } if self.is_temp(*slot)))
    }

    /// Hands evaluated operands over one by one. A move may end a borrow that
    /// another operand still needs, and must not run before the others are read.
    pub(super) fn give_each(
        &mut self,
        sources: &[&TExpr],
        items: Vec<Res>,
        out: &mut Vec<TStmt>,
        give: &mut dyn FnMut(&mut Self, usize, Res, &mut Vec<TStmt>) -> Result<Res, CompileError>,
    ) -> Result<Vec<Res>, CompileError> {
        self.give_each_by(sources, items, &|_| false, out, give)
    }

    /// The same if some operands are structs passed by address.
    pub(super) fn give_each_by(
        &mut self,
        sources: &[&TExpr],
        mut items: Vec<Res>,
        by_address: &dyn Fn(usize) -> bool,
        out: &mut Vec<TStmt>,
        give: &mut dyn FnMut(&mut Self, usize, Res, &mut Vec<TStmt>) -> Result<Res, CompileError>,
    ) -> Result<Vec<Res>, CompileError> {
        // Only these can change while another one is given away. A large literal
        // of numbers has none, and to look at all of them each time is slow.
        let mut attached: BTreeSet<usize> = (0..items.len()).filter(|i| !items[*i].val.is_unattached()).collect();
        for index in 0..items.len() {
            let empty = Res { expr: int(0, whole_span(sources)), val: Val::none() };
            let item = std::mem::replace(&mut items[index], empty);
            let first = self.pending.len();
            attached.remove(&index);
            let waiting = attached.iter().map(|i| Operand::new(items[*i].val.clone(), pointer_slot(sources[*i])));
            self.pending.extend(waiting);
            let mut setup = Vec::new();
            let given = give(self, index, item, &mut setup);
            let seen = self.pending.split_off(first);
            let given = given?;
            for (&at, Operand { val, .. }) in attached.iter().zip(seen) {
                if let Some(dead) = &val.dead {
                    self.lend_at(dead.span);
                    return Err(self.operand_released_error(sources[at], dead));
                }
                self.note_use(&val);
                items[at].val = Rc::unwrap_or_clone(val);
            }
            if !setup.is_empty() {
                let save_earlier = self.disturbs(&setup, items[..index].iter().map(|r| &r.expr));
                let save_later = self.changes_places(&setup);
                for (at, item) in items.iter_mut().enumerate() {
                    if at != index && !by_address(at) && if at < index { save_earlier } else { save_later } {
                        self.save_all(std::slice::from_mut(&mut item.expr), out);
                    }
                }
                out.append(&mut setup);
            }
            if !given.val.is_unattached() {
                attached.insert(index);
            }
            items[index] = given;
        }
        Ok(items)
    }

    pub(super) fn reads(&mut self, exprs: [&TExpr; 2], out: &mut Vec<TStmt>) -> Result<[Res; 2], CompileError> {
        let parts = self.read_all(&exprs, out)?;
        Ok(<[Res; 2]>::try_from(parts).expect("two operands"))
    }

    /// Evaluates operands that are only read.
    pub(super) fn read_all(&mut self, exprs: &[&TExpr], out: &mut Vec<TStmt>) -> Result<Vec<Res>, CompileError> {
        let parts = self.sequence(exprs, out)?;
        self.give_each(exprs, parts, out, &mut |this, _, part, setup| Ok(this.keep_temp(part, setup)))
    }
}

fn whole_span(sources: &[&TExpr]) -> Span {
    sources.first().map_or_else(Span::dummy, |e| e.span)
}

fn has_calls(expr: &TExpr) -> bool {
    let mut found = false;
    each_expr(expr, &mut |e| {
        found |= matches!(
            e.kind,
            TExprKind::Call { .. } | TExprKind::CallIndirect { .. } | TExprKind::BuiltinPrint { .. }
        );
    });
    found
}
