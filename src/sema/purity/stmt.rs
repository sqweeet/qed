//! Statements of the functions a contract calls, see `eval.rs`.
use crate::prover::walk::{nested, own_exprs};
use crate::sema::ir::{Stream, TExpr, TExprKind, TStmt};
use crate::syntax::ast::BinOp;

use super::eval::{Cell, Checked, Eval, Frame};
use super::value::container;

impl<'a> Eval<'a> {
    pub(super) fn body(&mut self, stmts: &'a [TStmt], frame: &mut Frame) -> Checked<()> {
        stmts.iter().try_for_each(|stmt| self.stmt(stmt, frame))
    }

    fn stmt(&mut self, stmt: &'a TStmt, frame: &mut Frame) -> Checked<()> {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                let value = self.expr(value, frame)?;
                if let Some(slots) = &mut frame.slots {
                    frame.grew |= slots[*slot].join(&value);
                }
            }
            TStmt::StoreField { base, offset, field_ty, value, span } => {
                let value = self.expr(value, frame)?;
                if self.leads_outside(base, frame)? {
                    return self.refuse(format!("changes {}", self.field_name(base, *offset)), span.line);
                }
                if self.owns_field(&base.ty, *offset) {
                    self.give(field_ty, &value, span.line)?;
                }
                match container(&base.ty) {
                    Some(key) => self.put(Cell::Field(key, *offset), &value),
                    None => self.mix(),
                }
                self.copy_in(field_ty, &value);
            }
            TStmt::StoreIndex { base, index, elem_ty, is_slice, value, span, .. } => {
                let value = self.expr(value, frame)?;
                self.expr(index, frame)?;
                if self.expr(base, frame)?.outer {
                    return self.refuse(format!("changes an element of '{}'", base.ty), span.line);
                }
                if *is_slice {
                    self.give_element(elem_ty, &value, span.line)?;
                }
                self.put(Cell::Element(elem_ty.clone()), &value);
                self.copy_in(elem_ty, &value);
            }
            TStmt::Return { value: Some(value), .. } => {
                let value = self.expr(value, frame)?;
                frame.result.join(&value);
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                self.expr(cond, frame)?;
                let (yes, no) = self.branches(cond, frame)?;
                if yes {
                    self.body(then_body, frame)?;
                }
                if no {
                    self.body(else_body.as_deref().unwrap_or_default(), frame)?;
                }
            }
            // Its contracts are checked on their own.
            TStmt::Prove { .. } => {}
            TStmt::Block(body) if is_panic(body) => {
                if let Some(TStmt::Expr(TExpr { kind: TExprKind::BuiltinPrint { args, .. }, .. })) = body.first() {
                    for arg in args {
                        self.expr(arg, frame)?;
                    }
                }
            }
            _ => {
                let mut exprs = Vec::new();
                own_exprs(stmt, &mut |e| exprs.push(e));
                for e in exprs {
                    self.expr(e, frame)?;
                }
                let mut inner = Vec::new();
                nested(stmt, &mut |s| inner.push(s));
                for s in inner {
                    self.stmt(s, frame)?;
                }
            }
        }
        Ok(())
    }

    /// Which branches of a test for a variant can run.
    fn branches(&mut self, cond: &'a TExpr, frame: &mut Frame) -> Checked<(bool, bool)> {
        let TExprKind::Binary { op: BinOp::Eq, lhs, rhs, .. } = &cond.kind else { return Ok((true, true)) };
        let (TExprKind::FieldLoad { base, offset: 0, .. }, TExprKind::IntLit(tag)) = (&lhs.kind, &rhs.kind) else {
            return Ok((true, true));
        };
        if !base.ty.is_data_enum_with(self.layouts()) {
            return Ok((true, true));
        }
        Ok(match self.expr(base, frame)?.tags {
            Some(tags) => (tags.contains(tag), tags.iter().any(|other| other != tag)),
            None => (true, true),
        })
    }

    fn field_name(&self, base: &TExpr, offset: usize) -> String {
        let layout = container(&base.ty).and_then(|key| self.layouts().get(&key));
        let name = layout.and_then(|l| l.fields.iter().find(|(_, _, at)| *at == offset)).map(|(name, _, _)| name);
        match (layout, name) {
            (_, Some(name)) if matches!(base.kind, TExprKind::FuncRef { .. }) => format!("the module variable '{name}'"),
            (Some(layout), Some(name)) => format!("the field '{}.{name}'", layout.display_name),
            _ => "a field".to_string(),
        }
    }
}

/// `panic(..)` prints, but nothing runs after it.
pub(super) fn is_panic(body: &[TStmt]) -> bool {
    matches!(body, [
        TStmt::Expr(TExpr { kind: TExprKind::BuiltinPrint { to: Stream::Failure, .. }, .. }),
        TStmt::Assert { cond: TExpr { kind: TExprKind::BoolLit(false), .. }, .. },
        TStmt::While { cond: TExpr { kind: TExprKind::BoolLit(true), .. }, body: rest, .. },
    ] if rest.is_empty())
}
