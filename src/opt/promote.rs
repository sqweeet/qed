//! Keep a single object's integer fields in locals during a loop. The body
//! cannot observe the delayed stores through another pointer, call or exit.
//! Only fields read on the straight-line entry path may be loaded up front.

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

const MAX_FIELDS: usize = 4;
const MAX_LOCALS: usize = 12;

pub(super) fn promote_fields(func: &mut TFunction) {
    if func.slot_types.iter().any(is_struct_pointer) {
        let limit = func.slot_types.len() + MAX_LOCALS;
        visit(&mut func.body, &mut func.slot_types, &mut func.slot_names, limit);
    }
}

fn is_struct_pointer(ty: &Type) -> bool {
    matches!(ty, Type::Pointer(pointee) if pointee.is_value_struct())
}

fn visit(stmts: &mut [TStmt], types: &mut Vec<Type>, names: &mut Vec<String>, limit: usize) {
    for stmt in stmts {
        if types.len() >= limit {
            break;
        }
        if let Some((promoted, count)) = promote(stmt, types, limit) {
            for slot in types.len()..types.len() + count {
                names.push(format!("__field_{slot}"));
                types.push(Type::Int);
            }
            *stmt = promoted;
            continue;
        }
        match stmt {
            TStmt::If { then_body, else_body, .. } => {
                visit(then_body, types, names, limit);
                if let Some(body) = else_body {
                    visit(body, types, names, limit);
                }
            }
            TStmt::For { body, .. } | TStmt::While { body, .. }
            | TStmt::Block(body) | TStmt::Arena { body, .. } => visit(body, types, names, limit),
            _ => {}
        }
    }
}

struct Field {
    offset: usize,
    load: TExpr,
    written: bool,
    always_written: bool,
}

struct Plan<'a> {
    types: &'a [Type],
    base: Option<usize>,
    fields: Vec<Field>,
}

fn promote(stmt: &TStmt, types: &[Type], limit: usize) -> Option<(TStmt, usize)> {
    let (TStmt::For { body, .. } | TStmt::While { body, .. }) = stmt else { return None };
    if !body.iter().any(|s| matches!(s, TStmt::StoreField { .. }))
        || body.iter().any(|s| matches!(s, TStmt::For { .. } | TStmt::While { .. }))
    {
        return None;
    }
    // Work on a copy so rejection leaves the IR and slot table untouched.
    let mut stmt = stmt.clone();
    let mut plan = Plan { types, base: None, fields: Vec::new() };
    let (init, cond, body, span) = match &mut stmt {
        TStmt::While { cond, invariants, body, span } if invariants.is_empty() => {
            (None, cond, body, *span)
        }
        TStmt::For { init, cond: Some(cond), step, invariants, body, span, iter_source: None } => {
            // Range lowering attaches a proven invariant at the loop's own
            // span. Explicit invariants have their own source spans.
            if invariants.iter().any(|inv| inv.runtime_check || inv.span != *span) {
                return None;
            }
            for s in init.iter_mut().chain(step.iter_mut()) {
                plan.local_store(s, false)?;
            }
            (init.take(), cond, body, *span)
        }
        _ => return None,
    };
    // No fields known yet: header expressions can only use scalar locals.
    // The pure condition can run twice, but the initializer runs exactly once.
    plan.expr(cond, false)?;
    plan.body(body, true)?;
    if types.len() + plan.fields.len() > limit || plan.fields.iter().any(|f| !f.written) {
        return None;
    }
    let guard = cond.clone();
    let mut entered = Vec::new();
    for (i, f) in plan.fields.iter().enumerate() {
        entered.push(TStmt::StoreLocal { slot: types.len() + i, value: f.load.clone(), span });
    }
    entered.push(stmt);
    // Both fallthrough and break arrive here. Continue stays inside the loop.
    for (i, f) in plan.fields.iter().enumerate() {
        let TExprKind::FieldLoad { base, .. } = &f.load.kind else { return None };
        let value = TExpr { kind: TExprKind::LoadLocal(types.len() + i), ty: Type::Int, span };
        let write = TStmt::StoreField {
            base: *base.clone(), offset: f.offset, field_ty: Type::Int, value: value.clone(), span,
        };
        if f.always_written {
            entered.push(write);
        } else {
            // Do not introduce writes when a conditional update never ran.
            let changed = TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::Neq, lhs: Box::new(value), rhs: Box::new(f.load.clone()),
                    check_div_zero: false,
                },
                ty: Type::Bool,
                span,
            };
            entered.push(TStmt::If {
                cond: changed, then_body: vec![write], else_body: None, span,
            });
        }
    }
    let guarded = TStmt::If { cond: guard, then_body: entered, else_body: None, span };
    let result = match init {
        Some(init) => TStmt::Block(vec![*init, guarded]),
        None => guarded,
    };
    Some((result, plan.fields.len()))
}

impl Plan<'_> {
    fn check_base(&mut self, base: &TExpr) -> Option<()> {
        let TExprKind::LoadLocal(slot) = base.kind else { return None };
        if self.types.get(slot) != Some(&base.ty) || !is_struct_pointer(&base.ty) {
            return None;
        }
        (*self.base.get_or_insert(slot) == slot).then_some(())
    }

    fn local_store(&mut self, stmt: &mut TStmt, eager: bool) -> Option<()> {
        let TStmt::StoreLocal { slot, value, .. } = stmt else { return None };
        if self.types.get(*slot) != Some(&value.ty) {
            return None;
        }
        self.expr(value, eager)
    }

    fn body(&mut self, stmts: &mut [TStmt], mut eager: bool) -> Option<()> {
        for stmt in stmts {
            match stmt {
                TStmt::StoreLocal { .. } => self.local_store(stmt, eager)?,
                TStmt::StoreField { base, offset, value, field_ty: Type::Int, span }
                    if value.ty == Type::Int =>
                {
                    self.check_base(base)?;
                    self.expr(value, eager)?;
                    // A store can only target an already-read field.
                    let i = self.fields.iter().position(|f| f.offset == *offset)?;
                    self.fields[i].written = true;
                    self.fields[i].always_written |= eager;
                    *stmt = TStmt::StoreLocal {
                        slot: self.types.len() + i, value: value.clone(), span: *span,
                    };
                }
                TStmt::If { cond, then_body, else_body, .. } => {
                    eager = false;
                    self.expr(cond, false)?;
                    self.body(then_body, false)?;
                    if let Some(other) = else_body {
                        self.body(other, false)?;
                    }
                }
                TStmt::Break | TStmt::Continue => eager = false,
                _ => return None,
            }
        }
        Some(())
    }

    fn expr(&mut self, expr: &mut TExpr, eager: bool) -> Option<()> {
        if !matches!(expr.ty, Type::Int | Type::Bool) {
            return None;
        }
        match &mut expr.kind {
            TExprKind::IntLit(_) | TExprKind::BoolLit(_) => {}
            TExprKind::LoadLocal(slot) if self.types.get(*slot) == Some(&expr.ty) => {}
            TExprKind::FieldLoad { base, offset, field_ty: Type::Int } if expr.ty == Type::Int => {
                self.check_base(base)?;
                let index = match self.fields.iter().position(|f| f.offset == *offset) {
                    Some(i) => i,
                    None if eager && self.fields.len() < MAX_FIELDS => {
                        self.fields.push(Field {
                            offset: *offset, load: expr.clone(), written: false, always_written: false,
                        });
                        self.fields.len() - 1
                    }
                    None => return None,
                };
                expr.kind = TExprKind::LoadLocal(self.types.len() + index);
            }
            TExprKind::Unary { expr, .. } => self.expr(expr, eager)?,
            TExprKind::Binary { op, lhs, rhs, check_div_zero: false }
                if !matches!(op, BinOp::Div | BinOp::Mod) =>
            {
                self.expr(lhs, eager)?;
                self.expr(rhs, eager && !matches!(op, BinOp::And | BinOp::Or))?;
            }
            _ => return None,
        }
        Some(())
    }
}
