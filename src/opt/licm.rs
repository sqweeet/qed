//! Loop-invariant code motion for arithmetic on scalar locals. Move only the
//! value calculation into a fresh temporary. The user's assignment still
//! executes on exactly its original paths, including after a continue.

use std::collections::HashSet;

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::{fold::collect_written_in_stmt, regalloc::stmt_is_leaf};

// Each temporary extends a live range. Avoid filling the register file with
// single instructions or with expressions from a long sequence of loops.
const PER_LOOP: usize = 3;
const PER_FUNCTION: usize = 12;

pub(super) fn hoist_invariants(func: &mut TFunction) {
    let limit = func.slot_types.len() + PER_FUNCTION;
    let mut locals = Locals {
        types: &mut func.slot_types,
        names: &mut func.slot_names,
        limit,
    };
    locals.optimize(&mut func.body);
}

struct Locals<'a> {
    types: &'a mut Vec<Type>,
    names: &'a mut Vec<String>,
    limit: usize,
}

impl Locals<'_> {
    fn optimize(&mut self, stmts: &mut Vec<TStmt>) {
        // Blocks with no candidates stay in place. At most PER_FUNCTION
        // insertions are made across all blocks in the function.
        let mut before = Vec::new();
        let mut i = 0;
        while i < stmts.len() && self.types.len() < self.limit {
            let stmt = &mut stmts[i];
            // Try outer loops first. Arithmetic that depends on the outer
            // induction variable can still move outside the inner loop later.
            if matches!(stmt, TStmt::While { .. } | TStmt::For { .. }) {
                // Also cover the init and step, both arms of branches, and
                // nested loops. The new stores precede even a for initializer.
                let mut written = HashSet::new();
                collect_written_in_stmt(stmt, &mut written);
                let limit = self.limit.min(self.types.len() + PER_LOOP);
                let mut plan = Loop {
                    locals: self,
                    // Integer arithmetic cannot observe a call. An FFI call
                    // could change the floating-point environment.
                    allow_float: stmt_is_leaf(stmt),
                    written,
                    products: Vec::new(),
                    out: &mut before,
                    limit,
                };
                plan.visit(stmt);
                plan.reuse_products();
            }
            match stmt {
                TStmt::If { then_body, else_body, .. } => {
                    self.optimize(then_body);
                    if let Some(other) = else_body {
                        self.optimize(other);
                    }
                }
                TStmt::While { body, .. }
                | TStmt::For { body, .. }
                | TStmt::Block(body)
                | TStmt::Arena { body, .. } => self.optimize(body),
                _ => {}
            }
            if !before.is_empty() {
                let count = before.len();
                stmts.splice(i..i, before.drain(..));
                i += count;
            }
            i += 1;
        }
    }
}

struct Loop<'a, 'f> {
    locals: &'a mut Locals<'f>,
    allow_float: bool,
    written: HashSet<usize>,
    products: Vec<Product<'a>>,
    out: &'a mut Vec<TStmt>,
    limit: usize,
}

struct Product<'a> {
    factors: (usize, usize),
    uses: Vec<&'a mut TExpr>,
}

impl<'a> Loop<'a, '_> {
    fn visit(&mut self, stmt: &'a mut TStmt) {
        if self.locals.types.len() >= self.limit {
            return;
        }
        match stmt {
            TStmt::StoreLocal { value, .. } | TStmt::StoreField { value, .. } => {
                self.expression(value);
            }
            TStmt::StoreIndex { index, value, .. } => {
                self.expression(index);
                self.expression(value);
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                self.expression(cond);
                for stmt in then_body.iter_mut().chain(else_body.iter_mut().flatten()) {
                    self.visit(stmt);
                }
            }
            TStmt::While { cond, body, .. } => {
                self.expression(cond);
                for stmt in body {
                    self.visit(stmt);
                }
            }
            TStmt::For { cond, step, body, .. } => {
                if let Some(cond) = cond {
                    self.expression(cond);
                }
                for stmt in body.iter_mut().chain(step.as_deref_mut()) {
                    self.visit(stmt);
                }
            }
            TStmt::Block(body) => {
                for stmt in body {
                    self.visit(stmt);
                }
            }
            _ => {}
        }
    }

    fn hoist(&mut self, expr: &mut TExpr) -> usize {
        let slot = self.locals.types.len();
        self.locals.types.push(expr.ty.clone());
        self.locals.names.push(format!("__licm_{slot}"));
        let span = expr.span;
        let replacement = TExpr {
            kind: TExprKind::LoadLocal(slot),
            ty: expr.ty.clone(),
            span,
        };
        let value = std::mem::replace(expr, replacement);
        self.out.push(TStmt::StoreLocal { slot, value, span });
        slot
    }

    // A single multiply is worth a slot if multiple expressions use it,
    // e.g. row * width in both the input and output indices.
    fn reuse_products(mut self) {
        for product in std::mem::take(&mut self.products) {
            if self.locals.types.len() >= self.limit {
                break;
            }
            if product.uses.len() >= 2 {
                let mut uses = product.uses.into_iter();
                let slot = self.hoist(uses.next().unwrap());
                for expr in uses {
                    expr.kind = TExprKind::LoadLocal(slot);
                }
            }
        }
    }

    fn expression(&mut self, expr: &'a mut TExpr) {
        if self.locals.types.len() >= self.limit {
            return;
        }
        // Prefer maximal stable subtrees. Limit lookahead so an unbalanced
        // arithmetic tree does not require quadratic work.
        if let Some(ops) = self.cost(expr, &mut 32) {
            if ops >= 2 {
                self.hoist(expr);
            } else if let TExprKind::Binary { op: BinOp::Mul, lhs, rhs, .. } = &expr.kind {
                if let (TExprKind::LoadLocal(a), TExprKind::LoadLocal(b)) = (&lhs.kind, &rhs.kind) {
                    let factors = (*a, *b);
                    if let Some(p) = self.products.iter_mut().find(|p| p.factors == factors) {
                        p.uses.push(expr);
                    } else if self.products.len() < 16 {
                        self.products.push(Product { factors, uses: vec![expr] });
                    }
                }
            }
            return;
        }
        match &mut expr.kind {
            TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => self.expression(expr),
            TExprKind::Binary { op, lhs, rhs, check_div_zero: false }
                if !matches!(op, BinOp::And | BinOp::Or | BinOp::Div | BinOp::Mod) =>
            {
                self.expression(lhs);
                self.expression(rhs);
            }
            // Leave both the access and its bounds check in place.
            TExprKind::IndexLoad { index, .. } => self.expression(index),
            _ => {}
        }
    }

    // This allowlist is deliberately narrower than is_pure_expr. The value
    // may be computed on a zero-trip path. Never speculate a read of memory,
    // division, remainder, cast or runtime check. QED int/float locals cannot
    // be addressed, unlike aggregate storage and internal arena pointers.
    fn cost(&self, expr: &TExpr, budget: &mut usize) -> Option<usize> {
        *budget = budget.checked_sub(1)?;
        if expr.ty != Type::Int && !(self.allow_float && expr.ty == Type::Float) {
            return None;
        }
        match &expr.kind {
            TExprKind::IntLit(_) | TExprKind::FloatLit(_) => Some(0),
            TExprKind::LoadLocal(s)
                if self.locals.types.get(*s) == Some(&expr.ty) && !self.written.contains(s) =>
            {
                Some(0)
            }
            TExprKind::Unary { op: UnaryOp::Neg | UnaryOp::BitNot, expr } => {
                Some(1 + self.cost(expr, budget)?)
            }
            TExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr
                    | BinOp::BitXor | BinOp::Shl | BinOp::Shr,
                lhs, rhs, check_div_zero: false,
            } => Some(1 + self.cost(lhs, budget)? + self.cost(rhs, budget)?),
            _ => None,
        }
    }
}
