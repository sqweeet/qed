//! `make T[n]` and `make T[h][w]`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::infer::to_source;
use crate::sema::ir::*;
use crate::sema::types::{resolve_type, validate_value_type};
use crate::syntax::ast::*;

use super::FnChecker;

/// Variables of the generated code, with names that a program cannot write.
fn name(what: &str, level: usize) -> String {
    format!("{what} at level {level}")
}

pub(super) const LEN: &str = "number of rows";
const ROWS: &str = "rows";
const AT: &str = "row";

impl FnChecker<'_> {
    /// A slice is never null, so `make T[][n]` makes `n` empty rows.
    pub(super) fn check_make(&mut self, elem_ty: &Type, lens: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let elem = resolve_type(self.module, elem_ty, span, self.struct_exists, self.enums, false)?;
        validate_value_type(self.module, &elem, span, false)?;
        self.ensure_value_copyable(&elem, span)?;
        match (lens, &elem) {
            ([len], Type::Slice(_)) if sets_rows(len) => self.make_slice(elem, len, span),
            ([len], Type::Slice(inner)) => {
                let empty = Expr { kind: ExprKind::IntLit(0), span };
                self.make_rows(&to_source(inner), &[len.clone(), empty], span)
            }
            ([len], _) => self.make_slice(elem, len, span),
            _ => self.make_rows(elem_ty, lens, span),
        }
    }

    fn make_slice(&mut self, elem: Type, len: &Expr, span: Span) -> Result<TExpr, CompileError> {
        let tlen = self.check_expr(len)?;
        if tlen.ty != Type::Int {
            return Err(self.err("E0301", len.span, format!("slice length must be 'int', found '{}'", tlen.ty)));
        }
        let ty = Type::Slice(Box::new(elem.clone()));
        let kind = TExprKind::MakeSlice { elem_ty: elem, len: Box::new(tlen), check_non_neg: false, arena_slot: None };
        Ok(TExpr { kind, ty, span })
    }

    /// `make T[h][w]` written out:
    /// `{ let h = ..; let w = ..; let rows = make T[][h]; for i in 0..h { rows[i] = make T[w]; } rows }`
    fn make_rows(&mut self, elem_ty: &Type, lens: &[Expr], span: Span) -> Result<TExpr, CompileError> {
        let sizes = lens.iter().enumerate().map(|(level, len)| Stmt::Let {
            name: name(LEN, level),
            ty: Some(Type::Int),
            init: len.clone(),
            span: len.span,
        });
        let mut stmts: Vec<Stmt> = sizes.collect();
        rows_at(0, lens.len(), elem_ty, span, &mut stmts);
        self.check_value(&Stmt::Block(Block { stmts, span }), None, span)
    }
}

/// Generated code gives every row a value right away.
fn sets_rows(len: &Expr) -> bool {
    matches!(&len.kind, ExprKind::Var(var) if var.starts_with(LEN))
}

/// Adds the statements that make the value of this level and yield it.
fn rows_at(level: usize, levels: usize, elem_ty: &Type, span: Span, stmts: &mut Vec<Stmt>) {
    let expr = |kind| Expr { kind, span };
    let var = |what: &str| expr(ExprKind::Var(name(what, level)));
    let below = levels - level - 1;
    let ty = (0..below).fold(elem_ty.clone(), |ty, _| Type::Slice(Box::new(ty)));
    let make = expr(ExprKind::MakeSlice { elem_ty: ty, lens: vec![var(LEN)] });
    if below == 0 {
        stmts.push(Stmt::Yield { value: make, span });
        return;
    }
    let mut row = Vec::new();
    rows_at(level + 1, levels, elem_ty, span, &mut row);
    let row = expr(ExprKind::Value(Box::new(Stmt::Block(Block { stmts: row, span }))));
    let target = AssignTarget::Index { base: var(ROWS), index: var(AT) };
    let store = Stmt::Assign { target, op: AssignOp::Assign, value: row, span };
    stmts.push(Stmt::Let { name: name(ROWS, level), ty: None, init: make, span });
    stmts.push(Stmt::ForRange {
        var: name(AT, level),
        start: expr(ExprKind::IntLit(0)),
        end: var(LEN),
        invariants: Vec::new(),
        body: Block { stmts: vec![store], span },
        span,
    });
    stmts.push(Stmt::Yield { value: var(ROWS), span });
}
