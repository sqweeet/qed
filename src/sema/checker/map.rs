//! `m[key]` and `for key, value in m` on a `std.map.Map`.
//!
//! `m[key]` is `m.at(key)`, which stops the program when the key is missing,
//! and `m[key] = value` is `m.insert(key, value)`. `m[key].x = 5` changes a
//! struct in the buffer of the values, see `index.rs`. A loop goes over the
//! positions of the entries, like one written with `first` and `next`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::effects::has_effects;
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::place::after_setup;
use super::FnChecker;

/// Names that a program cannot write.
const MAP: &str = "map of the loop";
const AT: &str = "position of the loop";

/// Where a `Map` keeps its values, and the types of both.
pub(super) struct MapLayout {
    pub values: usize,
    pub key: Type,
    pub value: Type,
}

impl FnChecker<'_> {
    pub(super) fn map_layout(&self, ty: &Type) -> Option<MapLayout> {
        let Type::Pointer(object) = ty else { return None };
        let Type::Struct(Some(module), name) = object.as_ref() else { return None };
        let layout = self.struct_layouts.get(&format!("{module}::{name}"))?;
        layout.map_drop.clone().map(|(_, values, .., key, value)| MapLayout { values, key, value })
    }

    pub(super) fn check_map_key(&mut self, key: &Expr, expected: &Type) -> Result<TExpr, CompileError> {
        let value = self.check_expr_expected(key, Some(expected))?;
        if self.types_compatible(expected, &value.ty) {
            return Ok(value);
        }
        Err(self.err("E0301", key.span, format!("the keys of this map are '{expected}', found '{}'", value.ty)))
    }

    pub(super) fn check_map_assign(
        &mut self,
        map: TExpr,
        key: TExpr,
        (op, value): (AssignOp, &Expr),
        value_ty: &Type,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let rhs = self.check_expr_expected(value, Some(value_ty))?;
        let mut setup = Vec::new();
        // `op=` needs the key twice.
        let later = has_effects(&rhs) || has_effects(&map) || op != AssignOp::Assign;
        let map = self.settle_indices(map, later || has_effects(&key), &mut setup);
        let key = self.settle_index(key, later, &mut setup);
        let (map, rhs) = self.settle_compound(map, op, rhs, &mut setup);
        let current = self.container_call("at", vec![map.clone(), key.clone()], span)?;
        let value = self.build_assign_value(current, value_ty, op, rhs, span)?;
        let value = self.settle_value(value, &map, value_ty, &mut setup);
        let store = TStmt::Expr(self.container_call("insert", vec![map, key, value], span)?);
        Ok(after_setup(setup, store))
    }

    /// `for key in m` or `for key, value in m`, written out:
    /// `for (let at = m.first(); at >= 0; at = m.next(at)) { let key = m.key_at(at); ... }`
    pub(super) fn check_for_map(
        &mut self,
        (first, second): (Option<&str>, &str),
        iter: &Expr,
        invariants: &[ContractClause],
        body: &Block,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let expr = |kind| Expr { kind, span };
        let var = |name: &str| expr(ExprKind::Var(name.to_string()));
        let bind = |name: &str, init| Stmt::Let { name: name.to_string(), ty: None, init, span };
        let named = is_path(iter);
        let map = if named { iter.clone() } else { var(MAP) };
        let method = |name: &str, args| {
            let base = Box::new(map.clone());
            expr(ExprKind::MethodCall { base, name: name.to_string(), type_args: Vec::new(), args })
        };
        let (key, value) = match first {
            Some(key) => (key, Some(second)),
            None => (second, None),
        };
        let mut stmts = vec![bind(key, method("key_at", vec![var(AT)]))];
        stmts.extend(value.map(|name| bind(name, method("value_at", vec![var(AT)]))));
        stmts.push(Stmt::Block(body.clone()));
        let (lhs, rhs) = (Box::new(var(AT)), Box::new(expr(ExprKind::IntLit(0))));
        let step = Stmt::Assign {
            target: AssignTarget::Var(AT.to_string()),
            op: AssignOp::Assign,
            value: method("next", vec![var(AT)]),
            span,
        };
        let run = Stmt::For {
            init: Some(Box::new(bind(AT, method("first", Vec::new())))),
            cond: Some(expr(ExprKind::Binary { op: BinOp::Gte, lhs, rhs })),
            step: Some(Box::new(step)),
            invariants: invariants.to_vec(),
            body: Block { stmts, ..body.clone() },
            span,
        };
        let mut whole = if named { Vec::new() } else { vec![bind(MAP, iter.clone())] };
        whole.push(run);
        self.check_stmt(&Stmt::Block(Block { stmts: whole, ..body.clone() }))
    }
}

/// The map stays the same object when the loop looks it up again.
fn is_path(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Var(_) => true,
        ExprKind::FieldAccess { base, .. } => is_path(base),
        _ => false,
    }
}
