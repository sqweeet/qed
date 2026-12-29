//! Assignments to the variables of modules: `count += 1` and `config.level = 2`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{ConstVal, TExprKind, TStmt};
use crate::syntax::ast::{AssignOp, Expr, ExprKind};

use super::place::after_setup;
use super::FnChecker;

impl<'a> FnChecker<'a> {
    /// The constant or variable of the module or of a selective import.
    pub(super) fn module_value(&self, name: &str) -> Option<&'a ConstVal> {
        let consts = self.consts;
        let imported = self.module.imported_symbols.get(name).map(|(module, _)| *module);
        [Some(self.module.id), imported].into_iter().flatten().find_map(|id| consts.get(&(id, name.to_string())))
    }

    /// `alias.name` for a module that `alias` imports.
    pub(super) fn variable_of(&self, base: &Expr, name: &str) -> Option<&'a ConstVal> {
        let consts = self.consts;
        let ExprKind::Var(alias) = &base.kind else { return None };
        if self.lookup_var(alias).is_some() {
            return None;
        }
        self.module.imports.get(alias).and_then(|id| consts.get(&(*id, name.to_string())))
    }

    pub(super) fn assign_variable(
        &mut self,
        name: &str,
        op: AssignOp,
        value: &Expr,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let Some(place) = self.module_value(name) else {
            return Err(self.err("E0309", span, format!("undefined variable '{name}'")));
        };
        self.store_variable(name, place, op, value, span)
    }

    pub(super) fn store_variable(
        &mut self,
        name: &str,
        place: &ConstVal,
        op: AssignOp,
        value: &Expr,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let current = self.const_val_to_expr(place, span);
        let (ConstVal::Var { ty, .. }, TExprKind::FieldLoad { base, offset, .. }) = (place, &current.kind) else {
            return Err(self
                .err("E0320", span, format!("'{name}' is a constant"))
                .with_hint(format!("declare it with `let {name} = ...;` to change it")));
        };
        let (base, offset) = ((**base).clone(), *offset);
        let mut rhs = self.check_expr_expected(value, Some(ty))?;
        let mut setup = Vec::new();
        // `count += next()`: the old value is read first, as with a local.
        let current = match op {
            AssignOp::Assign => current,
            _ => self.settle_index(current, crate::sema::effects::has_effects(&rhs), &mut setup),
        };
        rhs = self.build_assign_value(current, ty, op, rhs, span)?;
        Ok(after_setup(setup, TStmt::StoreField { base, offset, field_ty: ty.clone(), value: rhs, span }))
    }
}
