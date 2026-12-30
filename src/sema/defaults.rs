//! Default values of parameters: `fn open(path: str, mode: int = 420)`.
use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{Type, UnaryOp};
use crate::syntax::loader::Program;

use super::checker::{FnChecker, Tables};
use super::ir::*;
use super::visit::operands_mut;

/// Checks the values where they are declared, so they may use the constants
/// of that module, and adds them to the signatures.
pub(super) fn check_defaults(program: &Program, tables: &Tables) -> Result<(), CompileError> {
    for module in &program.modules {
        for func in &module.ast.functions {
            let mut values = Vec::new();
            let sig = &tables.sigs[module.id][&func.name];
            for (param, (_, ty)) in func.params.iter().zip(&sig.params) {
                let Some(default) = &param.default else { continue };
                let mut checker = FnChecker::new(module, tables, &func.name, Type::Void);
                let mut value = match checker.caller_default(default) {
                    Some(value) => value,
                    None => checker.check_expr_expected(default, Some(ty))?,
                };
                if value.ty != Type::Null && value.ty != *ty {
                    let message = format!("'{}' has the type '{ty}', but its default value is '{}'", param.name, value.ty);
                    return Err(checker.err("E0301", default.span, message));
                }
                if !is_constant(&value) {
                    let message = format!("the default value of '{}' must be a constant", param.name);
                    return Err(checker
                        .err("E0320", default.span, message)
                        .with_hint("compute it inside the function, for example from `null` or `Option.None`"));
                }
                value.ty = ty.clone();
                values.push(value);
            }
            sig.defaults.set(values).expect("each function is checked once");
        }
    }
    Ok(())
}

/// The value as an argument of a call at `span`.
pub(super) fn at_call(value: &TExpr, span: Span) -> TExpr {
    fn set(value: &mut TExpr, span: Span) {
        value.span = span;
        operands_mut(value, &mut |part| set(part, span));
    }
    let mut value = value.clone();
    set(&mut value, span);
    value
}

fn is_constant(value: &TExpr) -> bool {
    match &value.kind {
        TExprKind::IntLit(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::NullLit
        | TExprKind::FuncRef { .. } => true,
        // Every call gets a new array.
        TExprKind::ArrayLit { elems, .. } => elems.iter().all(is_constant),
        TExprKind::Unary { op: UnaryOp::Neg, expr } | TExprKind::Cast { expr, .. } => is_constant(expr),
        TExprKind::NewStruct { field_inits, .. } => {
            !matches!(value.ty, Type::Pointer(_)) && field_inits.iter().all(|(_, _, field)| is_constant(field))
        }
        _ => false,
    }
}
