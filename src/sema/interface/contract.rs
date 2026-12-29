//! The contracts of an interface and those of its implementations.
//!
//! An implementation promises at least what the interface promises, and wants
//! nothing that the interface does not want.
use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::loader::LoadedModule;

use super::error;

/// A contract moves to other modules, so it can name only the parameters and
/// the result.
pub(super) fn check(module: &LoadedModule, method: &FunctionDecl) -> Result<(), CompileError> {
    for clause in method.requires.iter().chain(&method.ensures) {
        let mut problem = None;
        let mut expr = clause.expr.clone();
        let known = visit(&mut expr, &mut |name, span| {
            let is_param = method.params.iter().any(|p| p.name == *name && name != "self");
            if !is_param && name != "result" && problem.is_none() {
                problem = Some((format!("'{name}' cannot stand in the contract of an interface"), span));
            }
        });
        if !known {
            problem = Some(("this cannot stand in the contract of an interface".to_string(), clause.expr.span));
        }
        if let Some((message, span)) = problem {
            return Err(error(module, "E0327", span, message)
                .with_hint("it can use the parameters except for `self`, `result`, literals and operators"));
        }
    }
    Ok(())
}

/// Adds the contracts of the interface to a method of `owner`. The method
/// stands in the block of the interface if `inside`.
pub(super) fn take_over(
    module: &LoadedModule,
    wanted: &FunctionDecl,
    method: &mut FunctionDecl,
    decl: &InterfaceDecl,
    owner: &str,
    inside: bool,
) -> Result<(), CompileError> {
    let names: HashMap<&String, &String> =
        wanted.params.iter().zip(&method.params).map(|(a, b)| (&a.name, &b.name)).collect();
    let moved = |clause: &ContractClause| {
        let mut clause = clause.clone();
        clause.span = method.span;
        visit(&mut clause.expr, &mut |name, _| {
            if let Some(own) = names.get(name) {
                *name = (*own).clone();
            }
        });
        set_span(&mut clause.expr, method.span);
        clause
    };
    let requires: Vec<_> = wanted.requires.iter().map(moved).collect();
    let ensures: Vec<_> = wanted.ensures.iter().map(moved).collect();
    for own in &method.requires {
        if !requires.iter().any(|clause| same(clause, own)) {
            let message = format!("'{owner}.{}' requires more than the interface '{}': `{}`", method.name, decl.name, own.raw_text);
            return Err(error(module, "E0326", own.span, message)
                .with_hint("a caller that knows only the interface would not keep it: add it to the interface, or handle the case"));
        }
    }
    if inside && method.requires.is_empty() {
        method.requires = requires;
    }
    for clause in ensures {
        if !method.ensures.iter().any(|own| same(own, &clause)) {
            method.ensures.push(clause);
        }
    }
    Ok(())
}

fn same(a: &ContractClause, b: &ContractClause) -> bool {
    let plain = |clause: &ContractClause| {
        let mut expr = clause.expr.clone();
        set_span(&mut expr, Span::dummy());
        format!("{expr:?}")
    };
    plain(a) == plain(b)
}

/// Every name in the expression. False if it has a part that no contract of an
/// interface has.
fn visit(expr: &mut Expr, on_name: &mut dyn FnMut(&mut String, Span)) -> bool {
    if let ExprKind::Var(name) = &mut expr.kind {
        on_name(name, expr.span);
        return true;
    }
    match parts(expr) {
        Some(parts) => parts.into_iter().fold(true, |known, part| visit(part, on_name) && known),
        None => false,
    }
}

fn set_span(expr: &mut Expr, span: Span) {
    expr.span = span;
    parts(expr).into_iter().flatten().for_each(|part| set_span(part, span));
}

fn parts(expr: &mut Expr) -> Option<Vec<&mut Expr>> {
    Some(match &mut expr.kind {
        ExprKind::Var(_)
        | ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::NullLit => Vec::new(),
        ExprKind::Unary { expr, .. } | ExprKind::FieldAccess { base: expr, .. } => vec![expr],
        ExprKind::Cast { expr, target_ty: Type::Int | Type::Float | Type::U8 } => vec![expr],
        ExprKind::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        ExprKind::Index { base, index } => vec![base, index],
        _ => return None,
    })
}
