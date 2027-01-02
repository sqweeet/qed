//! What runs when a function value or a closure is given to `std/thread`.
//!
//! A closure type is an enum with a variant for every function of the program
//! that becomes such a value, see `sema/closures.rs`. A closure written where
//! it is given has one known variant, so the others do not matter for it.

use crate::prover::walk::{each_expr, each_stmt, own_exprs};
use crate::sema::closures::{call_name, closure_name};
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Threads;

/// A function that may run.
pub(super) struct Body<'a> {
    pub func: &'a TFunction,
    /// Its first parameter is the object with the captures.
    pub has_captures: bool,
}

pub(super) fn is_callable(ty: &Type) -> bool {
    matches!(ty, Type::Fn { .. }) || closure_name(ty).is_some()
}

/// The result of calling a value of this type.
pub(super) fn result_of(threads: &Threads, ty: &Type) -> Option<Type> {
    match ty {
        Type::Fn { ret, .. } => Some((**ret).clone()),
        _ => Some(caller(threads, ty)?.return_type.clone()),
    }
}

/// The variants that this closure may be: the tag and what it holds.
pub(super) fn variants<'t>(threads: &'t Threads, arg: &TExpr) -> Vec<(i64, Option<&'t Type>)> {
    let Type::Enum(key, _) = &arg.ty else { return Vec::new() };
    let all = threads.program.struct_layouts.get(key).into_iter().flat_map(|l| &l.enum_variants);
    let known = written(arg);
    all.filter(|(tag, _)| known.is_none_or(|known| known == *tag)).map(|(tag, payload)| (*tag, payload.as_ref())).collect()
}

/// The variant of a closure that is made right here.
fn written(arg: &TExpr) -> Option<i64> {
    let TExprKind::NewStruct { field_inits, .. } = &arg.kind else { return None };
    match field_inits.iter().find(|(offset, _, _)| *offset == 0)?.2.kind {
        TExprKind::IntLit(tag) => Some(tag),
        _ => None,
    }
}

/// The functions that this argument may stand for. If the closure is not
/// written here, these are all variants of its type, so that an error can show
/// one of them. `__qed_call_<type>` comes last and stands for the whole type.
pub(super) fn bodies<'a>(threads: &Threads<'a>, arg: &TExpr) -> Vec<Body<'a>> {
    let plain = |func: &'a TFunction| Body { func, has_captures: false };
    match (&arg.kind, &arg.ty) {
        (TExprKind::FuncRef { target_sym }, _) => threads.by_symbol.get(target_sym.as_str()).copied().map(plain).into_iter().collect(),
        (_, Type::Fn { .. }) => threads.targets(&arg.ty).iter().copied().map(plain).collect(),
        _ => {
            let Some(caller) = caller(threads, &arg.ty) else { return Vec::new() };
            let mut found: Vec<Body> = variants(threads, arg).into_iter().filter_map(|(tag, payload)| {
                Some(Body { func: called(threads, caller, tag)?, has_captures: payload.is_some() })
            }).collect();
            if found.is_empty() || written(arg).is_none() {
                found.push(Body { func: caller, has_captures: true });
            }
            found
        }
    }
}

/// `__qed_call_<type>`: it looks at the variant and calls the function.
fn caller<'a>(threads: &Threads<'a>, ty: &Type) -> Option<&'a TFunction> {
    let key = format!("m0::{}", call_name(closure_name(ty)?));
    threads.functions.get(key.as_str()).copied()
}

/// The function that `caller` calls for the variant with this tag, if it is
/// certain. The last arm has no condition.
fn called<'a>(threads: &Threads<'a>, caller: &'a TFunction, wanted: i64) -> Option<&'a TFunction> {
    let mut found = None;
    each_stmt(&caller.body, &mut |stmt| {
        let TStmt::If { cond, then_body, else_body, .. } = stmt else { return };
        let tag = |cond: &TExpr| match &cond.kind {
            TExprKind::Binary { op: BinOp::Eq, rhs, .. } => match rhs.kind {
                TExprKind::IntLit(tag) => Some(tag),
                _ => None,
            },
            _ => None,
        };
        if tag(cond) == Some(wanted) {
            found = first_call(threads, then_body);
        }
        let last = |s: &TStmt| matches!(s, TStmt::If { cond, .. } if tag(cond).is_some());
        if let (Some(rest), Some(ty)) = (else_body, caller.params.first().map(|p| &p.2)) {
            if !rest.iter().any(last) && last_tag(threads, ty) == Some(wanted) {
                found = first_call(threads, rest);
            }
        }
    });
    found
}

fn last_tag(threads: &Threads, ty: &Type) -> Option<i64> {
    let Type::Enum(key, _) = ty else { return None };
    threads.program.struct_layouts.get(key)?.enum_variants.last().map(|(tag, _)| *tag)
}

fn first_call<'a>(threads: &Threads<'a>, stmts: &'a [TStmt]) -> Option<&'a TFunction> {
    let mut found = None;
    each_stmt(stmts, &mut |stmt| own_exprs(stmt, &mut |e| each_expr(e, &mut |e| {
        if let TExprKind::Call { callee_key, .. } = &e.kind {
            found = found.or(threads.functions.get(callee_key.as_str()).copied());
        }
    })));
    found
}
