//! Prepares the types of the IR for the assembly backends.
//!
//! A register holds a narrow integer in 64 bits, as it holds an `int`. So
//! outside of memory accesses, casts and signatures the two are one type
//! here. An `f32` stays what C calls a `float`: a single in a vector
//! register, a slot or an argument. Whatever computes with it reads it
//! through a cast to `float`, and the checker rounds results back.
use std::collections::HashMap;

use crate::sema::ir::{CheckedProgram, TExpr, TExprKind};
use crate::sema::visit::exprs_mut;
use crate::syntax::ast::Type;

pub fn widen_numbers(program: &mut CheckedProgram) {
    let named: HashMap<String, usize> = program
        .func_registry
        .iter()
        .filter(|(_, f)| f.variadic)
        .map(|(key, f)| (key.clone(), f.param_types.len()))
        .collect();
    for f in program.functions.iter_mut().chain(&mut program.tests) {
        let params = f.params.iter_mut().map(|(_, _, ty)| ty);
        params.chain(&mut f.slot_types).chain([&mut f.return_type]).for_each(widen_type);
        exprs_mut(&mut f.body, &mut |e| expr(e, &named));
    }
}

fn widen_type(ty: &mut Type) {
    if matches!(ty, Type::Narrow(_)) {
        *ty = Type::Int;
    }
}

fn expr(e: &mut TExpr, named: &HashMap<String, usize>) {
    widen_type(&mut e.ty);
    match &mut e.kind {
        TExprKind::FloatLit(_) if e.ty == Type::F32 => {
            e.ty = Type::Float;
            cast(e, Type::F32);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            to_double(lhs);
            to_double(rhs);
        }
        TExprKind::Call { callee_key, args, .. } => {
            // C passes a `float` behind `...` as a `double`.
            if let Some(&named) = named.get(callee_key) {
                args.iter_mut().skip(named).for_each(to_double);
            }
        }
        TExprKind::BuiltinPrint { args: values, .. } | TExprKind::StrBuild { parts: values, .. } => {
            for value in values.iter_mut().filter(|v| v.ty == Type::F32) {
                to_double(value);
                // The runtime reads a double, but prints the digits of an f32.
                value.ty = Type::F32;
            }
        }
        _ => {}
    }
}

fn to_double(e: &mut TExpr) {
    if e.ty == Type::F32 {
        cast(e, Type::Float);
    }
}

fn cast(e: &mut TExpr, to: Type) {
    let (from_ty, span) = (e.ty.clone(), e.span);
    let inner = std::mem::replace(e, TExpr { kind: TExprKind::NullLit, ty: to.clone(), span });
    e.kind = TExprKind::Cast { expr: Box::new(inner), from_ty, to_ty: to };
}
