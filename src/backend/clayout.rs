//! What an `extern struct` asks of the backends.
//!
//! A `u8` or `bool` takes a word in the structs of QED, but a byte in C. One
//! pass over the typed IR gives such fields the memory type `Narrow::U8`. The
//! backends know how to load and store it, so nothing else depends on the kind
//! of struct.
use crate::diagnostics::CompileError;
use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TStmt};
use crate::sema::visit::{exprs_mut, nodes_mut};
use crate::syntax::ast::{BinOp, Type};
use crate::syntax::number::Narrow;

const BYTE: Type = Type::Narrow(Narrow::U8);

pub fn pack_fields(program: &mut CheckedProgram) {
    let layouts = &program.struct_layouts;
    let is_c = |ty: &Type| ty.struct_layout(layouts).is_some_and(|l| l.c_align.is_some());
    if !layouts.values().any(|l| l.c_align.is_some()) {
        return;
    }
    for f in program.functions.iter_mut().chain(&mut program.tests) {
        nodes_mut(
            &mut f.body,
            &mut |s| {
                if let TStmt::StoreField { base, field_ty, value, .. } = s {
                    if is_c(&base.ty) {
                        store(field_ty, value);
                    }
                }
            },
            &mut |e| match &mut e.kind {
                TExprKind::FieldLoad { base, field_ty, .. } if is_c(&base.ty) => match field_ty {
                    Type::U8 => *field_ty = BYTE,
                    Type::Bool => {
                        *field_ty = BYTE;
                        as_bool(e);
                    }
                    _ => {}
                },
                TExprKind::NewStruct { field_inits, .. } if is_c(&e.ty) => {
                    field_inits.iter_mut().for_each(|(_, ty, value)| store(ty, value));
                }
                _ => {}
            },
        );
    }
}

fn store(field_ty: &mut Type, value: &mut TExpr) {
    if *field_ty == Type::Bool {
        let old = std::mem::replace(&mut value.kind, TExprKind::NullLit);
        let inner = TExpr { kind: old, ty: Type::Bool, span: value.span };
        value.kind = TExprKind::Cast { expr: Box::new(inner), from_ty: Type::Bool, to_ty: Type::Int };
        value.ty = Type::Int;
    }
    if matches!(field_ty, Type::Bool | Type::U8) {
        *field_ty = BYTE;
    }
}

/// C may leave any byte in a `bool` it did not write itself.
fn as_bool(e: &mut TExpr) {
    let span = e.span;
    let load = TExpr { kind: std::mem::replace(&mut e.kind, TExprKind::NullLit), ty: Type::Int, span };
    let zero = TExpr { kind: TExprKind::IntLit(0), ty: Type::Int, span };
    e.kind = TExprKind::Binary { op: BinOp::Neq, lhs: Box::new(load), rhs: Box::new(zero), check_div_zero: false };
}

/// The rules for structs in registers differ between the ABIs and depend on
/// the types of the fields. The assembly backends do not implement them.
pub fn reject_by_value(program: &mut CheckedProgram) -> Result<(), CompileError> {
    let CheckedProgram { functions, tests, struct_layouts: layouts, func_registry: registry, .. } = program;
    let by_value = |params: &[Type], ret: &Type| {
        let is_c = |t: &&Type| t.is_value_struct() && t.struct_layout(layouts).is_some_and(|l| l.c_align.is_some());
        params.iter().chain([ret]).find(is_c).cloned()
    };
    let in_signature = |ty: &Type| match ty {
        Type::Fn { params, ret } => by_value(params, ret),
        _ => None,
    };
    for f in functions.iter_mut().chain(tests) {
        let mut problem = None;
        exprs_mut(&mut f.body, &mut |e| {
            let ty = match &e.kind {
                TExprKind::Call { callee_key, args, .. } => {
                    registry.get(callee_key).filter(|f| f.is_extern).and_then(|callee| {
                        by_value(&callee.param_types, &callee.return_type)
                            .or_else(|| args.iter().map(|a| &a.ty).chain(&callee.param_types).find_map(in_signature))
                    })
                }
                TExprKind::FuncRef { target_sym } => registry
                    .values()
                    .filter(|f| f.is_extern && f.target_sym == *target_sym)
                    .find_map(|f| by_value(&f.param_types, &f.return_type)),
                TExprKind::Cast { from_ty, to_ty, .. } => in_signature(from_ty).or_else(|| in_signature(to_ty)),
                _ => None,
            };
            if let Some(ty) = ty {
                problem.get_or_insert((e.span, ty));
            }
        });
        if let Some((span, ty)) = problem {
            let message = format!("the assembly backends cannot pass '{ty}' to or from C by value");
            return Err(CompileError::with_span("E0328", &f.file, &f.source, span, message)
                .with_hint(format!("pass a '*{ty}', or build with the C backend: without `--safe`, `--backend asm` and `--target`")));
        }
    }
    Ok(())
}
