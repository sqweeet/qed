//! A handle of `std/thread`, `std/tcp` or `std/tls` ends what it stands for when it is
//! dropped. A second one with the same fields would do that again, so only its
//! module may build one or look inside. For the same reason only `std/thread`
//! calls its C functions.
use crate::diagnostics::{CompileError, Span};
use crate::prover::walk::{each_expr, each_stmt, own_exprs};
use crate::sema::global_use::thread_module;
use crate::sema::ir::{CheckedProgram, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::{error, module};

pub(super) fn check(program: &CheckedProgram) -> Result<(), CompileError> {
    if program.struct_layouts.values().all(|layout| layout.release.is_none()) {
        return Ok(());
    }
    let threads = thread_module(program);
    program.functions.iter().chain(&program.tests).try_for_each(|func| private(program, threads, func))
}

fn private(program: &CheckedProgram, threads: Option<&str>, func: &TFunction) -> Result<(), CompileError> {
    let here = module(&func.key);
    let tls = program.struct_layouts.get(&format!("{here}::TlsClient")).is_some_and(|l| l.release.is_some());
    // The value of a `Guard` is for everybody.
    let handle = |ty: &Type, offset: Option<usize>| {
        let object = if let Type::Pointer(object) = ty { object } else { ty };
        let Type::Struct(Some(home), name) = object else { return None };
        let layout = program.struct_layouts.get(&format!("{home}::{name}"))?;
        // TLS is a part of the connections of `std/tcp`.
        let open = home == here || tls && name == "Conn" || layout.release.is_none() || name.starts_with("Guard") && offset == Some(0);
        (!open).then(|| (object.clone(), home.clone()))
    };
    let mut taken = None;
    let mut raw = None;
    let outside = threads.filter(|home| *home != here);
    let mut found: Option<(Type, String, Span)> = None;
    let mut note = |ty: &Type, offset: Option<usize>, span| {
        if let Some((object, home)) = handle(ty, offset) {
            found.get_or_insert((object, home, span));
        }
    };
    each_stmt(&func.body, &mut |stmt| {
        if let TStmt::StoreField { base, offset, span, .. } = stmt {
            note(&base.ty, Some(*offset), *span);
        }
        own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
            TExprKind::FieldLoad { base, offset, .. } => note(&base.ty, Some(*offset), e.span),
            // A call through a value would not be seen by the other checks.
            TExprKind::FuncRef { target_sym } if outside.is_some() => {
                let known = program.func_registry.iter().filter(|(key, _)| Some(module(key)) == outside);
                if known.into_iter().any(|(_, f)| f.target_sym == *target_sym) {
                    taken.get_or_insert(e.span);
                }
            }
            TExprKind::Call { callee_key, .. } if Some(module(callee_key)) == outside => {
                if program.func_registry.get(callee_key).is_some_and(|f| f.is_extern) {
                    raw.get_or_insert(e.span);
                }
            }
            TExprKind::NewStruct { .. } => note(&e.ty, None, e.span),
            // A pointer made by hand has none of the guarantees.
            TExprKind::Cast { from_ty, to_ty, expr } if from_ty != to_ty && !matches!(expr.kind, TExprKind::NullLit) => {
                note(from_ty, None, e.span);
                note(to_ty, None, e.span);
            }
            _ => {}
        }));
    });
    if let Some(span) = taken {
        let message = "a function of 'std.thread' cannot be used as a value".to_string();
        return Err(error(func, "E0420", span, message, "call it directly, or write a function that calls it"));
    }
    if let Some(span) = raw {
        let message = "only 'std.thread' may call its C functions".to_string();
        return Err(error(func, "E0420", span, message, "use the functions and methods of the module"));
    }
    let Some((object, home, span)) = found else { return Ok(()) };
    let owner = if Some(home.as_str()) == threads { "std.thread" } else if object.to_string().contains("Tls") { "std.tls" } else { "std.tcp" };
    let message = format!("only '{owner}' may look inside of '{object}'");
    Err(error(func, "E0420", span, message, "use the functions and methods of the module"))
}
