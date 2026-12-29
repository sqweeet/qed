//! Which values may go to another thread (`E0420`): those that own everything
//! they lead to, and the handles of `std/thread`.

use crate::diagnostics::CompileError;
use crate::prover::walk::{each_expr, each_stmt, own_exprs};
use crate::sema::closures::is_cell;
use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::closures::{result_of, variants};
use super::{error, module, Entry, Threads};

pub(super) fn check(threads: &Threads) -> Result<(), CompileError> {
    for entry in &threads.entries {
        let arg = |index: usize| &entry.args[index];
        let result = |of: &TExpr, what: &str| match result_of(threads, &of.ty) {
            Some(ty) => sendable(threads, entry, &ty, what),
            None => Ok(()),
        };
        match entry.name.as_str() {
            "spawn" | "start" => {
                closure(threads, entry, arg(0))?;
                result(arg(0), "the result of the thread, ")?;
            }
            "spawn_with" | "start_with" => {
                sendable(threads, entry, &arg(1).ty, "")?;
                result(arg(0), "the result of the thread, ")?;
            }
            "Channel.send" => sendable(threads, entry, &arg(1).ty, "")?,
            "new_mutex" => sendable(threads, entry, &arg(0).ty, "")?,
            "parallel_map" => result(arg(2), "the result of the loop, ")?,
            // Every call has to be recognized, or its checks would be missing.
            name if !name.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.') || name.is_empty() => {
                let message = format!("'{name}' of 'std.thread' cannot be checked");
                return Err(error(entry.func, "E0420", entry.span, message, "use simpler type arguments"));
            }
            _ => {}
        }
    }
    let program = threads.program;
    program.functions.iter().chain(&program.tests).try_for_each(|func| private(threads, func))
}

/// A closure that is written where it is given brings only its own captures.
fn closure(threads: &Threads, entry: &Entry, arg: &TExpr) -> Result<(), CompileError> {
    let mut payloads = variants(threads, arg).into_iter().filter_map(|(_, payload)| payload);
    let Some(problem) = payloads.find_map(|ty| problem(threads, ty, true, &mut Vec::new())) else { return Ok(()) };
    let message = format!("this closure cannot run in another thread: {problem}");
    Err(error(entry.func, "E0420", entry.span, message,
        "write `move fn` and let it take values that own all their parts, or handles such as `*Mutex<T>`, `*Channel<T>` and `*AtomicInt`; `clone()` them first if you need them later"))
}

fn sendable(threads: &Threads, entry: &Entry, ty: &Type, what: &str) -> Result<(), CompileError> {
    let mut seen = Vec::new();
    let Some(problem) = problem(threads, ty, true, &mut seen) else { return Ok(()) };
    let message = format!("{what}'{ty}' cannot cross to another thread: {problem}");
    Err(error(entry.func, "E0420", entry.span, message, "send values that own all their parts: `own` fields, numbers, a `Vec`, or handles such as `*Mutex<T>`, `*Channel<T>` and `*AtomicInt`"))
}

/// Why a value of this type may lead to memory that somebody else can reach.
/// `owned`: the place that holds the value owns what it leads to.
fn problem(threads: &Threads, ty: &Type, owned: bool, seen: &mut Vec<(Type, bool)>) -> Option<String> {
    let layouts = &threads.program.struct_layouts;
    let borrowed = || Some(format!("a '{ty}' that nobody owns may be in use elsewhere"));
    if seen.iter().any(|(known, how)| known == ty && *how == owned) {
        return None;
    }
    seen.push((ty.clone(), owned));
    match ty {
        Type::Int | Type::U8 | Type::Float | Type::Bool | Type::Void | Type::Narrow(_) | Type::F32 | Type::Fn { .. } | Type::Null => None,
        Type::Ptr | Type::Generic(..) | Type::Closure { .. } => Some(format!("nobody knows what a '{ty}' leads to")),
        Type::Str => if owned { None } else { borrowed() },
        Type::Slice(elem) => match ty.owned_elements(layouts) {
            _ if !owned => borrowed(),
            Some(elem) => problem(threads, elem, true, seen),
            None => problem(threads, elem, false, seen).map(|_| format!("a '{ty}' does not own its elements")),
        },
        Type::Enum(key, _) => {
            let payloads = layouts.get(key).into_iter().flat_map(|l| &l.enum_variants);
            payloads.filter_map(|(_, payload)| payload.as_ref()).find_map(|p| problem(threads, p, owned, seen))
        }
        Type::Struct(Some(home), name) => {
            let layout = layouts.get(&format!("{home}::{name}"))?;
            fields(threads, ty, layout, seen)
        }
        Type::Struct(None, _) => Some("its type is not known".to_string()),
        // However a closure holds it, the function that made it does as well.
        Type::Pointer(object) if is_cell(object) => {
            Some("the thread that made the closure can change this variable too".to_string())
        }
        Type::Pointer(_) if !owned => borrowed(),
        Type::Pointer(object) => match &**object {
            Type::Struct(Some(home), name) => {
                let layout = layouts.get(&format!("{home}::{name}"))?;
                match layout.release {
                    // What is inside was checked when it got there.
                    Some(_) if !name.starts_with("Guard") => None,
                    Some(_) => Some("the thread that holds a lock has to open it".to_string()),
                    None => fields(threads, object, layout, seen),
                }
            }
            elem if problem(threads, elem, false, seen).is_none() => None,
            _ => Some(format!("a '{ty}' does not know its elements")),
        },
    }
}

fn fields(threads: &Threads, object: &Type, layout: &StructLayout, seen: &mut Vec<(Type, bool)>) -> Option<String> {
    let elements = layout.live_elems.iter().map(|(_, _, elem)| elem);
    let entries = layout.map_drop.iter().flat_map(|m| [&m.4, &m.5]);
    let mut contents = elements.chain(entries).peekable();
    if contents.peek().is_some() {
        return contents.find_map(|ty| problem(threads, ty, true, seen));
    }
    layout.fields.iter().find_map(|(name, ty, at)| {
        let owned = layout.owned_fields.iter().any(|(owned, _)| owned == at);
        let problem = match layout.buffers.contains(at) {
            true => Some(format!("a '{ty}' does not know its elements")),
            false => problem(threads, ty, owned, seen),
        };
        problem.map(|why| if why.starts_with("the field") { why } else { format!("the field '{name}' of '{object}': {why}") })
    })
}

/// The fields of a handle keep it safe. Only the value of a `Guard` is for
/// everybody.
fn private(threads: &Threads, func: &TFunction) -> Result<(), CompileError> {
    if module(&func.key) == threads.home {
        return Ok(());
    }
    let handle = |ty: &Type| {
        let object = if let Type::Pointer(object) = ty { object } else { ty };
        let Type::Struct(Some(home), name) = object else { return None };
        (home == threads.home).then(|| (object.clone(), name.starts_with("Guard")))
    };
    let home = |sym: &str| threads.by_symbol.get(sym).is_some_and(|f| module(&f.key) == threads.home);
    let mut taken = None;
    let mut found = None;
    let mut note = |ty: &Type, offset: Option<usize>, span| {
        let Some((object, is_guard)) = handle(ty) else { return };
        if !(is_guard && offset == Some(0)) {
            found.get_or_insert((object, span));
        }
    };
    each_stmt(&func.body, &mut |stmt| {
        if let TStmt::StoreField { base, offset, span, .. } = stmt {
            note(&base.ty, Some(*offset), *span);
        }
        own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
            TExprKind::FieldLoad { base, offset, .. } => note(&base.ty, Some(*offset), e.span),
            // A call through a value would not be seen here.
            TExprKind::FuncRef { target_sym } if home(target_sym) => {
                taken.get_or_insert(e.span);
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
    let Some((object, span)) = found else { return Ok(()) };
    let message = format!("only 'std.thread' may look inside of '{object}'");
    Err(error(func, "E0420", span, message, "use the functions and methods of the module"))
}
