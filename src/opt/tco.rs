use crate::diagnostics::Span;
use crate::sema::effects::has_effects;
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::fold::{dummy_bool, is_pure_expr};

/// Eliminates self-tail-recursion and associative integer accumulator tail-recursion
/// by lowering recursive self-calls into structured loops (O(1) stack space).
pub fn eliminate_tail_recursion(func: &mut TFunction) {
    if func.body.is_empty() || func.params.is_empty() || has_runtime_ensures(&func.body) {
        return;
    }

    if try_pure_tco(func) {
        return;
    }

    if func.return_type == Type::Int {
        try_accumulator_tco(func);
    }
}

fn has_runtime_ensures(stmts: &[TStmt]) -> bool {
    for s in stmts {
        match s {
            TStmt::Return {
                runtime_ensures, ..
            } if !runtime_ensures.is_empty() => return true,
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if has_runtime_ensures(then_body)
                    || else_body.as_deref().is_some_and(has_runtime_ensures)
                {
                    return true;
                }
            }
            TStmt::While { body, .. } | TStmt::For { body, .. } | TStmt::Block(body) => {
                if has_runtime_ensures(body) {
                    return true;
                }
            }
            TStmt::StateMachine { .. } => return true,
            _ => {}
        }
    }
    false
}

fn is_self_call(expr: &TExpr, sym: &str, param_count: usize) -> bool {
    matches!(
        &expr.kind,
        TExprKind::Call {
            target_sym,
            args,
            runtime_requires,
            ..
        } if target_sym == sym && args.len() == param_count && runtime_requires.is_empty()
    )
}

fn has_pure_tail_call(stmts: &[TStmt], sym: &str, param_count: usize) -> bool {
    for s in stmts {
        match s {
            TStmt::Return { value: Some(v), .. } if is_self_call(v, sym, param_count) => {
                return true;
            }
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if has_pure_tail_call(then_body, sym, param_count)
                    || else_body
                        .as_deref()
                        .is_some_and(|eb| has_pure_tail_call(eb, sym, param_count))
                {
                    return true;
                }
            }
            TStmt::Block(inner) => {
                if has_pure_tail_call(inner, sym, param_count) {
                    return true;
                }
            }
            // Do not look inside While/For (continue inside inner loop targets inner loop)
            _ => {}
        }
    }
    false
}

fn try_pure_tco(func: &mut TFunction) -> bool {
    let sym = func.sym_name.clone();
    let param_count = func.params.len();
    if !has_pure_tail_call(&func.body, &sym, param_count) {
        return false;
    }

    let param_slots: Vec<(usize, Type)> = func
        .params
        .iter()
        .map(|(_, slot, ty)| (*slot, ty.clone()))
        .collect();

    // Fast clean bottom-tested pattern:
    //   if cond { return base; }
    //   return self(args);
    // Lowers directly to:
    //   if cond { return base; }   <-- enables zero-prologue shrink-wrap on base case
    //   while true {
    //       <ordered param rebind>
    //       if cond { break; }     <-- single-branch bottom-tested loop!
    //   }
    //   return base;
    if func.body.len() == 2 {
        let is_fast = matches!(
            (&func.body[0], &func.body[1]),
            (
                TStmt::If {
                    cond,
                    then_body,
                    else_body: None,
                    ..
                },
                TStmt::Return { value: Some(rec_val), .. }
            ) if then_body.len() == 1
                && matches!(&then_body[0], TStmt::Return { value: Some(b), .. } if !contains_call_to(b, &sym))
                && !contains_call_to(cond, &sym)
                && is_self_call(rec_val, &sym, param_count)
        );
        if is_fast {
            let mut old = std::mem::take(&mut func.body);
            let rec_stmt = old.pop().unwrap();
            let guard_stmt = old.pop().unwrap();

            let (guard_cond, base_expr, guard_span) = match guard_stmt {
                TStmt::If {
                    cond,
                    mut then_body,
                    span,
                    ..
                } => {
                    let base = match then_body.pop().unwrap() {
                        TStmt::Return { value: Some(b), .. } => b,
                        _ => unreachable!(),
                    };
                    (cond, base, span)
                }
                _ => unreachable!(),
            };
            let (args, rec_span) = match rec_stmt {
                TStmt::Return {
                    value: Some(TExpr {
                        kind: TExprKind::Call { args, .. },
                        ..
                    }),
                    span,
                    ..
                } => (args, span),
                _ => unreachable!(),
            };

            let rebind = emit_smart_param_rebind(args, &param_slots, func, rec_span);
            let fast_guard = TStmt::If {
                cond: guard_cond.clone(),
                then_body: vec![TStmt::Return {
                    value: Some(base_expr.clone()),
                    span: guard_span,
                    runtime_ensures: Vec::new(),
                }],
                else_body: None,
                span: guard_span,
            };
            let mut loop_body = rebind;
            loop_body.push(TStmt::If {
                cond: guard_cond,
                then_body: vec![TStmt::Break],
                else_body: None,
                span: guard_span,
            });
            let loop_stmt = TStmt::While {
                cond: dummy_bool(true),
                invariants: Vec::new(),
                body: loop_body,
                span: func.span,
            };
            let final_ret = TStmt::Return {
                value: Some(base_expr),
                span: guard_span,
                runtime_ensures: Vec::new(),
            };
            func.body = vec![fast_guard, loop_stmt, final_ret];
            return true;
        }
    }

    // Allocate reusable temporary slots for multi-param parallel assignment
    let tmp_slots: Vec<usize> = if param_slots.len() > 1 {
        param_slots
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| {
                let s = func.slot_types.len();
                func.slot_names.push(format!("__tco_arg_{}", i));
                func.slot_types.push(ty.clone());
                s
            })
            .collect()
    } else {
        Vec::new()
    };

    let mut body = std::mem::take(&mut func.body);
    rewrite_pure_tail_calls(&mut body, &sym, &param_slots, &tmp_slots);
    if func.return_type == Type::Void {
        body.push(TStmt::Break);
    }

    func.body = vec![TStmt::While {
        cond: dummy_bool(true),
        invariants: Vec::new(),
        body,
        span: func.span,
    }];
    true
}

fn expr_reads_slot(expr: &TExpr, target: usize) -> bool {
    any_expr(expr, &mut |e| {
        matches!(&e.kind, TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } if *s == target)
    })
}

/// True if `test` holds for the expression or any part of it. Every kind is
/// listed: a kind this walk does not know would let parameter rebinding
/// overwrite a slot that is still read.
fn any_expr(expr: &TExpr, test: &mut dyn FnMut(&TExpr) -> bool) -> bool {
    if test(expr) {
        return true;
    }
    match &expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::FuncRef { .. }
        | TExprKind::LoadLocal(_)
        | TExprKind::Move { .. } => false,
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i }
        | TExprKind::StrLen { expr: i }
        | TExprKind::NewArray { len: i, .. }
        | TExprKind::MakeSlice { len: i, .. }
        | TExprKind::BuiltinFree { ptr_expr: i, .. } => any_expr(i, test),
        TExprKind::Binary { lhs, rhs, .. } | TExprKind::IndexLoad { base: lhs, index: rhs, .. } => {
            any_expr(lhs, test) || any_expr(rhs, test)
        }
        TExprKind::BuiltinPrint { args, .. }
        | TExprKind::ArrayLit { elems: args, .. }
        | TExprKind::StrBuild { parts: args, .. } => args.iter().any(|a| any_expr(a, test)),
        TExprKind::Call { args, runtime_requires, .. } => {
            args.iter().any(|a| any_expr(a, test))
                || runtime_requires.iter().any(|(cond, _)| any_expr(cond, test))
        }
        TExprKind::CallIndirect { callee, args } => {
            any_expr(callee, test) || args.iter().any(|a| any_expr(a, test))
        }
        TExprKind::NewStruct { field_inits, .. } => {
            field_inits.iter().any(|(_, _, e)| any_expr(e, test))
        }
    }
}

/// Emits parallel parameter rebinding with topological ordering so non-cyclic
/// updates (like `(n, acc) = (n - 1, acc + (n ^ 7))`) need ZERO temporary slots!
fn emit_smart_param_rebind(
    args: Vec<TExpr>,
    param_slots: &[(usize, Type)],
    func: &mut TFunction,
    span: Span,
) -> Vec<TStmt> {
    if param_slots.len() == 1 {
        return vec![TStmt::StoreLocal {
            slot: param_slots[0].0,
            value: args.into_iter().next().unwrap(),
            span,
        }];
    }

    let mut remaining: Vec<(usize, Type, TExpr)> = param_slots
        .iter()
        .cloned()
        .zip(args.into_iter())
        .map(|((s, t), a)| (s, t, a))
        .collect();
    let mut out = Vec::with_capacity(remaining.len() * 2);

    // Greedily emit any pure update whose destination slot is NOT read by any other remaining arg
    while !remaining.is_empty() {
        let mut emitted_idx = None;
        // A call can change an inline struct through its address, so a copy
        // of one keeps its place among the calls.
        let runs = remaining.iter().any(|(_, _, arg)| has_effects(arg));
        for i in 0..remaining.len() {
            let dst = remaining[i].0;
            let needed_later = remaining
                .iter()
                .enumerate()
                .any(|(j, (_, _, arg))| j != i && expr_reads_slot(arg, dst));
            let watched = runs && matches!(remaining[i].1, Type::Struct(..) | Type::Enum(..));
            if !needed_later && !watched && is_pure_expr(&remaining[i].2) {
                emitted_idx = Some(i);
                break;
            }
        }
        if let Some(i) = emitted_idx {
            let (slot, _, arg) = remaining.remove(i);
            if !matches!(arg.kind, TExprKind::LoadLocal(s) if s == slot) {
                out.push(TStmt::StoreLocal {
                    slot,
                    value: arg,
                    span,
                });
            }
        } else {
            // Remaining items have a cyclic dependency (e.g. `(a, b) = (b, a)`) or side effects: use temps
            let mut temps = Vec::with_capacity(remaining.len());
            for (k, (_, ty, arg)) in remaining.iter().enumerate() {
                let ts = func.slot_types.len();
                func.slot_names.push(format!("__tco_cyc_{}", k));
                func.slot_types.push(ty.clone());
                out.push(TStmt::StoreLocal {
                    slot: ts,
                    value: arg.clone(),
                    span,
                });
                temps.push(ts);
            }
            for ((slot, ty, _), ts) in remaining.into_iter().zip(temps.into_iter()) {
                out.push(TStmt::StoreLocal {
                    slot,
                    value: TExpr {
                        kind: TExprKind::LoadLocal(ts),
                        ty,
                        span,
                    },
                    span,
                });
            }
            break;
        }
    }
    out
}

fn emit_param_rebind(
    args: Vec<TExpr>,
    param_slots: &[(usize, Type)],
    tmp_slots: &[usize],
    span: Span,
) -> Vec<TStmt> {
    let mut stmts = Vec::with_capacity(args.len() * 2 + 1);
    if param_slots.len() == 1 {
        stmts.push(TStmt::StoreLocal {
            slot: param_slots[0].0,
            value: args.into_iter().next().unwrap(),
            span,
        });
    } else {
        for (arg, &tslot) in args.into_iter().zip(tmp_slots.iter()) {
            stmts.push(TStmt::StoreLocal {
                slot: tslot,
                value: arg,
                span,
            });
        }
        for (&(pslot, ref pty), &tslot) in param_slots.iter().zip(tmp_slots.iter()) {
            stmts.push(TStmt::StoreLocal {
                slot: pslot,
                value: TExpr {
                    kind: TExprKind::LoadLocal(tslot),
                    ty: pty.clone(),
                    span,
                },
                span,
            });
        }
    }
    stmts
}

fn rewrite_pure_tail_calls(
    stmts: &mut Vec<TStmt>,
    sym: &str,
    param_slots: &[(usize, Type)],
    tmp_slots: &[usize],
) {
    let old = std::mem::take(stmts);
    for stmt in old {
        match stmt {
            TStmt::Return {
                value: Some(val),
                span,
                ..
            } if is_self_call(&val, sym, param_slots.len()) => {
                if let TExprKind::Call { args, .. } = val.kind {
                    stmts.extend(emit_param_rebind(args, param_slots, tmp_slots, span));
                    stmts.push(TStmt::Continue);
                }
            }
            TStmt::If {
                cond,
                mut then_body,
                mut else_body,
                span,
            } => {
                rewrite_pure_tail_calls(&mut then_body, sym, param_slots, tmp_slots);
                if let Some(ref mut eb) = else_body {
                    rewrite_pure_tail_calls(eb, sym, param_slots, tmp_slots);
                }
                stmts.push(TStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                });
            }
            TStmt::Block(mut inner) => {
                rewrite_pure_tail_calls(&mut inner, sym, param_slots, tmp_slots);
                stmts.push(TStmt::Block(inner));
            }
            other => stmts.push(other),
        }
    }
}

/// Checks if `expr` is `residual op self_call(args)` or `self_call(args) op pure_residual`
/// for an associative wrapping-i64 operator (`+` or `*`).
fn match_acc_tail_expr(expr: &TExpr, sym: &str, param_count: usize) -> Option<BinOp> {
    if let TExprKind::Binary {
        op: op @ (BinOp::Add | BinOp::Mul),
        lhs,
        rhs,
        ..
    } = &expr.kind
    {
        if is_self_call(rhs, sym, param_count) {
            return Some(*op);
        }
        if is_self_call(lhs, sym, param_count) && is_pure_expr(rhs) {
            return Some(*op);
        }
    }
    None
}

fn find_acc_op(stmts: &[TStmt], sym: &str, param_count: usize) -> Option<BinOp> {
    for s in stmts {
        match s {
            TStmt::Return { value: Some(v), .. } => {
                if let Some(op) = match_acc_tail_expr(v, sym, param_count) {
                    return Some(op);
                }
            }
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(op) = find_acc_op(then_body, sym, param_count) {
                    return Some(op);
                }
                if let Some(eb) = else_body {
                    if let Some(op) = find_acc_op(eb, sym, param_count) {
                        return Some(op);
                    }
                }
            }
            TStmt::Block(inner) => {
                if let Some(op) = find_acc_op(inner, sym, param_count) {
                    return Some(op);
                }
            }
            _ => {}
        }
    }
    None
}

fn contains_call_to(expr: &TExpr, sym: &str) -> bool {
    any_expr(expr, &mut |e| matches!(&e.kind, TExprKind::Call { target_sym, .. } if target_sym == sym))
}

fn try_accumulator_tco(func: &mut TFunction) -> bool {
    let sym = func.sym_name.clone();
    let param_count = func.params.len();
    let Some(acc_op) = find_acc_op(&func.body, &sym, param_count) else {
        return false;
    };

    let identity = match acc_op {
        BinOp::Add => 0i64,
        BinOp::Mul => 1i64,
        _ => return false,
    };

    let param_slots: Vec<(usize, Type)> = func
        .params
        .iter()
        .map(|(_, slot, ty)| (*slot, ty.clone()))
        .collect();

    let acc_slot = func.slot_types.len();
    func.slot_names.push("__tco_acc".to_string());
    func.slot_types.push(Type::Int);

    let tmp_slots: Vec<usize> = if param_slots.len() > 1 {
        param_slots
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| {
                let s = func.slot_types.len();
                func.slot_names.push(format!("__tco_arg_{}", i));
                func.slot_types.push(ty.clone());
                s
            })
            .collect()
    } else {
        Vec::new()
    };

    // Fast clean pattern:
    //   if cond { return base; }
    //   return residual op self(args);
    // Lowers directly to:
    //   if cond { return base; }   <-- enables zero-prologue shrink-wrap on base case!
    //   let __acc = identity;
    //   while true {
    //       __acc = __acc op residual;
    //       params = args;
    //       if cond { break; }     <-- bottom-tested loop!
    //   }
    //   return __acc op base;
    if func.body.len() == 2 {
        let is_fast_pattern = matches!(
            (&func.body[0], &func.body[1]),
            (
                TStmt::If {
                    cond,
                    then_body,
                    else_body: None,
                    ..
                },
                TStmt::Return { value: Some(rec_val), .. }
            ) if then_body.len() == 1
                && matches!(&then_body[0], TStmt::Return { value: Some(b), .. } if !contains_call_to(b, &sym))
                && !contains_call_to(cond, &sym)
                && match_acc_tail_expr(rec_val, &sym, param_count) == Some(acc_op)
        );
        if is_fast_pattern {
            let mut old = std::mem::take(&mut func.body);
            let rec_stmt = old.pop().unwrap();
            let guard_stmt = old.pop().unwrap();

            let (guard_cond, base_expr, guard_span) = match guard_stmt {
                TStmt::If {
                    cond,
                    mut then_body,
                    span,
                    ..
                } => {
                    let base = match then_body.pop().unwrap() {
                        TStmt::Return { value: Some(b), .. } => b,
                        _ => unreachable!(),
                    };
                    (cond, base, span)
                }
                _ => unreachable!(),
            };

            let (residual, args, rec_span) = match rec_stmt {
                TStmt::Return {
                    value: Some(v),
                    span: _,
                    ..
                } => extract_acc_parts(v, &sym, param_count),
                _ => unreachable!(),
            };

            let fast_guard = TStmt::If {
                cond: guard_cond.clone(),
                then_body: vec![TStmt::Return {
                    value: Some(base_expr.clone()),
                    span: guard_span,
                    runtime_ensures: Vec::new(),
                }],
                else_body: None,
                span: guard_span,
            };

            let init_acc = TStmt::StoreLocal {
                slot: acc_slot,
                value: TExpr {
                    kind: TExprKind::IntLit(identity),
                    ty: Type::Int,
                    span: func.span,
                },
                span: func.span,
            };

            let mut loop_body = Vec::new();
            loop_body.push(TStmt::StoreLocal {
                slot: acc_slot,
                value: TExpr {
                    kind: TExprKind::Binary {
                        op: acc_op,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(acc_slot),
                            ty: Type::Int,
                            span: rec_span,
                        }),
                        rhs: Box::new(residual),
                        check_div_zero: false,
                    },
                    ty: Type::Int,
                    span: rec_span,
                },
                span: rec_span,
            });
            loop_body.extend(emit_param_rebind(args, &param_slots, &tmp_slots, rec_span));
            loop_body.push(TStmt::If {
                cond: guard_cond,
                then_body: vec![TStmt::Break],
                else_body: None,
                span: guard_span,
            });

            let loop_stmt = TStmt::While {
                cond: dummy_bool(true),
                invariants: Vec::new(),
                body: loop_body,
                span: func.span,
            };

            let final_ret = TStmt::Return {
                value: Some(TExpr {
                    kind: TExprKind::Binary {
                        op: acc_op,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(acc_slot),
                            ty: Type::Int,
                            span: guard_span,
                        }),
                        rhs: Box::new(base_expr),
                        check_div_zero: false,
                    },
                    ty: Type::Int,
                    span: guard_span,
                }),
                span: guard_span,
                runtime_ensures: Vec::new(),
            };

            func.body = vec![fast_guard, init_acc, loop_stmt, final_ret];
            return true;
        }
    }

    // General accumulator TCO fallback
    let mut body = std::mem::take(&mut func.body);
    rewrite_acc_returns(
        &mut body,
        &sym,
        acc_op,
        acc_slot,
        &param_slots,
        &tmp_slots,
        0,
    );

    let init_acc = TStmt::StoreLocal {
        slot: acc_slot,
        value: TExpr {
            kind: TExprKind::IntLit(identity),
            ty: Type::Int,
            span: func.span,
        },
        span: func.span,
    };

    func.body = vec![
        init_acc,
        TStmt::While {
            cond: dummy_bool(true),
            invariants: Vec::new(),
            body,
            span: func.span,
        },
    ];
    true
}

fn extract_acc_parts(expr: TExpr, sym: &str, param_count: usize) -> (TExpr, Vec<TExpr>, Span) {
    let span = expr.span;
    if let TExprKind::Binary { lhs, rhs, .. } = expr.kind {
        if is_self_call(&rhs, sym, param_count) {
            if let TExprKind::Call { args, .. } = rhs.kind {
                return (*lhs, args, span);
            }
        }
        if is_self_call(&lhs, sym, param_count) {
            if let TExprKind::Call { args, .. } = lhs.kind {
                return (*rhs, args, span);
            }
        }
    }
    unreachable!("extract_acc_parts called on non-matching expr")
}

fn rewrite_acc_returns(
    stmts: &mut Vec<TStmt>,
    sym: &str,
    acc_op: BinOp,
    acc_slot: usize,
    param_slots: &[(usize, Type)],
    tmp_slots: &[usize],
    loop_depth: usize,
) {
    let old = std::mem::take(stmts);
    for stmt in old {
        match stmt {
            TStmt::Return {
                value: Some(val),
                span,
                runtime_ensures,
            } => {
                if loop_depth == 0
                    && match_acc_tail_expr(&val, sym, param_slots.len()) == Some(acc_op)
                {
                    let (residual, args, rspan) = extract_acc_parts(val, sym, param_slots.len());
                    stmts.push(TStmt::StoreLocal {
                        slot: acc_slot,
                        value: TExpr {
                            kind: TExprKind::Binary {
                                op: acc_op,
                                lhs: Box::new(TExpr {
                                    kind: TExprKind::LoadLocal(acc_slot),
                                    ty: Type::Int,
                                    span: rspan,
                                }),
                                rhs: Box::new(residual),
                                check_div_zero: false,
                            },
                            ty: Type::Int,
                            span: rspan,
                        },
                        span: rspan,
                    });
                    stmts.extend(emit_param_rebind(args, param_slots, tmp_slots, rspan));
                    stmts.push(TStmt::Continue);
                } else {
                    stmts.push(TStmt::Return {
                        value: Some(TExpr {
                            kind: TExprKind::Binary {
                                op: acc_op,
                                lhs: Box::new(TExpr {
                                    kind: TExprKind::LoadLocal(acc_slot),
                                    ty: Type::Int,
                                    span,
                                }),
                                rhs: Box::new(val),
                                check_div_zero: false,
                            },
                            ty: Type::Int,
                            span,
                        }),
                        span,
                        runtime_ensures,
                    });
                }
            }
            TStmt::If {
                cond,
                mut then_body,
                mut else_body,
                span,
            } => {
                rewrite_acc_returns(
                    &mut then_body,
                    sym,
                    acc_op,
                    acc_slot,
                    param_slots,
                    tmp_slots,
                    loop_depth,
                );
                if let Some(ref mut eb) = else_body {
                    rewrite_acc_returns(
                        eb,
                        sym,
                        acc_op,
                        acc_slot,
                        param_slots,
                        tmp_slots,
                        loop_depth,
                    );
                }
                stmts.push(TStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                });
            }
            TStmt::While {
                cond,
                invariants,
                mut body,
                span,
            } => {
                rewrite_acc_returns(
                    &mut body,
                    sym,
                    acc_op,
                    acc_slot,
                    param_slots,
                    tmp_slots,
                    loop_depth + 1,
                );
                stmts.push(TStmt::While {
                    cond,
                    invariants,
                    body,
                    span,
                });
            }
            TStmt::For {
                init,
                cond,
                step,
                invariants,
                mut body,
                span,
                iter_source,
            } => {
                rewrite_acc_returns(
                    &mut body,
                    sym,
                    acc_op,
                    acc_slot,
                    param_slots,
                    tmp_slots,
                    loop_depth + 1,
                );
                stmts.push(TStmt::For {
                    init,
                    cond,
                    step,
                    invariants,
                    body,
                    span,
                    iter_source,
                });
            }
            TStmt::Block(mut inner) => {
                rewrite_acc_returns(
                    &mut inner,
                    sym,
                    acc_op,
                    acc_slot,
                    param_slots,
                    tmp_slots,
                    loop_depth,
                );
                stmts.push(TStmt::Block(inner));
            }
            other => stmts.push(other),
        }
    }
}
