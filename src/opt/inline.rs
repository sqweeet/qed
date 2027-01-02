use std::collections::{HashMap, HashSet};

use crate::diagnostics::Span;
use crate::sema::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::fold::{is_local_only_expr, remap_stmts};

const INLINE_COST_LIMIT: usize = 95;
const SINGLE_SITE_COST_LIMIT: usize = 180;
const MAX_CALLER_GROWTH: usize = 450;

/// Inlines small, non-recursive functions into callers (including calls nested inside
/// expressions and functions with structured early returns).
pub fn inline_functions(program: &mut CheckedProgram) {
    // Run 2 rounds so bottom-up chains like `sigmoid -> forward -> train_step` inline cleanly.
    for _ in 0..2 {
        let changed = inline_round(program);
        if !changed {
            break;
        }
    }
}

fn inline_round(program: &mut CheckedProgram) -> bool {
    for f in program.functions.iter_mut().chain(&mut program.tests) {
        if !f.involves_value_aggregate(&program.struct_layouts) {
            super::copyprop::expose_callbacks(f);
        }
    }
    let mut call_graph: HashMap<String, HashSet<String>> = HashMap::new();
    let mut call_counts: HashMap<String, usize> = HashMap::new();

    for f in &program.functions {
        let mut callees = HashSet::new();
        collect_calls_in_stmts(&f.body, &mut callees, &mut call_counts);
        call_graph.insert(f.sym_name.clone(), callees);
    }
    for t in &program.tests {
        let mut callees = HashSet::new();
        collect_calls_in_stmts(&t.body, &mut callees, &mut call_counts);
    }

    let mut candidates: HashMap<String, TFunction> = HashMap::new();
    for f in &program.functions {
        if f.is_entry_main
            // After memory lowering an empty void body has no destructor
            // work. Its argument stores still preserve observable effects.
            || (f.body.is_empty() && f.return_type != Type::Void)
            || f.involves_value_aggregate(&program.struct_layouts)
        {
            continue;
        }
        if is_recursive(&f.sym_name, &call_graph) {
            continue;
        }
        if !can_inline_body(&f.body) {
            continue;
        }
        let cost = stmts_cost(&f.body);
        let sites = call_counts.get(&f.sym_name).copied().unwrap_or(0);
        let limit = if sites == 1 {
            SINGLE_SITE_COST_LIMIT
        } else {
            INLINE_COST_LIMIT
        };
        if cost <= limit {
            candidates.insert(f.sym_name.clone(), f.clone());
        }
    }

    if candidates.is_empty() {
        return false;
    }

    let mut any_changed = false;
    for f in program.functions.iter_mut().chain(&mut program.tests) {
        if f.involves_value_aggregate(&program.struct_layouts) {
            continue;
        }
        let mut budget = MAX_CALLER_GROWTH;
        let sym = f.sym_name.clone();
        let mut body = std::mem::take(&mut f.body);
        let mut ctx = InlineCtx {
            caller_sym: &sym,
            slot_names: &mut f.slot_names,
            slot_types: &mut f.slot_types,
            candidates: &candidates,
            budget: &mut budget,
            layouts: &program.struct_layouts,
            registry: &program.func_registry,
            changed: false,
        };
        ctx.inline_stmts(&mut body);
        any_changed |= ctx.changed;
        f.body = body;
    }

    any_changed
}

struct InlineCtx<'a> {
    caller_sym: &'a str,
    slot_names: &'a mut Vec<String>,
    slot_types: &'a mut Vec<Type>,
    candidates: &'a HashMap<String, TFunction>,
    budget: &'a mut usize,
    layouts: &'a HashMap<String, StructLayout>,
    registry: &'a HashMap<String, TFuncRef>,
    changed: bool,
}

impl<'a> InlineCtx<'a> {
    fn alloc_temp(&mut self, prefix: &str, ty: Type) -> usize {
        let id = self.slot_types.len();
        self.slot_names.push(format!("{}_{}", prefix, id));
        self.slot_types.push(ty);
        id
    }

    fn inline_stmts(&mut self, stmts: &mut Vec<TStmt>) {
        let old = std::mem::take(stmts);
        for stmt in old {
            self.inline_stmt(stmt, stmts);
        }
    }

    // A checked call may start a statement, but lifting it out of a larger
    // expression could move a trap past another argument, a print or a guard.
    // Return true only when the entire statement (a void call) was consumed.
    fn inline_checked_call(&mut self, stmt: &mut TStmt, out: &mut Vec<TStmt>) -> bool {
        let standalone = matches!(stmt, TStmt::Expr(_));
        let call = match stmt {
            TStmt::Expr(e)
            | TStmt::StoreLocal { value: e, .. }
            | TStmt::Return { value: Some(e), .. }
            | TStmt::If { cond: e, .. } => e,
            _ => return false,
        };
        let TExprKind::Call { target_sym, args, runtime_requires, .. } = &mut call.kind
        else { return false };
        if runtime_requires.is_empty() || target_sym == self.caller_sym {
            return false;
        }
        let Some(callee) = self.candidates.get(target_sym) else { return false };
        if !standalone && callee.return_type == Type::Void {
            return false;
        }
        // Memory lowering has already evaluated each argument once and
        // substituted its caller slot into the checks. No callee remapping
        // applies to those slots. Require the resulting operands to be atoms.
        if args.len() != callee.params.len() || !args.iter().all(|arg| matches!(
            arg.kind,
            TExprKind::LoadLocal(_) | TExprKind::IntLit(_) | TExprKind::FloatLit(_)
                | TExprKind::BoolLit(_) | TExprKind::StrLit(_) | TExprKind::NullLit
                | TExprKind::FuncRef { .. }
        )) {
            return false;
        }
        let cost = stmts_cost(&callee.body)
            + runtime_requires.iter().map(|(r, _)| 2 + expr_cost(r)).sum::<usize>();
        if *self.budget < cost {
            return false;
        }
        *self.budget -= cost;
        self.changed = true;
        for (cond, msg) in std::mem::take(runtime_requires) {
            out.push(TStmt::Prove {
                cond,
                raw_text: String::new(),
                message: None,
                runtime_failure: Some(msg),
                relies_on: Vec::new(),
                span: call.span,
                emit_runtime_check: true,
            });
        }
        let ret = (callee.return_type != Type::Void)
            .then(|| self.alloc_temp("__inl_ret", callee.return_type.clone()));
        self.emit_inlined_call(callee, std::mem::take(args), ret, call.span, out);
        if let Some(slot) = ret {
            call.kind = TExprKind::LoadLocal(slot);
            return false;
        }
        true
    }

    fn inline_stmt(&mut self, mut stmt: TStmt, out: &mut Vec<TStmt>) {
        if self.inline_checked_call(&mut stmt, out) {
            return;
        }
        // Direct void call statement check before borrowing `stmt`
        let is_inline_void = matches!(
            &stmt,
            TStmt::Expr(e) if matches!(
                &e.kind,
                TExprKind::Call {
                    target_sym,
                    runtime_requires,
                    ..
                } if target_sym != self.caller_sym
                    && runtime_requires.is_empty()
                    && self.candidates.get(target_sym).is_some_and(|c| c.return_type == Type::Void)
            )
        );
        if is_inline_void {
            if let TStmt::Expr(expr) = stmt {
                if let TExprKind::Call {
                    target_sym,
                    callee_key,
                    mut args,
                    ret_is_i32,
                    by_index,
                    runtime_requires,
                } = expr.kind
                {
                    let mut prefix = Vec::new();
                    self.inline_in_args(&callee_key, &mut args, &mut prefix);
                    out.extend(prefix);
                    if let Some(callee) = self.candidates.get(&target_sym) {
                        let cost = stmts_cost(&callee.body);
                        if *self.budget >= cost && args.len() == callee.params.len() {
                            *self.budget -= cost;
                            self.changed = true;
                            self.emit_inlined_call(callee, args, None, expr.span, out);
                            return;
                        }
                    }
                    out.push(TStmt::Expr(TExpr {
                        kind: TExprKind::Call {
                            target_sym,
                            callee_key,
                            args,
                            ret_is_i32,
                    by_index,
                            runtime_requires,
                        },
                        ty: expr.ty,
                        span: expr.span,
                    }));
                    return;
                }
            }
            return;
        }
        match &mut stmt {
            TStmt::Expr(e) => {
                let mut prefix = Vec::new();
                self.inline_in_expr(e, &mut prefix);
                out.extend(prefix);
                out.push(stmt);
            }
            TStmt::StoreLocal { value, .. } => {
                let mut prefix = Vec::new();
                self.inline_in_expr(value, &mut prefix);
                out.extend(prefix);
                out.push(stmt);
            }
            TStmt::StoreIndex {
                base,
                index,
                value,
                ..
            } => {
                let mut prefix = Vec::new();
                self.inline_in_expr(base, &mut prefix);
                let mut idx_pre = Vec::new();
                self.inline_in_expr(index, &mut idx_pre);
                if !idx_pre.is_empty() && !is_local_only_expr(base) {
                    self.hoist_expr_to_temp(base, &mut prefix);
                }
                prefix.extend(idx_pre);
                let mut val_pre = Vec::new();
                self.inline_in_expr(value, &mut val_pre);
                if !val_pre.is_empty() {
                    if !is_local_only_expr(base) {
                        self.hoist_expr_to_temp(base, &mut prefix);
                    }
                    if !is_local_only_expr(index) {
                        self.hoist_expr_to_temp(index, &mut prefix);
                    }
                }
                prefix.extend(val_pre);
                out.extend(prefix);
                out.push(stmt);
            }
            TStmt::StoreField { base, value, .. } => {
                let mut prefix = Vec::new();
                self.inline_in_expr(base, &mut prefix);
                let mut val_pre = Vec::new();
                self.inline_in_expr(value, &mut val_pre);
                if !val_pre.is_empty() && !is_local_only_expr(base) {
                    self.hoist_place_to_temp(base, &mut prefix);
                }
                prefix.extend(val_pre);
                out.extend(prefix);
                out.push(stmt);
            }
            TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => {
                let mut prefix = Vec::new();
                self.inline_in_expr(cond, &mut prefix);
                out.extend(prefix);
                out.push(stmt);
            }
            TStmt::Return { value, .. } => {
                let mut prefix = Vec::new();
                if let Some(v) = value {
                    self.inline_in_expr(v, &mut prefix);
                }
                out.extend(prefix);
                out.push(stmt);
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let mut prefix = Vec::new();
                self.inline_in_expr(cond, &mut prefix);
                out.extend(prefix);
                self.inline_stmts(then_body);
                if let Some(eb) = else_body {
                    self.inline_stmts(eb);
                }
                out.push(stmt);
            }
            TStmt::While { body, .. } => {
                self.inline_stmts(body);
                out.push(stmt);
            }
            TStmt::For {
                init, step, body, ..
            } => {
                if let Some(init_box) = init.take() {
                    let mut init_out = Vec::new();
                    self.inline_stmt(*init_box, &mut init_out);
                    if init_out.len() == 1 {
                        *init = Some(Box::new(init_out.pop().unwrap()));
                    } else {
                        out.extend(init_out);
                    }
                }
                if let Some(step_box) = step.take() {
                    let mut step_out = Vec::new();
                    self.inline_stmt(*step_box, &mut step_out);
                    if step_out.len() == 1 {
                        *step = Some(Box::new(step_out.pop().unwrap()));
                    } else {
                        *step = Some(Box::new(TStmt::Block(step_out)));
                    }
                }
                self.inline_stmts(body);
                out.push(stmt);
            }
            TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
                self.inline_stmts(inner);
                out.push(stmt);
            }
            TStmt::Defer { .. }
            | TStmt::ArenaDestroy { .. }
            | TStmt::DropPtr { .. }
            | TStmt::DropSlice { .. }
            | TStmt::Break
            | TStmt::Continue
            | TStmt::StateMachine { .. } => {
                out.push(stmt);
            }
        }
    }

    /// An inline struct inside an object or slice is a place. A copy of it would
    /// lose the write of a store, or miss a change that a callee must see.
    fn hoist_place_to_temp(&mut self, expr: &mut TExpr, prefix: &mut Vec<TStmt>) {
        let is_place = matches!(expr.kind, TExprKind::FieldLoad { .. } | TExprKind::IndexLoad { .. });
        if is_place && expr.ty.is_value_aggregate(self.layouts) {
            let to_ty = Type::Pointer(Box::new(expr.ty.clone()));
            let place = expr.clone();
            expr.kind = TExprKind::Cast {
                from_ty: place.ty.clone(),
                to_ty: to_ty.clone(),
                expr: Box::new(place),
            };
            expr.ty = to_ty;
        }
        self.hoist_expr_to_temp(expr, prefix);
    }

    fn hoist_expr_to_temp(&mut self, expr: &mut TExpr, prefix: &mut Vec<TStmt>) {
        let ty = expr.ty.clone();
        let span = expr.span;
        let tmp = self.alloc_temp("__inl_eval", ty.clone());
        let taken = std::mem::replace(
            expr,
            TExpr {
                kind: TExprKind::LoadLocal(tmp),
                ty,
                span,
            },
        );
        prefix.push(TStmt::StoreLocal {
            slot: tmp,
            value: taken,
            span,
        });
    }

    /// Only the receiver of `value.method()` is a place: its parameter is a
    /// pointer. A struct passed by value is copied when it is evaluated.
    fn inline_in_args(&mut self, callee_key: &str, args: &mut [TExpr], prefix: &mut Vec<TStmt>) {
        let params = self.registry.get(callee_key).map_or(&[][..], |f| &f.param_types);
        self.inline_in_list(args, params, prefix);
    }

    fn inline_in_expr_list(&mut self, exprs: &mut [TExpr], prefix: &mut Vec<TStmt>) {
        self.inline_in_list(exprs, &[], prefix);
    }

    fn inline_in_list(&mut self, exprs: &mut [TExpr], params: &[Type], prefix: &mut Vec<TStmt>) {
        for i in 0..exprs.len() {
            let mut sub_pre = Vec::new();
            self.inline_in_expr(&mut exprs[i], &mut sub_pre);
            if !sub_pre.is_empty() {
                // Preserve strict left-to-right evaluation order for earlier non-local expressions
                for (n, earlier) in exprs[..i].iter_mut().enumerate() {
                    if is_local_only_expr(earlier) {
                        continue;
                    }
                    if matches!(params.get(n), Some(Type::Pointer(_))) {
                        self.hoist_place_to_temp(earlier, prefix);
                    } else {
                        self.hoist_expr_to_temp(earlier, prefix);
                    }
                }
                prefix.extend(sub_pre);
            }
        }
    }

    fn inline_in_expr(&mut self, expr: &mut TExpr, prefix: &mut Vec<TStmt>) {
        // Only named QED functions in our candidate table have a known
        // internal ABI. Keep foreign and dynamically selected calls indirect.
        if let TExprKind::CallIndirect { callee, args } = &mut expr.kind {
            if let TExprKind::FuncRef { target_sym } = &callee.kind {
                if let Some(target) = self.candidates.get(target_sym) {
                    expr.kind = TExprKind::Call {
                        target_sym: target_sym.clone(),
                        callee_key: target.key.clone(),
                        args: std::mem::take(args),
                        ret_is_i32: false,
                        by_index: false,
                        runtime_requires: Vec::new(),
                    };
                }
            }
        }
        match &mut expr.kind {
            TExprKind::Unary { expr: inner, .. } | TExprKind::Cast { expr: inner, .. } => {
                self.inline_in_expr(inner, prefix);
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                self.inline_in_expr(lhs, prefix);
                // Do not hoist calls out of short-circuit RHS (`&&`, `||`)
                if !matches!(op, BinOp::And | BinOp::Or) {
                    let mut rhs_pre = Vec::new();
                    self.inline_in_expr(rhs, &mut rhs_pre);
                    if !rhs_pre.is_empty() {
                        if !is_local_only_expr(lhs) {
                            self.hoist_expr_to_temp(lhs, prefix);
                        }
                        prefix.extend(rhs_pre);
                    }
                }
            }
            TExprKind::IndexLoad { base, index, .. } => {
                self.inline_in_expr(base, prefix);
                let mut idx_pre = Vec::new();
                self.inline_in_expr(index, &mut idx_pre);
                if !idx_pre.is_empty() {
                    if !is_local_only_expr(base) {
                        self.hoist_expr_to_temp(base, prefix);
                    }
                    prefix.extend(idx_pre);
                }
            }
            TExprKind::FieldLoad { base, .. } => self.inline_in_expr(base, prefix),
            TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => {
                self.inline_in_expr(slice, prefix);
            }
            TExprKind::StrLen { expr: inner } => self.inline_in_expr(inner, prefix),
            TExprKind::StrBuild { parts, .. } => self.inline_in_expr_list(parts, prefix),
            TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => {
                self.inline_in_expr(len, prefix);
            }
            TExprKind::BuiltinFree { ptr_expr, .. } => self.inline_in_expr(ptr_expr, prefix),
            TExprKind::BuiltinPrint { args, .. } => {
                // Each argument is printed before the next is evaluated.
                // A prefix for a later argument could move output or a trap
                // ahead of text already printed in the original program.
                if let Some(first) = args.first_mut() {
                    self.inline_in_expr(first, prefix);
                }
            }
            TExprKind::ArrayLit { elems, .. } => self.inline_in_expr_list(elems, prefix),
            TExprKind::NewStruct { field_inits, .. } => {
                for i in 0..field_inits.len() {
                    let mut sub_pre = Vec::new();
                    self.inline_in_expr(&mut field_inits[i].2, &mut sub_pre);
                    if !sub_pre.is_empty() {
                        for earlier in &mut field_inits[..i] {
                            if !is_local_only_expr(&earlier.2) {
                                self.hoist_expr_to_temp(&mut earlier.2, prefix);
                            }
                        }
                        prefix.extend(sub_pre);
                    }
                }
            }
            TExprKind::Call {
                target_sym,
                callee_key,
                args,
                runtime_requires,
                ..
            } => {
                // First inline nested calls inside arguments (bottom-up!)
                self.inline_in_args(callee_key, args, prefix);

                if !runtime_requires.is_empty() || target_sym == self.caller_sym {
                    return;
                }
                let Some(callee) = self.candidates.get(target_sym) else {
                    return;
                };
                if callee.return_type == Type::Void || args.len() != callee.params.len() {
                    return;
                }
                let cost = stmts_cost(&callee.body);
                if *self.budget < cost {
                    return;
                }
                *self.budget -= cost;
                self.changed = true;

                let call_args = std::mem::take(args);
                let ret_slot = self.alloc_temp("__inl_ret", callee.return_type.clone());
                self.emit_inlined_call(callee, call_args, Some(ret_slot), expr.span, prefix);
                expr.kind = TExprKind::LoadLocal(ret_slot);
            }
            TExprKind::CallIndirect { callee, args } => {
                self.inline_in_expr(callee, prefix);
                let mut arg_pre = Vec::new();
                self.inline_in_expr_list(args, &mut arg_pre);
                if !arg_pre.is_empty() && !is_local_only_expr(callee) {
                    self.hoist_expr_to_temp(callee, prefix);
                }
                prefix.extend(arg_pre);
            }
            TExprKind::IntLit(_)
            | TExprKind::EncodedInt(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::NullLit
            | TExprKind::LoadLocal(_)
            | TExprKind::FuncRef { .. }
            | TExprKind::Move { .. } => {}
        }
    }

    fn emit_inlined_call(
        &mut self,
        callee: &TFunction,
        args: Vec<TExpr>,
        ret_slot: Option<usize>,
        span: Span,
        out: &mut Vec<TStmt>,
    ) {
        let base_slot = self.slot_types.len();
        let mut slot_map = HashMap::with_capacity(callee.slot_types.len());
        for (old_idx, (sname, sty)) in callee
            .slot_names
            .iter()
            .zip(callee.slot_types.iter())
            .enumerate()
        {
            let new_idx = base_slot + old_idx;
            self.slot_names.push(format!("__inl_{}_{}", callee.name, sname));
            self.slot_types.push(sty.clone());
            slot_map.insert(old_idx, new_idx);
        }

        // Bind call arguments to remapped parameter slots
        for ((_, old_param_slot, _), arg_expr) in callee.params.iter().zip(args.into_iter()) {
            let new_slot = slot_map[old_param_slot];
            out.push(TStmt::StoreLocal {
                slot: new_slot,
                value: arg_expr,
                span,
            });
        }

        let mut cloned_body = callee.body.clone();
        remap_stmts(&mut cloned_body, &slot_map);
        let lowered = lower_returns(cloned_body, ret_slot);
        out.extend(lowered);
    }
}

fn collect_calls_in_stmts(
    stmts: &[TStmt],
    callees: &mut HashSet<String>,
    counts: &mut HashMap<String, usize>,
) {
    for s in stmts {
        match s {
            TStmt::StoreLocal { value, .. } => collect_calls_in_expr(value, callees, counts),
            TStmt::StoreIndex {
                base, index, value, ..
            } => {
                collect_calls_in_expr(base, callees, counts);
                collect_calls_in_expr(index, callees, counts);
                collect_calls_in_expr(value, callees, counts);
            }
            TStmt::StoreField { base, value, .. } => {
                collect_calls_in_expr(base, callees, counts);
                collect_calls_in_expr(value, callees, counts);
            }
            TStmt::Expr(e) => collect_calls_in_expr(e, callees, counts),
            TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => {
                collect_calls_in_expr(cond, callees, counts);
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_calls_in_expr(cond, callees, counts);
                collect_calls_in_stmts(then_body, callees, counts);
                if let Some(eb) = else_body {
                    collect_calls_in_stmts(eb, callees, counts);
                }
            }
            TStmt::While { cond, body, .. } => {
                collect_calls_in_expr(cond, callees, counts);
                collect_calls_in_stmts(body, callees, counts);
            }
            TStmt::For {
                init,
                cond,
                step,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_calls_in_stmts(&[(**i).clone()], callees, counts);
                }
                if let Some(c) = cond {
                    collect_calls_in_expr(c, callees, counts);
                }
                if let Some(st) = step {
                    collect_calls_in_stmts(&[(**st).clone()], callees, counts);
                }
                collect_calls_in_stmts(body, callees, counts);
            }
            TStmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_calls_in_expr(v, callees, counts);
                }
            }
            TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
                collect_calls_in_stmts(inner, callees, counts)
            }
            TStmt::Defer { .. }
            | TStmt::ArenaDestroy { .. }
            | TStmt::DropPtr { .. }
            | TStmt::DropSlice { .. }
            | TStmt::Break
            | TStmt::Continue
            | TStmt::StateMachine { .. } => {}
        }
    }
}

fn collect_calls_in_expr(
    expr: &TExpr,
    callees: &mut HashSet<String>,
    counts: &mut HashMap<String, usize>,
) {
    match &expr.kind {
        TExprKind::Call {
            target_sym, args, ..
        } => {
            callees.insert(target_sym.clone());
            *counts.entry(target_sym.clone()).or_insert(0) += 1;
            for a in args {
                collect_calls_in_expr(a, callees, counts);
            }
        }
        TExprKind::Unary { expr: i, .. } | TExprKind::Cast { expr: i, .. } => {
            collect_calls_in_expr(i, callees, counts);
        }
        TExprKind::Binary { lhs, rhs, .. } => {
            collect_calls_in_expr(lhs, callees, counts);
            collect_calls_in_expr(rhs, callees, counts);
        }
        TExprKind::IndexLoad { base, index, .. } => {
            collect_calls_in_expr(base, callees, counts);
            collect_calls_in_expr(index, callees, counts);
        }
        TExprKind::FieldLoad { base, .. } => collect_calls_in_expr(base, callees, counts),
        TExprKind::SliceLen { slice } | TExprKind::SlicePtr { slice } => {
            collect_calls_in_expr(slice, callees, counts);
        }
        TExprKind::StrLen { expr: inner } => collect_calls_in_expr(inner, callees, counts),
        TExprKind::StrBuild { parts, .. } => {
            for p in parts {
                collect_calls_in_expr(p, callees, counts);
            }
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => {
            collect_calls_in_expr(len, callees, counts);
        }
        TExprKind::BuiltinFree { ptr_expr, .. } => collect_calls_in_expr(ptr_expr, callees, counts),
        TExprKind::BuiltinPrint { args, .. } | TExprKind::ArrayLit { elems: args, .. } => {
            for a in args {
                collect_calls_in_expr(a, callees, counts);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, e) in field_inits {
                collect_calls_in_expr(e, callees, counts);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            if let TExprKind::FuncRef { target_sym } = &callee.kind {
                callees.insert(target_sym.clone());
                *counts.entry(target_sym.clone()).or_insert(0) += 1;
            }
            collect_calls_in_expr(callee, callees, counts);
            for a in args {
                collect_calls_in_expr(a, callees, counts);
            }
        }
        _ => {}
    }
}

fn is_recursive(start: &str, graph: &HashMap<String, HashSet<String>>) -> bool {
    let mut visited = HashSet::new();
    let mut stack = Vec::new();
    if let Some(first) = graph.get(start) {
        for next in first {
            stack.push(next.as_str());
        }
    }
    while let Some(cur) = stack.pop() {
        if cur == start {
            return true;
        }
        if visited.insert(cur) {
            if let Some(neighbors) = graph.get(cur) {
                for n in neighbors {
                    stack.push(n.as_str());
                }
            }
        }
    }
    false
}

fn can_inline_body(stmts: &[TStmt]) -> bool {
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            // A later round must not hoist an extracted call-site check
            // into an enclosing expression with different evaluation order.
            TStmt::Prove { runtime_failure: Some(_), .. } => return false,
            TStmt::Return {
                runtime_ensures, ..
            } => {
                if !runtime_ensures.is_empty() {
                    return false;
                }
            }
            TStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if !can_inline_body(then_body) {
                    return false;
                }
                if let Some(eb) = else_body {
                    if !can_inline_body(eb) {
                        return false;
                    }
                }
                let then_has = contains_return(then_body);
                let else_has = else_body.as_deref().is_some_and(contains_return);
                let has_after = idx + 1 < stmts.len();
                if has_after {
                    // Only allow structured early returns when the returning branch always returns
                    if then_has && !always_returns(then_body) {
                        return false;
                    }
                    if else_has && !else_body.as_deref().is_some_and(always_returns) {
                        return false;
                    }
                }
            }
            TStmt::While { body, .. } | TStmt::For { body, .. } => {
                if contains_return(body) {
                    return false;
                }
            }
            TStmt::Block(inner) => {
                if contains_return(inner) {
                    return false;
                }
            }
            TStmt::StateMachine { .. } => return false,
            _ => {}
        }
    }
    true
}

fn contains_return(stmts: &[TStmt]) -> bool {
    stmts.iter().any(|s| match s {
        TStmt::Return { .. } => true,
        TStmt::If {
            then_body,
            else_body,
            ..
        } => contains_return(then_body) || else_body.as_deref().is_some_and(contains_return),
        TStmt::While { body, .. } | TStmt::For { body, .. } | TStmt::Block(body) => {
            contains_return(body)
        }
        _ => false,
    })
}

fn always_returns(stmts: &[TStmt]) -> bool {
    match stmts.last() {
        Some(TStmt::Return { .. }) => true,
        Some(TStmt::If {
            then_body,
            else_body: Some(eb),
            ..
        }) => always_returns(then_body) && always_returns(eb),
        Some(TStmt::Block(inner)) => always_returns(inner),
        _ => false,
    }
}

fn lower_returns(stmts: Vec<TStmt>, ret_slot: Option<usize>) -> Vec<TStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    let mut iter = stmts.into_iter();
    while let Some(stmt) = iter.next() {
        match stmt {
            TStmt::Return { value, span, .. } => {
                if let (Some(rs), Some(v)) = (ret_slot, value) {
                    out.push(TStmt::StoreLocal {
                        slot: rs,
                        value: v,
                        span,
                    });
                }
                break;
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let then_always = always_returns(&then_body);
                let else_always = else_body.as_deref().is_some_and(always_returns);

                if then_always && else_always {
                    out.push(TStmt::If {
                        cond,
                        then_body: lower_returns(then_body, ret_slot),
                        else_body: else_body.map(|eb| lower_returns(eb, ret_slot)),
                        span,
                    });
                    break;
                } else if then_always {
                    let rest: Vec<TStmt> = iter.collect();
                    let mut eb = else_body.unwrap_or_default();
                    eb.extend(rest);
                    out.push(TStmt::If {
                        cond,
                        then_body: lower_returns(then_body, ret_slot),
                        else_body: Some(lower_returns(eb, ret_slot)),
                        span,
                    });
                    break;
                } else if else_always {
                    let rest: Vec<TStmt> = iter.collect();
                    let mut tb = then_body;
                    tb.extend(rest);
                    out.push(TStmt::If {
                        cond,
                        then_body: lower_returns(tb, ret_slot),
                        else_body: else_body.map(|eb| lower_returns(eb, ret_slot)),
                        span,
                    });
                    break;
                } else {
                    out.push(TStmt::If {
                        cond,
                        then_body: lower_returns(then_body, ret_slot),
                        else_body: else_body.map(|eb| lower_returns(eb, ret_slot)),
                        span,
                    });
                    break_or_continue_noop();
                }
            }
            other => out.push(other),
        }
    }
    out
}

#[inline]
fn break_or_continue_noop() {}

fn stmts_cost(stmts: &[TStmt]) -> usize {
    stmts.iter().map(stmt_cost).sum()
}

fn stmt_cost(stmt: &TStmt) -> usize {
    match stmt {
        TStmt::StoreLocal { value, .. } => 1 + expr_cost(value),
        TStmt::StoreIndex {
            base, index, value, ..
        } => 2 + expr_cost(base) + expr_cost(index) + expr_cost(value),
        TStmt::StoreField { base, value, .. } => 2 + expr_cost(base) + expr_cost(value),
        TStmt::Expr(e) => expr_cost(e),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => 2 + expr_cost(cond),
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            2 + expr_cost(cond)
                + stmts_cost(then_body)
                + else_body.as_deref().map_or(0, stmts_cost)
        }
        TStmt::While { cond, body, .. } => 6 + expr_cost(cond) + stmts_cost(body),
        TStmt::For {
            init,
            cond,
            step,
            body,
            ..
        } => {
            6 + init.as_deref().map_or(0, stmt_cost)
                + cond.as_ref().map_or(0, expr_cost)
                + step.as_deref().map_or(0, stmt_cost)
                + stmts_cost(body)
        }
        TStmt::Return { value, .. } => 1 + value.as_ref().map_or(0, expr_cost),
        TStmt::Block(inner) => stmts_cost(inner),
        TStmt::Break | TStmt::Continue => 1,
        TStmt::DropPtr { .. } | TStmt::DropSlice { .. } => 4,
        TStmt::ArenaDestroy { .. } | TStmt::Arena { .. } | TStmt::Defer { .. } => 1000,
        TStmt::StateMachine { .. } => 1000,
    }
}

fn expr_cost(expr: &TExpr) -> usize {
    match &expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_) => 1,
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i }
        | TExprKind::StrLen { expr: i }
        | TExprKind::BuiltinFree { ptr_expr: i, .. } => 1 + expr_cost(i),
        TExprKind::Binary { lhs, rhs, .. } | TExprKind::IndexLoad { base: lhs, index: rhs, .. } => {
            1 + expr_cost(lhs) + expr_cost(rhs)
        }
        TExprKind::Call { args, .. } => 3 + args.iter().map(expr_cost).sum::<usize>(),
        TExprKind::CallIndirect { callee, args } => {
            3 + expr_cost(callee) + args.iter().map(expr_cost).sum::<usize>()
        }
        TExprKind::FuncRef { .. } => 1,
        TExprKind::BuiltinPrint { args, .. }
        | TExprKind::ArrayLit { elems: args, .. }
        | TExprKind::StrBuild { parts: args, .. } => {
            4 + args.iter().map(expr_cost).sum::<usize>()
        }
        TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => 5 + expr_cost(len),
        TExprKind::NewStruct { field_inits, .. } => {
            5 + field_inits.iter().map(|(_, _, e)| expr_cost(e)).sum::<usize>()
        }
        TExprKind::EncodedInt(_) | TExprKind::EncryptedStr { .. } => 10,
        TExprKind::Move { .. } => 1,
    }
}
