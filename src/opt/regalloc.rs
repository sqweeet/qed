use std::collections::HashMap;

use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotLoc {
    Reg(&'static str),
    Stack(usize),
    Unused,
}

#[derive(Debug, Clone)]
pub struct RegPlan {
    pub is_leaf: bool,
    pub locations: Vec<SlotLoc>,
    pub saved_int_regs: Vec<&'static str>,
    pub saved_flt_regs: Vec<&'static str>,
    pub spill_count: usize,
}

impl RegPlan {
    /// Fallback plan with every slot on stack (used for `--no-opt` and `--safe` stack-zeroing).
    pub fn all_stack(slot_count: usize) -> Self {
        Self {
            is_leaf: false,
            locations: (0..slot_count).map(SlotLoc::Stack).collect(),
            saved_int_regs: Vec::new(),
            saved_flt_regs: Vec::new(),
            spill_count: slot_count,
        }
    }

    pub fn loc(&self, slot: usize) -> SlotLoc {
        self.locations
            .get(slot)
            .copied()
            .unwrap_or(SlotLoc::Stack(slot))
    }

    pub fn reg_of(&self, slot: usize) -> Option<&'static str> {
        match self.loc(slot) {
            SlotLoc::Reg(r) => Some(r),
            _ => None,
        }
    }
}

fn requires_all_stack(func: &TFunction, layouts: &HashMap<String, StructLayout>) -> bool {
    func.zero_stack || func.involves_value_aggregate(layouts) || has_state_machine(&func.body)
}

/// Computes a register allocation plan for ARM64 macOS (AAPCS64).
/// - Non-leaf functions allocate hot locals into callee-saved `x19..x28` and `d8..d15`.
/// - Leaf functions additionally allocate into caller-saved `x12..x15`, unused arg regs `x7..x3`,
///   and `d16..d31` with zero prologue/epilogue save/restore overhead.
pub fn plan_arm64(
    func: &TFunction,
    layouts: &HashMap<String, StructLayout>,
    opt_enabled: bool,
) -> RegPlan {
    if !opt_enabled || requires_all_stack(func, layouts) {
        return RegPlan::all_stack(func.slot_types.len());
    }

    let is_leaf = is_leaf_function(func);
    let weights = compute_slot_weights(func);
    let n_int_params = func
        .params
        .iter()
        .filter(|(_, _, ty)| *ty != Type::Float)
        .count();

    let mut int_pool: Vec<(&'static str, bool)> = Vec::new();
    if is_leaf {
        // Caller-saved regs (saved=false): never overlap incoming params or scratch (x0..x2, x9..x11)
        for r in ["x12", "x13", "x14", "x15"] {
            int_pool.push((r, false));
        }
        let extra_param_regs: [(&'static str, usize); 5] = [
            ("x7", 7),
            ("x6", 6),
            ("x5", 5),
            ("x4", 4),
            ("x3", 3),
        ];
        for (r, idx) in extra_param_regs {
            if idx >= n_int_params {
                int_pool.push((r, false));
            }
        }
    }
    for r in [
        "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28",
    ] {
        int_pool.push((r, true));
    }

    let mut flt_pool: Vec<(&'static str, bool)> = Vec::new();
    if is_leaf {
        for r in [
            "d16", "d17", "d18", "d19", "d20", "d21", "d22", "d23", "d24", "d25", "d26", "d27",
            "d28", "d29", "d30", "d31",
        ] {
            flt_pool.push((r, false));
        }
    }
    for r in ["d8", "d9", "d10", "d11", "d12", "d13", "d14", "d15"] {
        flt_pool.push((r, true));
    }

    assign_slots(func, is_leaf, &weights, &int_pool, &flt_pool)
}

/// Computes a register allocation plan for x86_64 Linux (System V AMD64 ABI).
/// - Non-leaf functions allocate hot integer locals into callee-saved `rbx, r12..r15`.
/// - Leaf functions additionally use unused caller-saved int regs (`r9, r8, rsi, rdi`)
///   and caller-saved float regs `xmm8..xmm15` with zero save/restore overhead.
pub fn plan_x86_64(
    func: &TFunction,
    layouts: &HashMap<String, StructLayout>,
    opt_enabled: bool,
) -> RegPlan {
    if !opt_enabled || requires_all_stack(func, layouts) {
        return RegPlan::all_stack(func.slot_types.len());
    }

    let is_leaf = is_leaf_function(func);
    let weights = compute_slot_weights(func);
    let n_int_params = func
        .params
        .iter()
        .filter(|(_, _, ty)| *ty != Type::Float)
        .count();

    let mut int_pool: Vec<(&'static str, bool)> = Vec::new();
    if is_leaf {
        // Scratch regs are rax, rcx, rdx, r10, r11; SysV params are rdi(0), rsi(1), rdx(2), rcx(3), r8(4), r9(5)
        if n_int_params <= 5 {
            int_pool.push(("r9", false));
        }
        if n_int_params <= 4 {
            int_pool.push(("r8", false));
        }
        if n_int_params <= 1 {
            int_pool.push(("rsi", false));
        }
        if n_int_params == 0 {
            int_pool.push(("rdi", false));
        }
    }
    for r in ["rbx", "r12", "r13", "r14", "r15"] {
        int_pool.push((r, true));
    }

    let mut flt_pool: Vec<(&'static str, bool)> = Vec::new();
    if is_leaf {
        for r in [
            "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ] {
            flt_pool.push((r, false));
        }
    }

    assign_slots(func, is_leaf, &weights, &int_pool, &flt_pool)
}

/// Computes a register allocation plan for x86_64 Windows (Microsoft x64 ABI).
/// - Non-leaf functions allocate hot integer locals into callee-saved `rbx, rsi, rdi, r12..r15`.
/// - Leaf functions additionally use volatile int regs `r9, r8` and volatile float regs
///   `xmm2..xmm5` not occupied by positional arguments, with zero save/restore overhead.
/// - `xmm6..xmm15` are callee-saved on Windows: they are deliberately NEVER allocated, so no
///   xmm save/restore is needed and non-leaf float locals spill to the stack (like Linux).
/// - `rax, rcx, rdx, r10, r11` are codegen scratch and `xmm0/xmm1` are float scratch, so they
///   are never allocated either. Argument registers are positional: slot i uses
///   `rcx/rdx/r8/r9` (int) or `xmm0..xmm3` (float), so a register is free only when its
///   position is not consumed by ANY parameter (floats included).
pub fn plan_x86_64_win(
    func: &TFunction,
    layouts: &HashMap<String, StructLayout>,
    opt_enabled: bool,
) -> RegPlan {
    if !opt_enabled || requires_all_stack(func, layouts) {
        return RegPlan::all_stack(func.slot_types.len());
    }

    let is_leaf = is_leaf_function(func);
    let weights = compute_slot_weights(func);
    let n_params = func.params.len();

    let mut int_pool: Vec<(&'static str, bool)> = Vec::new();
    if is_leaf {
        // Scratch regs are rax, rcx, rdx, r10, r11; positional params use rcx(0), rdx(1), r8(2), r9(3)
        if n_params <= 3 {
            int_pool.push(("r9", false));
        }
        if n_params <= 2 {
            int_pool.push(("r8", false));
        }
    }
    for r in ["rbx", "rsi", "rdi", "r12", "r13", "r14", "r15"] {
        int_pool.push((r, true));
    }

    let mut flt_pool: Vec<(&'static str, bool)> = Vec::new();
    if is_leaf {
        // xmm0/xmm1 are float scratch; positional float params use xmm0..xmm3;
        // xmm4/xmm5 are volatile and never carry parameters.
        flt_pool.push(("xmm4", false));
        flt_pool.push(("xmm5", false));
        if n_params <= 3 {
            flt_pool.push(("xmm3", false));
        }
        if n_params <= 2 {
            flt_pool.push(("xmm2", false));
        }
    }

    assign_slots(func, is_leaf, &weights, &int_pool, &flt_pool)
}

fn assign_slots(
    func: &TFunction,
    is_leaf: bool,
    weights: &[u64],
    int_pool: &[(&'static str, bool)],
    flt_pool: &[(&'static str, bool)],
) -> RegPlan {
    let n = func.slot_types.len();
    let mut locations = vec![SlotLoc::Unused; n];
    let pinned_stack = collect_pinned_stack_slots(&func.body, n);

    let mut int_slots: Vec<(usize, u64)> = Vec::new();
    let mut flt_slots: Vec<(usize, u64)> = Vec::new();
    let mut spill_count = 0usize;

    for (slot, ty) in func.slot_types.iter().enumerate() {
        if pinned_stack[slot] {
            locations[slot] = SlotLoc::Stack(spill_count);
            spill_count += 1;
            continue;
        }
        let w = weights[slot];
        if w == 0 {
            continue;
        }
        if *ty == Type::Float {
            flt_slots.push((slot, w));
        } else {
            int_slots.push((slot, w));
        }
    }

    // Sort hottest slots first (stable tie-break by slot index)
    int_slots.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    flt_slots.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));

    let mut saved_int_regs = Vec::new();
    let mut saved_flt_regs = Vec::new();

    for (i, (slot, _)) in int_slots.into_iter().enumerate() {
        if let Some(&(reg, callee_saved)) = int_pool.get(i) {
            locations[slot] = SlotLoc::Reg(reg);
            if callee_saved {
                saved_int_regs.push(reg);
            }
        } else {
            locations[slot] = SlotLoc::Stack(spill_count);
            spill_count += 1;
        }
    }

    for (i, (slot, _)) in flt_slots.into_iter().enumerate() {
        if let Some(&(reg, callee_saved)) = flt_pool.get(i) {
            locations[slot] = SlotLoc::Reg(reg);
            if callee_saved {
                saved_flt_regs.push(reg);
            }
        } else {
            locations[slot] = SlotLoc::Stack(spill_count);
            spill_count += 1;
        }
    }

    RegPlan {
        is_leaf,
        locations,
        saved_int_regs,
        saved_flt_regs,
        spill_count,
    }
}

fn has_state_machine(stmts: &[TStmt]) -> bool {
    stmts
        .iter()
        .any(|s| matches!(s, TStmt::StateMachine { .. }))
}

/// Returns true iff `func` performs ZERO calls (including allocations, print, free, strcmp, traps).
pub fn is_leaf_function(func: &TFunction) -> bool {
    stmts_are_leaf(&func.body)
}

fn stmts_are_leaf(stmts: &[TStmt]) -> bool {
    for s in stmts {
        if !stmt_is_leaf(s) {
            return false;
        }
    }
    true
}

pub(crate) fn stmt_is_leaf(stmt: &TStmt) -> bool {
    match stmt {
        TStmt::StoreLocal { value, .. } => expr_is_leaf(value),
        TStmt::StoreIndex {
            base,
            index,
            is_slice,
            check_bounds,
            value,
            ..
        } => {
            if *is_slice && *check_bounds {
                return false;
            }
            expr_is_leaf(base) && expr_is_leaf(index) && expr_is_leaf(value)
        }
        TStmt::StoreField { base, value, .. } => expr_is_leaf(base) && expr_is_leaf(value),
        TStmt::Expr(e) => expr_is_leaf(e),
        TStmt::Prove {
            emit_runtime_check, ..
        } => !*emit_runtime_check,
        TStmt::Assert { .. } | TStmt::StateMachine { .. } => false,
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_is_leaf(cond)
                && stmts_are_leaf(then_body)
                && else_body.as_deref().map_or(true, stmts_are_leaf)
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            if invariants.iter().any(|inv| inv.runtime_check) {
                return false;
            }
            expr_is_leaf(cond) && stmts_are_leaf(body)
        }
        TStmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if invariants.iter().any(|inv| inv.runtime_check) {
                return false;
            }
            init.as_deref().map_or(true, stmt_is_leaf)
                && cond.as_ref().map_or(true, expr_is_leaf)
                && step.as_deref().map_or(true, stmt_is_leaf)
                && stmts_are_leaf(body)
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if !runtime_ensures.is_empty() {
                return false;
            }
            value.as_ref().map_or(true, expr_is_leaf)
        }
        TStmt::Block(inner) => stmts_are_leaf(inner),
        TStmt::Break | TStmt::Continue => true,
        TStmt::Defer { .. }
        | TStmt::Arena { .. }
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => false,
    }
}

pub fn expr_is_leaf(expr: &TExpr) -> bool {
    match &expr.kind {
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::FuncRef { .. } => true,
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i } => expr_is_leaf(i),
        TExprKind::Binary {
            op,
            lhs,
            rhs,
            check_div_zero,
        } => {
            if *check_div_zero && matches!(op, BinOp::Div | BinOp::Mod) {
                return false;
            }
            if lhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
                return false;
            }
            expr_is_leaf(lhs) && expr_is_leaf(rhs)
        }
        TExprKind::IndexLoad {
            base,
            index,
            is_slice,
            check_bounds,
            ..
        } => {
            if *is_slice && *check_bounds {
                return false;
            }
            expr_is_leaf(base) && expr_is_leaf(index)
        }
        TExprKind::EncryptedStr { .. }
        | TExprKind::Call { .. }
        | TExprKind::BuiltinPrint { .. }
        | TExprKind::BuiltinFree { .. }
        | TExprKind::StrLen { .. }
        | TExprKind::StrBuild { .. }
        | TExprKind::NewArray { .. }
        | TExprKind::MakeSlice { .. }
        | TExprKind::ArrayLit { .. }
        | TExprKind::NewStruct { .. }
        | TExprKind::CallIndirect { .. }
        | TExprKind::Move { .. } => false,
    }
}

fn compute_slot_weights(func: &TFunction) -> Vec<u64> {
    let mut weights = vec![0u64; func.slot_types.len()];
    weight_stmts(&func.body, 0, &mut weights);
    if let Some(rs) = func.result_slot {
        if rs < weights.len() && has_runtime_ensures(&func.body) {
            weights[rs] = weights[rs].saturating_add(1);
        }
    }
    weights
}

fn has_runtime_ensures(stmts: &[TStmt]) -> bool {
    stmts.iter().any(|s| match s {
        TStmt::Return {
            runtime_ensures, ..
        } => !runtime_ensures.is_empty(),
        TStmt::If {
            then_body,
            else_body,
            ..
        } => has_runtime_ensures(then_body) || else_body.as_deref().is_some_and(has_runtime_ensures),
        TStmt::While { body, .. } | TStmt::For { body, .. } | TStmt::Block(body) => {
            has_runtime_ensures(body)
        }
        _ => false,
    })
}

fn weight_stmts(stmts: &[TStmt], depth: u32, weights: &mut [u64]) {
    for s in stmts {
        weight_stmt(s, depth, weights);
    }
}

fn bump(weights: &mut [u64], slot: usize, depth: u32) {
    if slot < weights.len() {
        let w = 10u64.saturating_pow(depth.min(6));
        weights[slot] = weights[slot].saturating_add(w);
    }
}

fn weight_stmt(stmt: &TStmt, depth: u32, weights: &mut [u64]) {
    match stmt {
        TStmt::StoreLocal { slot, value, .. } => {
            bump(weights, *slot, depth);
            weight_expr(value, depth, weights);
        }
        TStmt::StoreIndex {
            base, index, value, ..
        } => {
            weight_expr(base, depth, weights);
            weight_expr(index, depth, weights);
            weight_expr(value, depth, weights);
        }
        TStmt::StoreField { base, value, .. } => {
            weight_expr(base, depth, weights);
            weight_expr(value, depth, weights);
        }
        TStmt::Expr(e) => weight_expr(e, depth, weights),
        TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => {
            weight_expr(cond, depth, weights);
        }
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            weight_expr(cond, depth, weights);
            weight_stmts(then_body, depth, weights);
            if let Some(eb) = else_body {
                weight_stmts(eb, depth, weights);
            }
        }
        TStmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            let d = depth + 1;
            weight_expr(cond, d, weights);
            for inv in invariants {
                if inv.runtime_check {
                    weight_expr(&inv.expr, d, weights);
                }
            }
            weight_stmts(body, d, weights);
        }
        TStmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if let Some(i) = init {
                weight_stmt(i, depth, weights);
            }
            let d = depth + 1;
            if let Some(c) = cond {
                weight_expr(c, d, weights);
            }
            for inv in invariants {
                if inv.runtime_check {
                    weight_expr(&inv.expr, d, weights);
                }
            }
            weight_stmts(body, d, weights);
            if let Some(s) = step {
                weight_stmt(s, d, weights);
            }
        }
        TStmt::Return {
            value,
            runtime_ensures,
            ..
        } => {
            if let Some(v) = value {
                weight_expr(v, depth, weights);
            }
            for ens in runtime_ensures {
                weight_expr(&ens.expr, depth, weights);
            }
        }
        TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
            weight_stmts(inner, depth, weights)
        }
        TStmt::Defer { stmt: inner, .. } => weight_stmt(inner, depth, weights),
        TStmt::DropPtr { slot, .. } | TStmt::DropSlice { slot, .. } => {
            bump(weights, *slot, depth);
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            bump(weights, *arena_slot, depth);
        }
        TStmt::Break | TStmt::Continue | TStmt::StateMachine { .. } => {}
    }
}

fn weight_expr(expr: &TExpr, depth: u32, weights: &mut [u64]) {
    match &expr.kind {
        TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => bump(weights, *slot, depth),
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i }
        | TExprKind::StrLen { expr: i }
        | TExprKind::NewArray { len: i, .. }
        | TExprKind::MakeSlice { len: i, .. }
        | TExprKind::BuiltinFree { ptr_expr: i, .. } => weight_expr(i, depth, weights),
        TExprKind::Binary { lhs, rhs, .. } | TExprKind::IndexLoad { base: lhs, index: rhs, .. } => {
            weight_expr(lhs, depth, weights);
            weight_expr(rhs, depth, weights);
        }
        TExprKind::Call {
            args,
            runtime_requires,
            ..
        } => {
            for a in args {
                weight_expr(a, depth, weights);
            }
            for (r, _) in runtime_requires {
                weight_expr(r, depth, weights);
            }
        }
        TExprKind::CallIndirect { callee, args } => {
            weight_expr(callee, depth, weights);
            for a in args {
                weight_expr(a, depth, weights);
            }
        }
        TExprKind::FuncRef { .. } => {}
        TExprKind::BuiltinPrint { args, .. }
        | TExprKind::ArrayLit { elems: args, .. }
        | TExprKind::StrBuild { parts: args, .. } => {
            for a in args {
                weight_expr(a, depth, weights);
            }
        }
        TExprKind::NewStruct { field_inits, .. } => {
            for (_, _, e) in field_inits {
                weight_expr(e, depth, weights);
            }
        }
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit => {}
    }
}

fn collect_pinned_stack_slots(stmts: &[TStmt], slot_count: usize) -> Vec<bool> {
    let mut pinned = vec![false; slot_count];
    pin_stmts(stmts, &mut pinned);
    pinned
}

fn pin_stmts(stmts: &[TStmt], pinned: &mut [bool]) {
    for s in stmts {
        pin_stmt(s, pinned);
    }
}

fn pin_stmt(stmt: &TStmt, pinned: &mut [bool]) {
    match stmt {
        TStmt::Arena {
            arena_slot, body, ..
        } => {
            if *arena_slot < pinned.len() {
                pinned[*arena_slot] = true;
            }
            pin_stmts(body, pinned);
        }
        TStmt::ArenaDestroy { arena_slot, .. } => {
            if *arena_slot < pinned.len() {
                pinned[*arena_slot] = true;
            }
        }
        TStmt::StoreLocal { value, .. } | TStmt::Expr(value) => pin_expr(value, pinned),
        TStmt::StoreIndex {
            base, index, value, ..
        } => {
            pin_expr(base, pinned);
            pin_expr(index, pinned);
            pin_expr(value, pinned);
        }
        TStmt::StoreField { base, value, .. } => {
            pin_expr(base, pinned);
            pin_expr(value, pinned);
        }
        TStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            pin_expr(cond, pinned);
            pin_stmts(then_body, pinned);
            if let Some(eb) = else_body {
                pin_stmts(eb, pinned);
            }
        }
        TStmt::While { cond, body, .. } => {
            pin_expr(cond, pinned);
            pin_stmts(body, pinned);
        }
        TStmt::For {
            init,
            cond,
            step,
            body,
            ..
        } => {
            if let Some(i) = init {
                pin_stmt(i, pinned);
            }
            if let Some(c) = cond {
                pin_expr(c, pinned);
            }
            if let Some(s) = step {
                pin_stmt(s, pinned);
            }
            pin_stmts(body, pinned);
        }
        TStmt::Return { value, .. } => {
            if let Some(v) = value {
                pin_expr(v, pinned);
            }
        }
        TStmt::Block(inner) => pin_stmts(inner, pinned),
        TStmt::Defer { stmt: inner, .. } => pin_stmt(inner, pinned),
        _ => {}
    }
}

fn pin_expr(expr: &TExpr, pinned: &mut [bool]) {
    match &expr.kind {
        TExprKind::NewArray {
            len, arena_slot, ..
        }
        | TExprKind::MakeSlice {
            len, arena_slot, ..
        } => {
            if let Some(s) = arena_slot {
                if *s < pinned.len() {
                    pinned[*s] = true;
                }
            }
            pin_expr(len, pinned);
        }
        TExprKind::ArrayLit {
            elems, arena_slot, ..
        }
        | TExprKind::StrBuild {
            parts: elems,
            arena_slot,
        } => {
            if let Some(s) = arena_slot {
                if *s < pinned.len() {
                    pinned[*s] = true;
                }
            }
            for e in elems {
                pin_expr(e, pinned);
            }
        }
        TExprKind::NewStruct {
            field_inits,
            arena_slot,
            ..
        } => {
            if let Some(s) = arena_slot {
                if *s < pinned.len() {
                    pinned[*s] = true;
                }
            }
            for (_, _, e) in field_inits {
                pin_expr(e, pinned);
            }
        }
        TExprKind::Unary { expr: i, .. }
        | TExprKind::Cast { expr: i, .. }
        | TExprKind::FieldLoad { base: i, .. }
        | TExprKind::SliceLen { slice: i }
        | TExprKind::SlicePtr { slice: i }
        | TExprKind::StrLen { expr: i }
        | TExprKind::BuiltinFree { ptr_expr: i, .. } => pin_expr(i, pinned),
        TExprKind::Binary { lhs, rhs, .. } | TExprKind::IndexLoad { base: lhs, index: rhs, .. } => {
            pin_expr(lhs, pinned);
            pin_expr(rhs, pinned);
        }
        TExprKind::Call { args, .. } | TExprKind::BuiltinPrint { args, .. } => {
            for a in args {
                pin_expr(a, pinned);
            }
        }
        _ => {}
    }
}
