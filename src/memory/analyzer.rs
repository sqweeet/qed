use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::state::{merge_slot_states, DropKind, ExprOrigin, ScopeCleanup, ScopeFrame, SlotState};
use super::summary::FnMemSummary;
use super::MemoryConfig;

pub(super) fn analyze_function(
    func: &mut TFunction,
    summaries: &HashMap<String, FnMemSummary>,
    layouts: &HashMap<String, StructLayout>,
    cfg: &MemoryConfig,
    helpers: &mut Vec<TFunction>,
) -> Result<(), CompileError> {
    let mut analyzer = FnMemAnalyzer::new(func, summaries, layouts, *cfg, helpers);
    let body = std::mem::take(&mut func.body);
    let mut lowered = analyzer.lower_block_stmts(body, false, false, None)?;

    // Flush root-scope cleanups for functions whose body can fall off the end (void functions / tests)
    if !ends_with_terminator(&lowered) {
        let root_cleanups = analyzer.emit_scope_cleanups(0)?;
        lowered.extend(root_cleanups);
    }

    func.body = lowered;
    func.slot_names = analyzer.slot_names;
    func.slot_types = analyzer.slot_types;
    Ok(())
}

struct FnMemAnalyzer<'a> {
    file: String,
    source: String,
    slot_names: Vec<String>,
    slot_types: Vec<Type>,
    slot_states: Vec<SlotState>,
    slot_decl_depth: Vec<Option<usize>>,
    slot_registered_drop: Vec<bool>,
    scopes: Vec<ScopeFrame>,
    summaries: &'a HashMap<String, FnMemSummary>,
    layouts: &'a HashMap<String, StructLayout>,
    cfg: MemoryConfig,
    helpers: &'a mut Vec<TFunction>,
    active_iter_sources: Vec<usize>,
    moved_enum_slots: std::collections::HashSet<usize>,
}

impl<'a> FnMemAnalyzer<'a> {
    fn new(
        func: &TFunction,
        summaries: &'a HashMap<String, FnMemSummary>,
        layouts: &'a HashMap<String, StructLayout>,
        cfg: MemoryConfig,
        helpers: &'a mut Vec<TFunction>,
    ) -> Self {
        let n = func.slot_types.len();
        let mut slot_states = vec![SlotState::Unowned; n];
        let mut slot_decl_depth = vec![None; n];
        let mut slot_registered_drop = vec![false; n];
        let mut root_scope = ScopeFrame::new(false, None);

        for (idx, (_, slot, ty)) in func.params.iter().enumerate() {
            slot_decl_depth[*slot] = Some(0);
            let is_owned = func.param_owned.get(idx).copied().unwrap_or(false);
            if is_owned {
                if let Some(drop) = DropKind::from_type(ty, layouts) {
                    slot_states[*slot] = SlotState::Owned { drop };
                    slot_registered_drop[*slot] = true;
                    root_scope.cleanups.push(ScopeCleanup::DropSlot(*slot));
                }
            }
        }

        Self {
            file: func.file.clone(),
            source: func.source.clone(),
            slot_names: func.slot_names.clone(),
            slot_types: func.slot_types.clone(),
            slot_states,
            slot_decl_depth,
            slot_registered_drop,
            scopes: vec![root_scope],
            summaries,
            layouts,
            cfg,
            helpers,
            active_iter_sources: Vec::new(),
            moved_enum_slots: std::collections::HashSet::new(),
        }
    }

    fn is_active_iter_source(&self, slot: usize) -> bool {
        let root = self.root_owner_of(slot);
        self.active_iter_sources
            .iter()
            .any(|a| self.root_owner_of(*a) == root)
    }

    fn iter_source_slot_in_expr(&self, expr: &TExpr) -> Option<usize> {
        match &expr.kind {
            TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } => {
                if self.is_active_iter_source(*s) {
                    Some(*s)
                } else {
                    None
                }
            }
            TExprKind::Cast { expr: inner, .. }
            | TExprKind::Unary { expr: inner, .. }
            | TExprKind::SliceLen { slice: inner }
            | TExprKind::SlicePtr { slice: inner }
            | TExprKind::StrLen { expr: inner }
            | TExprKind::FieldLoad { base: inner, .. } => self.iter_source_slot_in_expr(inner),
            TExprKind::IndexLoad { base, index, .. } => self
                .iter_source_slot_in_expr(base)
                .or_else(|| self.iter_source_slot_in_expr(index)),
            TExprKind::Binary { lhs, rhs, .. } => self
                .iter_source_slot_in_expr(lhs)
                .or_else(|| self.iter_source_slot_in_expr(rhs)),
            _ => None,
        }
    }

    fn iter_mutation_error(&self, span: Span, slot: usize, action: &str) -> CompileError {
        let root = self.root_owner_of(slot);
        self.err(
            "E0410",
            span,
            format!(
                "cannot {} '{}' while iterating over it",
                action, self.slot_names[root]
            ),
        )
        .with_hint("finish the `for ... in` loop before mutating, moving, or freeing the container")
    }

    fn err(&self, code: &'static str, span: Span, msg: impl Into<String>) -> CompileError {
        CompileError::with_span(code, &self.file, &self.source, span, msg)
    }

    fn alloc_temp_slot(&mut self, name: &str, ty: Type) -> usize {
        let slot = self.slot_types.len();
        self.slot_names.push(name.to_string());
        self.slot_types.push(ty);
        self.slot_states.push(SlotState::Unowned);
        self.slot_decl_depth.push(Some(self.current_depth()));
        self.slot_registered_drop.push(false);
        slot
    }

    fn current_depth(&self) -> usize {
        self.scopes.len() - 1
    }

    fn active_arena(&self) -> Option<(usize, usize)> {
        for (depth, frame) in self.scopes.iter().enumerate().rev() {
            if let Some(a_slot) = frame.arena_slot {
                return Some((a_slot, depth));
            }
        }
        None
    }

    fn register_drop_in_decl_scope(&mut self, slot: usize) {
        if self.slot_registered_drop[slot] {
            return;
        }
        let depth = self.slot_decl_depth[slot].unwrap_or_else(|| self.current_depth());
        self.slot_registered_drop[slot] = true;
        self.scopes[depth]
            .cleanups
            .push(ScopeCleanup::DropSlot(slot));
    }

    fn lower_block_stmts(
        &mut self,
        stmts: Vec<TStmt>,
        push_scope: bool,
        is_loop_body: bool,
        arena_slot: Option<usize>,
    ) -> Result<Vec<TStmt>, CompileError> {
        if push_scope {
            self.scopes.push(ScopeFrame::new(is_loop_body, arena_slot));
        }
        let depth = self.current_depth();

        let mut out = Vec::new();
        if let Some(a_slot) = arena_slot {
            out.push(TStmt::StoreLocal {
                slot: a_slot,
                value: TExpr {
                    kind: TExprKind::NullLit,
                    ty: Type::Ptr,
                    span: Span::dummy(),
                },
                span: Span::dummy(),
            });
            self.scopes[depth]
                .cleanups
                .push(ScopeCleanup::DestroyArena(a_slot));
        }

        let mut terminated = false;
        for stmt in stmts {
            let mut emitted = self.lower_stmt(stmt)?;
            let is_term = ends_with_terminator(&emitted);
            out.append(&mut emitted);
            if is_term {
                terminated = true;
                break;
            }
        }

        if push_scope {
            if !terminated {
                let cleanups = self.emit_scope_cleanups(depth)?;
                out.extend(cleanups);
            }
            // Invalidate any surviving aliases that borrowed from owners declared in this exited scope
            let popped_depth = depth;
            for i in 0..self.slot_states.len() {
                // A borrow held by a variable of this scope ends with it.
                if self.slot_decl_depth[i] == Some(popped_depth)
                    && matches!(self.slot_states[i], SlotState::BorrowedFrom { .. } | SlotState::BorrowedElem { .. })
                {
                    self.slot_states[i] = SlotState::Unowned;
                }
                let owner_opt = match self.slot_states[i] {
                    SlotState::BorrowedFrom { owner } | SlotState::BorrowedElem { owner } => {
                        Some(owner)
                    }
                    _ => None,
                };
                if let Some(owner) = owner_opt {
                    if self.slot_decl_depth.get(owner).copied().flatten() == Some(popped_depth) {
                        self.slot_states[i] = SlotState::Freed {
                            span: Span::dummy(),
                        };
                    }
                }
            }
            self.scopes.pop();
        }
        Ok(out)
    }

    fn lower_stmt(&mut self, stmt: TStmt) -> Result<Vec<TStmt>, CompileError> {
        match stmt {
            TStmt::Defer { stmt: deferred, .. } => {
                let d = self.current_depth();
                self.scopes[d]
                    .cleanups
                    .push(ScopeCleanup::DeferStmt(*deferred));
                Ok(Vec::new())
            }
            TStmt::Arena {
                arena_slot, body, ..
            } => {
                let lowered = self.lower_block_stmts(body, true, false, Some(arena_slot))?;
                Ok(vec![TStmt::Block(lowered)])
            }
            TStmt::Block(inner) => {
                let lowered = self.lower_block_stmts(inner, true, false, None)?;
                Ok(vec![TStmt::Block(lowered)])
            }
            TStmt::StoreLocal { slot, value, span } => self.lower_store_local(slot, value, span),
            TStmt::StoreIndex {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
                value,
                span,
            } => {
                let mut pre = Vec::new();
                if let Some(slot) = self.iter_source_slot_in_expr(&base) {
                    return Err(self.iter_mutation_error(span, slot, "mutate"));
                }
                let base_local = match base.kind {
                    TExprKind::LoadLocal(s) => Some(s),
                    _ => None,
                };
                let val_local = extract_returned_local_slot(&value);
                let (tbase, base_origin) = self.lower_expr(base, &mut pre)?;
                let (tidx, _) = self.lower_expr(index, &mut pre)?;
                let (mut tval, val_origin) = self.lower_expr(value, &mut pre)?;
                self.check_store_arena_escape(&base_origin, &val_origin, span)?;

                // Storing an owned local variable into an array/slice of pointers transfers ownership
                let mut moved_val = false;
                if let Some(vs) = val_local {
                    if matches!(
                        self.slot_states[vs],
                        SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
                    ) {
                        let (ms, _) = self.consume_slot(vs, span, &mut pre);
                        replace_inner_local_slot(&mut tval, ms);
                        moved_val = true;
                    }
                }
                if !moved_val {
                    self.check_store_borrow_escape(base_local, &base_origin, &val_origin, false, span)?;
                }

                pre.push(TStmt::StoreIndex {
                    base: tbase,
                    index: tidx,
                    elem_ty,
                    is_slice,
                    check_bounds,
                    value: tval,
                    span,
                });
                Ok(pre)
            }
            TStmt::StoreField {
                base,
                offset,
                field_ty,
                value,
                span,
            } => {
                if let Some(slot) = extract_returned_local_slot(&base) {
                    if self.is_active_iter_source(slot) {
                        return Err(self.iter_mutation_error(span, slot, "mutate"));
                    }
                }
                self.lower_store_field(base, offset, field_ty, value, span)
            }
            TStmt::Expr(e) => {
                let mut pre = Vec::new();
                let (te, _) = self.lower_expr(e, &mut pre)?;
                pre.push(TStmt::Expr(te));
                Ok(pre)
            }
            TStmt::Prove {
                cond,
                raw_text,
                message,
                runtime_failure,
                span,
                emit_runtime_check,
            } => {
                let mut pre = Vec::new();
                let (tc, _) = self.lower_expr(cond, &mut pre)?;
                pre.push(TStmt::Prove {
                    cond: tc,
                    raw_text,
                    message,
                    runtime_failure,
                    span,
                    emit_runtime_check,
                });
                Ok(pre)
            }
            TStmt::Assert {
                cond,
                message,
                location,
                span,
            } => {
                let mut pre = Vec::new();
                let (tc, _) = self.lower_expr(cond, &mut pre)?;
                pre.push(TStmt::Assert {
                    cond: tc,
                    message,
                    location,
                    span,
                });
                Ok(pre)
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => self.lower_if(cond, then_body, else_body, span),
            TStmt::While {
                cond,
                invariants,
                body,
                span,
            } => {
                let mut pre = Vec::new();
                let (tc, _) = self.lower_expr(cond, &mut pre)?;
                let saved = self.slot_states.clone();
                let lowered_body = self.lower_block_stmts(body, true, true, None)?;
                self.merge_loop_states(&saved);
                pre.push(TStmt::While {
                    cond: tc,
                    invariants,
                    body: lowered_body,
                    span,
                });
                Ok(pre)
            }
            TStmt::For {
                init,
                cond,
                step,
                invariants,
                body,
                span,
                iter_source,
            } => {
                self.scopes.push(ScopeFrame::new(false, None));
                let for_scope_depth = self.current_depth();
                let source_root = iter_source.map(|s| self.root_owner_of(s));
                if let Some(root) = source_root {
                    self.active_iter_sources.push(root);
                }

                let mut pre = Vec::new();
                let lowered_init = match init {
                    Some(init_stmt) => {
                        let mut v = self.lower_stmt(*init_stmt)?;
                        if v.len() == 1 {
                            Some(Box::new(v.pop().unwrap()))
                        } else {
                            Some(Box::new(TStmt::Block(v)))
                        }
                    }
                    None => None,
                };
                let lowered_cond = match cond {
                    Some(c) => {
                        let (tc, _) = self.lower_expr(c, &mut pre)?;
                        Some(tc)
                    }
                    None => None,
                };
                let saved = self.slot_states.clone();
                let lowered_body = self.lower_block_stmts(body, true, true, None)?;
                let lowered_step = match step {
                    Some(step_stmt) => {
                        let mut v = self.lower_stmt(*step_stmt)?;
                        if v.len() == 1 {
                            Some(Box::new(v.pop().unwrap()))
                        } else {
                            Some(Box::new(TStmt::Block(v)))
                        }
                    }
                    None => None,
                };
                if source_root.is_some() {
                    self.active_iter_sources.pop();
                }
                self.merge_loop_states(&saved);

                pre.push(TStmt::For {
                    init: lowered_init,
                    cond: lowered_cond,
                    step: lowered_step,
                    invariants,
                    body: lowered_body,
                    span,
                    iter_source,
                });
                let for_cleanups = self.emit_scope_cleanups(for_scope_depth)?;
                pre.extend(for_cleanups);
                self.scopes.pop();
                Ok(pre)
            }
            TStmt::Return {
                value,
                span,
                runtime_ensures,
            } => self.lower_return(value, span, runtime_ensures),
            TStmt::Break => {
                let mut out = self.emit_loop_exit_cleanups()?;
                out.push(TStmt::Break);
                Ok(out)
            }
            TStmt::Continue => {
                let mut out = self.emit_loop_exit_cleanups()?;
                out.push(TStmt::Continue);
                Ok(out)
            }
            other => Ok(vec![other]),
        }
    }

    fn lower_store_local(
        &mut self,
        slot: usize,
        value: TExpr,
        span: Span,
    ) -> Result<Vec<TStmt>, CompileError> {
        let is_first_decl = self.slot_decl_depth[slot].is_none();
        if !is_first_decl && self.is_active_iter_source(slot) {
            return Err(self.iter_mutation_error(span, slot, "reassign"));
        }
        if is_first_decl {
            self.slot_decl_depth[slot] = Some(self.current_depth());
        }
        let target_decl_depth = self.slot_decl_depth[slot].unwrap();

        let mut out = Vec::new();
        // Match move/borrow analysis for data-enum payload extraction.
        let mut moved_from_enum = false;
        let mut moved_enum_source: Option<usize> = None;
        let mut borrow_from_enum: Option<usize> = None;
        let mut binding_owned_drop: Option<DropKind> = None;
        if let TExprKind::FieldLoad { base, offset: 8, field_ty } = &value.kind {
            if let TExprKind::LoadLocal(owner_slot) = &base.kind {
                if base.ty.is_data_enum_with(self.layouts)
                    && DropKind::from_type(field_ty, self.layouts).is_some()
                {
                    if self.moved_enum_slots.contains(owner_slot) {
                        moved_from_enum = true;
                        moved_enum_source = Some(*owner_slot);
                        binding_owned_drop = DropKind::from_type(field_ty, self.layouts);
                    } else {
                        borrow_from_enum = Some(self.root_owner_of(*owner_slot));
                    }
                }
            }
        }
        let mut enum_move_src: Option<usize> = None;
        if let TExprKind::Move { slot: src } = &value.kind {
            if matches!(
                self.slot_states.get(*src),
                Some(SlotState::Owned { drop: DropKind::DataEnum { .. } })
            ) {
                enum_move_src = Some(*src);
            }
        }
        let (tval, origin) = self.lower_expr(value, &mut out)?;

        // Arena escape check: cannot assign an arena-allocated value into an outer variable!
        if let ExprOrigin::Arena(arena_depth) = origin {
            if target_decl_depth < arena_depth {
                return Err(self
                    .err(
                        "E0408",
                        span,
                        format!(
                            "arena-allocated value cannot escape into outer variable '{}'",
                            self.slot_names[slot]
                        ),
                    )
                    .with_hint("keep arena pointers inside the `arena` block or allocate on the heap outside"));
            }
        }

        // Borrow escape check: cannot store a borrow of an inner-scope owned variable into an outer variable!
        if let ExprOrigin::BorrowedFrom(owner) | ExprOrigin::BorrowedElem(owner) = origin {
            let owner_depth = self.slot_decl_depth.get(owner).copied().flatten().unwrap_or(0);
            if target_decl_depth < owner_depth {
                return Err(self
                    .err(
                        "E0406",
                        span,
                        format!(
                            "borrowed value '{}' does not live long enough to be stored in outer variable '{}'",
                            self.slot_names[owner], self.slot_names[slot]
                        ),
                    )
                    .with_hint(format!(
                        "transfer ownership out of the inner block with `{} = move {};`",
                        self.slot_names[slot], self.slot_names[owner]
                    )));
            }
        }

        // If reassigning a slot that currently owns a heap allocation, drop the old value first
        // and invalidate any aliases that borrowed from the old allocation!
        let old_state = self.slot_states[slot].clone();
        let needs_old_drop = matches!(old_state, SlotState::Owned { .. } | SlotState::MaybeOwned { .. });
        if !is_first_decl && needs_old_drop {
            for i in 0..self.slot_states.len() {
                if i != slot
                    && matches!(
                        self.slot_states[i],
                        SlotState::BorrowedFrom { owner } | SlotState::BorrowedElem { owner }
                            if owner == slot
                    )
                {
                    self.slot_states[i] = SlotState::Freed { span };
                }
            }
            let tmp = self.alloc_temp_slot("__reassign_tmp", tval.ty.clone());
            out.push(TStmt::StoreLocal {
                slot: tmp,
                value: tval,
                span,
            });
            out.extend(self.build_drop_for_slot(slot, &old_state));
            out.push(TStmt::StoreLocal {
                slot,
                value: TExpr {
                    kind: TExprKind::LoadLocal(tmp),
                    ty: self.slot_types[slot].clone(),
                    span,
                },
                span,
            });
        } else {
            out.push(TStmt::StoreLocal {
                slot,
                value: tval,
                span,
            });
        }

        // Update destination slot ownership state
        if moved_from_enum {
            if let Some(drop) = binding_owned_drop {
                self.slot_states[slot] = SlotState::Owned { drop };
                self.register_drop_in_decl_scope(slot);
            } else {
                self.slot_states[slot] = SlotState::Unowned;
            }
            if let Some(owner_slot) = moved_enum_source {
                // Clear the tag so dropping the moved-from enum never frees the payload again.
                let owner_ty = self.slot_types[owner_slot].clone();
                out.push(TStmt::StoreField {
                    base: TExpr {
                        kind: TExprKind::LoadLocal(owner_slot),
                        ty: owner_ty,
                        span,
                    },
                    offset: 0,
                    field_ty: Type::Int,
                    value: TExpr {
                        kind: TExprKind::IntLit(-1),
                        ty: Type::Int,
                        span,
                    },
                    span,
                });
            }
        } else if let Some(owner) = borrow_from_enum {
            self.slot_states[slot] = SlotState::BorrowedElem { owner };
        } else {
            match origin {
                ExprOrigin::Owned(drop) => {
                    self.slot_states[slot] = SlotState::Owned { drop };
                    self.register_drop_in_decl_scope(slot);
                }
                ExprOrigin::BorrowedFrom(owner) => {
                    self.slot_states[slot] = SlotState::BorrowedFrom { owner };
                }
                ExprOrigin::BorrowedElem(owner) => {
                    self.slot_states[slot] = SlotState::BorrowedElem { owner };
                }
                ExprOrigin::Arena(scope_depth) => {
                    self.slot_states[slot] = SlotState::Arena { scope_depth };
                }
                ExprOrigin::Unowned => {
                    self.slot_states[slot] = SlotState::Unowned;
                }
            }
        }
        if let Some(_src) = enum_move_src {
            if matches!(
                self.slot_states.get(slot),
                Some(SlotState::Owned { drop: DropKind::DataEnum { .. } })
            ) {
                self.moved_enum_slots.insert(slot);
            }
        }

        Ok(out)
    }

    fn lower_if(
        &mut self,
        cond: TExpr,
        then_body: Vec<TStmt>,
        else_body: Option<Vec<TStmt>>,
        span: Span,
    ) -> Result<Vec<TStmt>, CompileError> {
        let mut pre = Vec::new();
        let (tcond, _) = self.lower_expr(cond, &mut pre)?;

        let before = self.slot_states.clone();
        let lowered_then = self.lower_block_stmts(then_body, true, false, None)?;
        let then_term = ends_with_terminator(&lowered_then);
        let after_then = self.slot_states.clone();

        self.slot_states = before.clone();
        let (lowered_else, else_term, after_else) = match else_body {
            Some(eb) => {
                let le = self.lower_block_stmts(eb, true, false, None)?;
                let term = ends_with_terminator(&le);
                let st = self.slot_states.clone();
                (Some(le), term, st)
            }
            None => (None, false, before),
        };

        // Ensure vector lengths match (temp slots may have been added during branches)
        let max_slots = self.slot_types.len();
        let mut merged = vec![SlotState::Unowned; max_slots];
        for i in 0..max_slots {
            let st_t = after_then.get(i).unwrap_or(&SlotState::Unowned);
            let st_e = after_else.get(i).unwrap_or(&SlotState::Unowned);
            let m = match (then_term, else_term) {
                (true, false) => st_e.clone(),
                (false, true) => st_t.clone(),
                _ => merge_slot_states(st_t, st_e),
            };
            // Never mix heap-owned `str` with static `.rodata` `Unowned` into `MaybeOwned`
            // (freeing a `.rodata` literal would crash).
            merged[i] = if self.slot_types.get(i) == Some(&Type::Str)
                && matches!(m, SlotState::MaybeOwned { .. })
                && (matches!(st_t, SlotState::Unowned) || matches!(st_e, SlotState::Unowned))
            {
                SlotState::Unowned
            } else {
                m
            };
        }
        self.slot_states = merged;

        pre.push(TStmt::If {
            cond: tcond,
            then_body: lowered_then,
            else_body: lowered_else,
            span,
        });
        Ok(pre)
    }

    fn lower_return(
        &mut self,
        value: Option<TExpr>,
        span: Span,
        runtime_ensures: Vec<crate::sema::ir::TContract>,
    ) -> Result<Vec<TStmt>, CompileError> {
        let mut out = Vec::new();
        let mut returned_val = None;

        if let Some(expr) = value {
            // Check if returning a local directly (or via cast like `buf as str`): move ownership out!
            let moved_slot = extract_returned_local_slot(&expr);
            let (texpr, origin) = self.lower_expr(expr, &mut out)?;

            if let ExprOrigin::Arena(_) = origin {
                return Err(self
                    .err(
                        "E0408",
                        span,
                        "cannot return a value allocated inside an `arena` block",
                    )
                    .with_hint("arena memory is freed when the `arena` block exits; allocate outside the arena to return it"));
            }

            let mut moved_owner = None;
            if let Some(mslot) = moved_slot {
                if matches!(
                    self.slot_states[mslot],
                    SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
                ) {
                    self.slot_states[mslot] = SlotState::Moved { span };
                    moved_owner = Some(mslot);
                }
            }
            if let ExprOrigin::BorrowedFrom(owner) | ExprOrigin::BorrowedElem(owner) = origin {
                if moved_owner != Some(owner) {
                    return Err(self
                        .err(
                            "E0406",
                            span,
                            format!(
                                "cannot return borrowed reference to local variable '{}' (freed on function exit)",
                                self.slot_names[owner]
                            ),
                        )
                        .with_hint(format!(
                            "return '{}' directly or transfer ownership with `move {}`",
                            self.slot_names[owner], self.slot_names[owner]
                        )));
                }
            }
            returned_val = Some(texpr);
        }

        // Collect cleanups across ALL active scopes (innermost -> outermost, LIFO)
        let cleanups = self.emit_all_scopes_cleanups()?;
        if cleanups.is_empty() {
            out.push(TStmt::Return {
                value: returned_val,
                span,
                runtime_ensures,
            });
            return Ok(out);
        }

        // Preserve return value in a temporary slot BEFORE running defers / drops / arena destroys!
        let final_val = match returned_val {
            Some(v) => {
                let rty = v.ty.clone();
                let ret_tmp = self.alloc_temp_slot("__ret_val", rty.clone());
                out.push(TStmt::StoreLocal {
                    slot: ret_tmp,
                    value: v,
                    span,
                });
                Some(TExpr {
                    kind: TExprKind::LoadLocal(ret_tmp),
                    ty: rty,
                    span,
                })
            }
            None => None,
        };

        out.extend(cleanups);
        out.push(TStmt::Return {
            value: final_val,
            span,
            runtime_ensures,
        });
        Ok(out)
    }

    /// Keep the owner of a temporary alive when a call only borrows its value.
    fn borrow_argument(
        &mut self,
        value: TExpr,
        origin: &ExprOrigin,
        pre: &mut Vec<TStmt>,
    ) -> TExpr {
        let ExprOrigin::Owned(drop) = origin else { return value };
        let ty = value.ty.clone();
        let span = value.span;
        let slot = self.alloc_temp_slot("__arg_temp", ty.clone());
        pre.push(TStmt::StoreLocal { slot, value, span });
        self.slot_states[slot] = SlotState::Owned { drop: drop.clone() };
        self.register_drop_in_decl_scope(slot);
        TExpr { kind: TExprKind::LoadLocal(slot), ty, span }
    }

    fn lower_expr(
        &mut self,
        expr: TExpr,
        pre: &mut Vec<TStmt>,
    ) -> Result<(TExpr, ExprOrigin), CompileError> {
        let span = expr.span;
        let ty = expr.ty.clone();
        match expr.kind {
            TExprKind::LoadLocal(slot) => {
                self.check_slot_usable(slot, span)?;
                let origin = match &self.slot_states[slot] {
                    SlotState::Arena { scope_depth } => ExprOrigin::Arena(*scope_depth),
                    SlotState::Owned { .. } | SlotState::MaybeOwned { .. } => {
                        ExprOrigin::BorrowedFrom(slot)
                    }
                    SlotState::BorrowedFrom { owner } => ExprOrigin::BorrowedFrom(*owner),
                    SlotState::BorrowedElem { owner } => ExprOrigin::BorrowedElem(*owner),
                    _ => ExprOrigin::Unowned,
                };
                Ok((
                    TExpr {
                        kind: TExprKind::LoadLocal(slot),
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::Move { slot } => {
                self.check_slot_usable(slot, span)?;
                if self.is_active_iter_source(slot) {
                    return Err(self.iter_mutation_error(span, slot, "move"));
                }
                let (moved_slot, origin) = self.consume_slot(slot, span, pre);
                Ok((
                    TExpr {
                        kind: TExprKind::LoadLocal(moved_slot),
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::BuiltinFree { ptr_expr, is_slice } => {
                let freed_slot = extract_returned_local_slot(&ptr_expr);
                if let Some(s) = freed_slot {
                    if self.is_active_iter_source(s) {
                        return Err(self.iter_mutation_error(span, s, "free"));
                    }
                    match &self.slot_states[s] {
                        SlotState::Freed { span: prev } => {
                            return Err(self
                                .err(
                                    "E0407",
                                    span,
                                    format!(
                                        "double free of '{}' (already freed at line {})",
                                        self.slot_names[s], prev.line
                                    ),
                                )
                                .with_hint("remove the duplicate `free(...)` call; QED also frees owned values automatically"));
                        }
                        SlotState::Moved { span: prev } => {
                            return Err(self
                                .err(
                                    "E0406",
                                    span,
                                    format!(
                                        "cannot free '{}' after its ownership was moved at line {}",
                                        self.slot_names[s], prev.line
                                    ),
                                )
                                .with_hint("ownership was already transferred; the new owner will free it"));
                        }
                        SlotState::Arena { .. } => {
                            return Err(self
                                .err(
                                    "E0407",
                                    span,
                                    format!(
                                        "cannot manually `free({})` because it was allocated inside an `arena`",
                                        self.slot_names[s]
                                    ),
                                )
                                .with_hint("arena allocations are freed automatically in bulk when the `arena` block exits"));
                        }
                        SlotState::BorrowedFrom { owner } | SlotState::BorrowedElem { owner } => {
                            let owner_name = self.slot_names[*owner].clone();
                            return Err(self
                                .err(
                                    "E0407",
                                    span,
                                    format!(
                                        "cannot `free({})` because it is a borrowed alias of owned variable '{}'",
                                        self.slot_names[s], owner_name
                                    ),
                                )
                                .with_hint(format!(
                                    "transfer ownership with `let {} = move {};` or let '{}' auto-drop at scope exit",
                                    self.slot_names[s], owner_name, owner_name
                                )));
                        }
                        _ => {}
                    }
                }
                let (tptr, ptr_origin) = self.lower_expr(*ptr_expr, pre)?;
                if matches!(ptr_origin, ExprOrigin::Arena(_)) {
                    return Err(self
                        .err("E0407", span, "cannot manually `free` a value allocated inside an `arena`")
                        .with_hint("arena memory is freed automatically when the `arena` block exits"));
                }
                if let Some(s) = freed_slot {
                    let old_state = self.slot_states[s].clone();
                    self.slot_states[s] = SlotState::Freed { span };
                    // Free owned struct fields recursively (same path as automatic
                    // drops) before releasing the owner pointer itself. Raw/slice/
                    // pointer ownership also goes through the same drop emitter.
                    if matches!(
                        old_state,
                        SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
                    ) {
                        pre.extend(self.build_drop_for_slot(s, &old_state));
                    } else {
                        pre.push(TStmt::Expr(TExpr {
                            kind: TExprKind::BuiltinFree {
                                ptr_expr: Box::new(tptr),
                                is_slice,
                            },
                            ty: Type::Void,
                            span,
                        }));
                    }
                    // Null out the slot so conditional merges and defer/auto-cleanup
                    // are null-safe and never free the owner twice.
                    pre.push(TStmt::StoreLocal {
                        slot: s,
                        value: TExpr {
                            kind: TExprKind::NullLit,
                            ty: self.slot_types[s].clone(),
                            span,
                        },
                        span,
                    });
                    // Return a harmless no-op expression (we already emitted the free + null store)
                    return Ok((
                        TExpr {
                            kind: TExprKind::IntLit(0),
                            ty: Type::Int,
                            span,
                        },
                        ExprOrigin::Unowned,
                    ));
                }
                Ok((
                    TExpr {
                        kind: TExprKind::BuiltinFree {
                            ptr_expr: Box::new(tptr),
                            is_slice,
                        },
                        ty: Type::Void,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::StrLen { expr: inner } => {
                let (ti, origin) = self.lower_expr(*inner, pre)?;
                if let ExprOrigin::Owned(drop) = origin {
                    let len = super::temporary::take_len(self.helpers, ti, drop, self.cfg);
                    return Ok((len, ExprOrigin::Unowned));
                }
                Ok((
                    TExpr {
                        kind: TExprKind::StrLen { expr: Box::new(ti) },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::StrBuild { parts, specs, .. } => {
                let mut tparts = Vec::with_capacity(parts.len());
                for p in parts {
                    let (tp, _) = self.lower_expr(p, pre)?;
                    tparts.push(tp);
                }
                let arena_info = self.active_arena();
                let origin = match arena_info {
                    Some((_, depth)) => ExprOrigin::Arena(depth),
                    None => ExprOrigin::Owned(DropKind::Ptr { zero_bytes: None }),
                };
                Ok((
                    TExpr {
                        kind: TExprKind::StrBuild {
                            parts: tparts,
                            specs,
                            arena_slot: arena_info.map(|(s, _)| s),
                        },
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::NewArray {
                elem_ty,
                len,
                check_non_neg,
                ..
            } => {
                let (tlen, _) = self.lower_expr(*len, pre)?;
                let arena_info = self.active_arena();
                let origin = match arena_info {
                    Some((_, depth)) => ExprOrigin::Arena(depth),
                    None => ExprOrigin::Owned(DropKind::Ptr { zero_bytes: None }),
                };
                Ok((
                    TExpr {
                        kind: TExprKind::NewArray {
                            elem_ty,
                            len: Box::new(tlen),
                            check_non_neg,
                            arena_slot: arena_info.map(|(s, _)| s),
                        },
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::MakeSlice {
                elem_ty,
                len,
                check_non_neg,
                ..
            } => {
                let (tlen, _) = self.lower_expr(*len, pre)?;
                let arena_info = self.active_arena();
                let elem_size = elem_ty.size_bytes_with(self.layouts);
                let origin = match arena_info {
                    Some((_, depth)) => ExprOrigin::Arena(depth),
                    None => ExprOrigin::Owned(DropKind::Slice { elem_size }),
                };
                Ok((
                    TExpr {
                        kind: TExprKind::MakeSlice {
                            elem_ty,
                            len: Box::new(tlen),
                            check_non_neg,
                            arena_slot: arena_info.map(|(s, _)| s),
                        },
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::ArrayLit { elem_ty, elems, .. } => {
                let mut telems = Vec::with_capacity(elems.len());
                for e in elems {
                    let (te, _) = self.lower_expr(e, pre)?;
                    telems.push(te);
                }
                let arena_info = self.active_arena();
                let elem_size = elem_ty.size_bytes_with(self.layouts);
                let origin = match arena_info {
                    Some((_, depth)) => ExprOrigin::Arena(depth),
                    None => ExprOrigin::Owned(DropKind::Slice { elem_size }),
                };
                Ok((
                    TExpr {
                        kind: TExprKind::ArrayLit {
                            elem_ty,
                            elems: telems,
                            arena_slot: arena_info.map(|(s, _)| s),
                        },
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::NewStruct {
                struct_key,
                size_bytes,
                field_inits,
                ..
            } => {
                let arena_info = self.active_arena();
                let mut tfields = Vec::with_capacity(field_inits.len());
                for (off, fty, fexpr) in field_inits {
                    // Placing an owned local variable (or `buf as str`) into a struct field transfers ownership!
                    let moved_local = extract_returned_local_slot(&fexpr);
                    let is_static_str = matches!(fexpr.kind, TExprKind::StrLit(_) | TExprKind::EncryptedStr { .. });
                    let (mut tf, f_origin) = self.lower_expr(fexpr, pre)?;
                    let mut moved = false;
                    if let Some(s) = moved_local {
                        if matches!(
                            self.slot_states[s],
                            SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
                        ) {
                            let (ms, _) = self.consume_slot(s, tf.span, pre);
                            replace_inner_local_slot(&mut tf, ms);
                            moved = true;
                        }
                    }
                    // Owned struct field (`own` or `T[]`) cannot hold a non-moving borrow or static string literal!
                    let field_is_owned = self
                        .layouts
                        .get(&struct_key)
                        .map(|l| l.owned_fields.iter().any(|(o, _)| *o == off))
                        .unwrap_or(false);
                    if field_is_owned && fty == Type::Str && is_static_str {
                        return Err(self
                            .err(
                                "E0406",
                                tf.span,
                                "cannot store a static string literal in an `own str` field (would free read-only memory)",
                            )
                            .with_hint(
                                "use an owned string (`f\"...\"`, `str.concat`, `str.slice`, or `buf as str`), or omit `own` on the field",
                            ));
                    }
                    if !moved && field_is_owned {
                        if let ExprOrigin::BorrowedFrom(owner) = f_origin {
                            return Err(self
                                .err(
                                    "E0406",
                                    tf.span,
                                    format!(
                                        "cannot store borrowed reference to '{}' in owned struct field",
                                        self.slot_names[owner]
                                    ),
                                )
                                .with_hint(format!(
                                    "transfer ownership with `move {}`",
                                    self.slot_names[owner]
                                )));
                        }
                    }
                    // If arena struct holds arena value, fine; if heap struct holds arena value -> escape!
                    if arena_info.is_none() {
                        if let ExprOrigin::Arena(_) = f_origin {
                            return Err(self
                                .err(
                                    "E0408",
                                    tf.span,
                                    "cannot store arena-allocated value inside a heap-allocated struct",
                                )
                                .with_hint("allocate the struct inside the same `arena` block"));
                        }
                    }
                    tfields.push((off, fty, tf));
                }
                let origin = if ty.is_value_aggregate(self.layouts) {
                    match DropKind::from_type(&ty, self.layouts) {
                        Some(drop) => ExprOrigin::Owned(drop),
                        None => ExprOrigin::Unowned,
                    }
                } else {
                    match arena_info {
                        Some((_, depth)) => ExprOrigin::Arena(depth),
                        None => ExprOrigin::Owned(DropKind::Struct {
                            key: struct_key.clone(),
                            size_bytes,
                        }),
                    }
                };
                Ok((
                    TExpr {
                        kind: TExprKind::NewStruct {
                            struct_key,
                            size_bytes,
                            field_inits: tfields,
                            arena_slot: arena_info.map(|(s, _)| s),
                        },
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::Call {
                target_sym,
                callee_key,
                args,
                ret_is_i32,
                runtime_requires,
            } => {
                let summary = self.summaries.get(&callee_key).cloned();
                let receiver_slot = args.first().and_then(|a| extract_returned_local_slot(a));
                let arg_slots_orig: Vec<Option<usize>> = args
                    .iter()
                    .map(|a| extract_returned_local_slot(a))
                    .collect();
                if let Some(sm) = summary.as_ref() {
                    let mut touches_iter = false;
                    for (idx, arg_slot) in arg_slots_orig.iter().enumerate() {
                        let Some(slot) = arg_slot else { continue };
                        if !self.is_active_iter_source(*slot) {
                            continue;
                        }
                        let consumes = sm.consumes_param.get(idx).copied().unwrap_or(false);
                        if sm.mutates_struct || consumes {
                            touches_iter = true;
                            break;
                        }
                    }
                    if touches_iter {
                        let bad_slot = arg_slots_orig
                            .iter()
                            .flatten()
                            .copied()
                            .find(|s| self.is_active_iter_source(*s))
                            .unwrap_or(0);
                        return Err(self.iter_mutation_error(
                            span,
                            bad_slot,
                            "pass to a mutating call",
                        ));
                    }
                }
                if let (Some(s), Some(sm)) = (receiver_slot, summary.as_ref()) {
                    if sm.mutates_struct {
                        let root = self.root_owner_of(s);
                        for (i, st) in self.slot_states.iter().enumerate() {
                            if let SlotState::BorrowedElem { owner } = st {
                                if self.root_owner_of(*owner) == root {
                                    return Err(self
                                        .err(
                                            "E0406",
                                            span,
                                            format!(
                                                "cannot mutate '{}' while '{}' borrows from it",
                                                self.slot_names[root], self.slot_names[i]
                                            ),
                                        )
                                        .with_hint(
                                            "finish using the borrowed value before mutating, clearing, or moving the container",
                                        ));
                                }
                            }
                        }
                    }
                }
                let need_save_args = !runtime_requires.is_empty();
                let mut targs = Vec::with_capacity(args.len());
                let mut saved_arg_exprs: Vec<TExpr> = Vec::new();
                for (idx, a) in args.into_iter().enumerate() {
                    let consumes = summary
                        .as_ref()
                        .and_then(|s| s.consumes_param.get(idx).copied())
                        .unwrap_or(false);
                    let arg_slot = arg_slots_orig.get(idx).copied().unwrap_or(None);
                    let (mut ta, a_origin) = self.lower_expr(a, pre)?;
                    if !consumes {
                        ta = self.borrow_argument(ta, &a_origin, pre);
                    }
                    if consumes {
                        if matches!(a_origin, ExprOrigin::Arena(_)) {
                            return Err(self
                                .err(
                                    "E0407",
                                    ta.span,
                                    "cannot pass arena-allocated value to a consuming `own`/freeing parameter",
                                )
                                .with_hint("arena allocations are freed automatically when the `arena` block exits"));
                        }
                        // Borrowed / static strings passed to a consuming `own str`
                        // parameter are copied into an owned buffer, so literals and
                        // caller-owned strings are never freed by the callee.
                        if ta.ty == Type::Str {
                            let moving_owned = arg_slot
                                .map(|s| {
                                    matches!(
                                        self.slot_states[s],
                                        SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
                                    )
                                })
                                .unwrap_or(false)
                                || matches!(a_origin, ExprOrigin::Owned(_));
                            let from_raw_element = matches!(ta.kind, TExprKind::IndexLoad { .. });
                            if !moving_owned && !from_raw_element {
                                let sp = ta.span;
                                let inner = ta;
                                ta = TExpr {
                                    kind: TExprKind::StrBuild {
                                        parts: vec![inner],
                                        specs: Vec::new(),
                                        arena_slot: None,
                                    },
                                    ty: Type::Str,
                                    span: sp,
                                };
                            }
                        }
                        if let Some(s) = arg_slot {
                            if matches!(
                                self.slot_states[s],
                                SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
                            ) {
                                let (ms, _) = self.consume_slot(s, ta.span, pre);
                                replace_inner_local_slot(&mut ta, ms);
                            }
                        }
                    }
                    if need_save_args {
                        let ty_for_arg = ta.ty.clone();
                        let saved_slot = self.alloc_temp_slot("__call_arg", ty_for_arg.clone());
                        let saved_expr = TExpr {
                            kind: TExprKind::LoadLocal(saved_slot),
                            ty: ty_for_arg,
                            span: ta.span,
                        };
                        pre.push(TStmt::StoreLocal {
                            slot: saved_slot,
                            value: ta,
                            span: span,
                        });
                        targs.push(saved_expr.clone());
                        saved_arg_exprs.push(saved_expr);
                    } else {
                        targs.push(ta);
                    }
                }
                let mut treqs = Vec::with_capacity(runtime_requires.len());
                for (r, msg) in runtime_requires {
                    let r = if need_save_args {
                        subst_expr_slots(&r, &saved_arg_exprs)
                    } else {
                        r
                    };
                    let (tr, _) = self.lower_expr(r, pre)?;
                    treqs.push((tr, msg));
                }
                let origin = if summary.as_ref().map(|s| s.returns_owned).unwrap_or(false) {
                    DropKind::from_type(&ty, self.layouts)
                        .map(ExprOrigin::Owned)
                        .unwrap_or(ExprOrigin::Unowned)
                } else if summary
                    .as_ref()
                    .map(|s| s.returns_borrowed)
                    .unwrap_or(false)
                {
                    receiver_slot
                        .map(|s| ExprOrigin::BorrowedElem(self.root_owner_of(s)))
                        .unwrap_or(ExprOrigin::Unowned)
                } else {
                    ExprOrigin::Unowned
                };
                Ok((
                    TExpr {
                        kind: TExprKind::Call {
                            target_sym,
                            callee_key,
                            args: targs,
                            ret_is_i32,
                            runtime_requires: treqs,
                        },
                        ty,
                        span,
                    },
                    origin,
                ))
            }
            TExprKind::FuncRef { target_sym } => Ok((
                TExpr {
                    kind: TExprKind::FuncRef { target_sym },
                    ty,
                    span,
                },
                ExprOrigin::Unowned,
            )),
            TExprKind::CallIndirect { callee, args } => {
                let (tc, _) = self.lower_expr(*callee, pre)?;
                let mut targs = Vec::with_capacity(args.len());
                for a in args {
                    let (ta, origin) = self.lower_expr(a, pre)?;
                    targs.push(self.borrow_argument(ta, &origin, pre));
                }
                Ok((
                    TExpr {
                        kind: TExprKind::CallIndirect {
                            callee: Box::new(tc),
                            args: targs,
                        },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::Unary { op, expr: inner } => {
                let (ti, _) = self.lower_expr(*inner, pre)?;
                Ok((
                    TExpr {
                        kind: TExprKind::Unary {
                            op,
                            expr: Box::new(ti),
                        },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
                check_div_zero,
            } => {
                let (tl, _) = self.lower_expr(*lhs, pre)?;
                let before = self.slot_states.clone();
                let mut rhs_pre = Vec::new();
                let (tr, _) = self.lower_expr(*rhs, &mut rhs_pre)?;
                let after = self.slot_states.clone();
                let n = self.slot_states.len();
                let mut merged = vec![SlotState::Unowned; n];
                for i in 0..n {
                    let a = before.get(i).unwrap_or(&SlotState::Unowned);
                    let b = after.get(i).unwrap_or(&SlotState::Unowned);
                    merged[i] = merge_slot_states(a, b);
                }
                self.slot_states = merged;

                let lhs_expr = if rhs_pre.is_empty() {
                    tl
                } else {
                    // Evaluate the left operand exactly once into a temporary, then guard
                    // the right operand's pre-statements (runtime checks, moves, drops).
                    let cond_slot = self.alloc_temp_slot("__sc_cond", Type::Bool);
                    pre.push(TStmt::StoreLocal {
                        slot: cond_slot,
                        value: tl,
                        span,
                    });
                    let load_cond = TExpr {
                        kind: TExprKind::LoadLocal(cond_slot),
                        ty: Type::Bool,
                        span,
                    };
                    let guard = if op == BinOp::And {
                        load_cond.clone()
                    } else {
                        TExpr {
                            kind: TExprKind::Unary {
                                op: crate::syntax::ast::UnaryOp::Not,
                                expr: Box::new(load_cond.clone()),
                            },
                            ty: Type::Bool,
                            span,
                        }
                    };
                    pre.push(TStmt::If {
                        cond: guard,
                        then_body: rhs_pre,
                        else_body: None,
                        span,
                    });
                    load_cond
                };
                Ok((
                    TExpr {
                        kind: TExprKind::Binary {
                            op,
                            lhs: Box::new(lhs_expr),
                            rhs: Box::new(tr),
                            check_div_zero,
                        },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::Binary {
                op,
                lhs,
                rhs,
                check_div_zero,
            } => {
                let (tl, _) = self.lower_expr(*lhs, pre)?;
                let (tr, _) = self.lower_expr(*rhs, pre)?;
                Ok((
                    TExpr {
                        kind: TExprKind::Binary {
                            op,
                            lhs: Box::new(tl),
                            rhs: Box::new(tr),
                            check_div_zero,
                        },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::Cast {
                expr: inner,
                from_ty,
                to_ty,
            } => {
                let (ti, origin) = self.lower_expr(*inner, pre)?;
                // Preserve Arena and BorrowedFrom taint across pointer casts (e.g. `buf as *u8`)
                let propagated = match origin {
                    ExprOrigin::Arena(d) => ExprOrigin::Arena(d),
                    ExprOrigin::BorrowedFrom(o) => ExprOrigin::BorrowedFrom(o),
                    ExprOrigin::BorrowedElem(o) => ExprOrigin::BorrowedElem(o),
                    _ => ExprOrigin::Unowned,
                };
                Ok((
                    TExpr {
                        kind: TExprKind::Cast {
                            expr: Box::new(ti),
                            from_ty,
                            to_ty,
                        },
                        ty,
                        span,
                    },
                    propagated,
                ))
            }
            TExprKind::BuiltinPrint { newline, stderr, args } => {
                let mut targs: Vec<TExpr> = Vec::with_capacity(args.len());
                for a in args {
                    let mut setup = Vec::new();
                    let (ta, origin) = self.lower_expr(a, &mut setup)?;
                    let ta = self.borrow_argument(ta, &origin, &mut setup);
                    if !setup.is_empty() {
                        // The setup runs before the call, so the arguments to
                        // the left of it are evaluated before the setup.
                        for left in &mut targs {
                            let fixed = match &left.kind {
                                TExprKind::LoadLocal(s) => matches!(self.slot_names[*s].as_str(), "__left" | "__arg_temp"),
                                kind => matches!(kind, TExprKind::StrLit(_) | TExprKind::NullLit),
                            };
                            if fixed {
                                continue;
                            }
                            let slot = self.alloc_temp_slot("__left", left.ty.clone());
                            let load = TExpr { kind: TExprKind::LoadLocal(slot), ty: left.ty.clone(), span };
                            pre.push(TStmt::StoreLocal { slot, value: std::mem::replace(left, load), span });
                        }
                    }
                    pre.extend(setup);
                    targs.push(ta);
                }
                Ok((
                    TExpr { kind: TExprKind::BuiltinPrint { newline, stderr, args: targs }, ty, span },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::IndexLoad {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
            } => {
                let (tb, _) = self.lower_expr(*base, pre)?;
                let (ti, _) = self.lower_expr(*index, pre)?;
                Ok((
                    TExpr {
                        kind: TExprKind::IndexLoad {
                            base: Box::new(tb),
                            index: Box::new(ti),
                            elem_ty,
                            is_slice,
                            check_bounds,
                        },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } => {
                let (tb, b_origin) = self.lower_expr(*base, pre)?;
                let propagated = match b_origin {
                    ExprOrigin::Arena(d) => ExprOrigin::Arena(d),
                    _ => ExprOrigin::Unowned,
                };
                Ok((
                    TExpr {
                        kind: TExprKind::FieldLoad {
                            base: Box::new(tb),
                            offset,
                            field_ty,
                        },
                        ty,
                        span,
                    },
                    propagated,
                ))
            }
            TExprKind::SliceLen { slice } => {
                let (ts, origin) = self.lower_expr(*slice, pre)?;
                if let ExprOrigin::Owned(drop) = origin {
                    let len = super::temporary::take_len(self.helpers, ts, drop, self.cfg);
                    return Ok((len, ExprOrigin::Unowned));
                }
                Ok((
                    TExpr {
                        kind: TExprKind::SliceLen {
                            slice: Box::new(ts),
                        },
                        ty,
                        span,
                    },
                    ExprOrigin::Unowned,
                ))
            }
            TExprKind::SlicePtr { slice } => {
                let (ts, origin) = self.lower_expr(*slice, pre)?;
                let propagated = match origin {
                    ExprOrigin::Arena(d) => ExprOrigin::Arena(d),
                    ExprOrigin::BorrowedFrom(o) => ExprOrigin::BorrowedFrom(o),
                    ExprOrigin::BorrowedElem(o) => ExprOrigin::BorrowedElem(o),
                    _ => ExprOrigin::Unowned,
                };
                Ok((
                    TExpr {
                        kind: TExprKind::SlicePtr {
                            slice: Box::new(ts),
                        },
                        ty,
                        span,
                    },
                    propagated,
                ))
            }
            leaf @ (TExprKind::IntLit(_)
            | TExprKind::EncodedInt(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::NullLit) => Ok((
                TExpr {
                    kind: leaf,
                    ty,
                    span,
                },
                ExprOrigin::Unowned,
            )),
        }
    }

    fn check_slot_usable(&self, slot: usize, span: Span) -> Result<(), CompileError> {
        match &self.slot_states[slot] {
            SlotState::Freed { span: freed_at } => Err(self
                .err(
                    "E0406",
                    span,
                    format!(
                        "use after free of '{}' (freed at line {})",
                        self.slot_names[slot], freed_at.line
                    ),
                )
                .with_hint("do not access a value after `free(...)`; or let QED free it automatically at scope exit")),
            SlotState::Moved { span: moved_at } => Err(self
                .err(
                    "E0406",
                    span,
                    format!(
                        "use of moved value '{}' (ownership transferred at line {})",
                        self.slot_names[slot], moved_at.line
                    ),
                )
                .with_hint("value ownership was moved; borrow it instead of moving if you still need it here")),
            SlotState::BorrowedFrom { owner } | SlotState::BorrowedElem { owner } => {
                match &self.slot_states[*owner] {
                    SlotState::Freed { span: freed_at } => Err(self
                        .err(
                            "E0406",
                            span,
                            format!(
                                "use of dangling reference '{}' (owner '{}' was freed at line {})",
                                self.slot_names[slot], self.slot_names[*owner], freed_at.line
                            ),
                        )
                        .with_hint("do not use a borrowed alias after its owner is freed or overwritten")),
                    SlotState::Moved { span: moved_at } => Err(self
                        .err(
                            "E0406",
                            span,
                            format!(
                                "use of invalidated reference '{}' (owner '{}' was moved at line {})",
                                self.slot_names[slot], self.slot_names[*owner], moved_at.line
                            ),
                        )
                        .with_hint("do not use a borrowed alias after its owner's ownership was moved")),
                    _ => Ok(()),
                }
            }
            _ => Ok(()),
        }
    }

    fn is_owned_struct_field(&self, base_ty: &Type, offset: usize) -> bool {
        if let Type::Pointer(inner) = base_ty {
            if let Type::Struct(Some(m), sname) = inner.as_ref() {
                let key = format!("{}::{}", m, sname);
                if let Some(layout) = self.layouts.get(&key) {
                    return layout.owned_fields.iter().any(|(off, _)| *off == offset);
                }
            }
        }
        false
    }

    fn lower_store_field(
        &mut self,
        base: TExpr,
        offset: usize,
        field_ty: Type,
        value: TExpr,
        span: Span,
    ) -> Result<Vec<TStmt>, CompileError> {
        let mut pre = Vec::new();
        let base_local = match base.kind {
            TExprKind::LoadLocal(s) => Some(s),
            _ => None,
        };
        let val_local = extract_returned_local_slot(&value);
        let is_static_str = matches!(value.kind, TExprKind::StrLit(_) | TExprKind::EncryptedStr { .. });

        let (tbase, base_origin) = self.lower_expr(base, &mut pre)?;
        let (mut tval, val_origin) = self.lower_expr(value, &mut pre)?;
        self.check_store_arena_escape(&base_origin, &val_origin, span)?;

        let field_is_owned = self.is_owned_struct_field(&tbase.ty, offset);
        if field_is_owned && field_ty == Type::Str && is_static_str {
            return Err(self
                .err(
                    "E0406",
                    span,
                    "cannot store a static string literal in an `own str` field (would free read-only memory)",
                )
                .with_hint(
                    "use an owned string (`f\"...\"`, `str.concat`, `str.slice`, or `buf as str`), or omit `own` on the field",
                ));
        }

        // Assigning an owned local (or `buf as str`) directly into a struct field transfers ownership
        let mut moved_val = false;
        if let Some(vs) = val_local {
            if matches!(
                self.slot_states[vs],
                SlotState::Owned { .. } | SlotState::MaybeOwned { .. }
            ) {
                let (ms, _) = self.consume_slot(vs, span, &mut pre);
                replace_inner_local_slot(&mut tval, ms);
                moved_val = true;
            }
        }
        if !moved_val {
            self.check_store_borrow_escape(
                base_local,
                &base_origin,
                &val_origin,
                field_is_owned,
                span,
            )?;
        }

        // If overwriting an owned field (`own *T` or `T[]`) of a non-arena struct, drop the old value first!
        if field_is_owned && !matches!(base_origin, ExprOrigin::Arena(_)) {
            if let Some(fdrop) = DropKind::from_type(&field_ty, self.layouts) {
                let base_ty = tbase.ty.clone();
                let base_tmp = self.alloc_temp_slot("__field_base", base_ty.clone());
                let val_tmp = self.alloc_temp_slot("__field_val", field_ty.clone());
                let old_tmp = self.alloc_temp_slot("__field_old", field_ty.clone());

                pre.push(TStmt::StoreLocal {
                    slot: base_tmp,
                    value: tbase,
                    span,
                });
                pre.push(TStmt::StoreLocal {
                    slot: val_tmp,
                    value: tval,
                    span,
                });
                pre.push(TStmt::StoreLocal {
                    slot: old_tmp,
                    value: TExpr {
                        kind: TExprKind::FieldLoad {
                            base: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(base_tmp),
                                ty: base_ty.clone(),
                                span,
                            }),
                            offset,
                            field_ty: field_ty.clone(),
                        },
                        ty: field_ty.clone(),
                        span,
                    },
                    span,
                });

                let drop_stmts = self.build_drop_for_kind(old_tmp, &fdrop, 0);
                if !drop_stmts.is_empty() {
                    let not_same = TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Neq,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(old_tmp),
                                ty: Type::Ptr,
                                span,
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(val_tmp),
                                ty: Type::Ptr,
                                span,
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span,
                    };
                    pre.push(TStmt::If {
                        cond: not_same,
                        then_body: drop_stmts,
                        else_body: None,
                        span,
                    });
                }

                pre.push(TStmt::StoreField {
                    base: TExpr {
                        kind: TExprKind::LoadLocal(base_tmp),
                        ty: base_ty,
                        span,
                    },
                    offset,
                    field_ty,
                    value: TExpr {
                        kind: TExprKind::LoadLocal(val_tmp),
                        ty: self.slot_types[val_tmp].clone(),
                        span,
                    },
                    span,
                });
                return Ok(pre);
            }
        }

        pre.push(TStmt::StoreField {
            base: tbase,
            offset,
            field_ty,
            value: tval,
            span,
        });
        Ok(pre)
    }

    fn check_store_borrow_escape(
        &self,
        base_local: Option<usize>,
        base_origin: &ExprOrigin,
        val_origin: &ExprOrigin,
        target_is_owned: bool,
        span: Span,
    ) -> Result<(), CompileError> {
        let owner = match val_origin {
            ExprOrigin::BorrowedFrom(owner) | ExprOrigin::BorrowedElem(owner) => owner,
            _ => return Ok(()),
        };
        if target_is_owned {
            return Err(self
                .err(
                    "E0406",
                    span,
                    format!(
                        "cannot store borrowed reference to '{}' into an owning field",
                        self.slot_names[*owner]
                    ),
                )
                .with_hint(format!(
                    "transfer ownership with `move {}`",
                    self.slot_names[*owner]
                )));
        }
        let owner_depth = self.slot_decl_depth.get(*owner).copied().flatten().unwrap_or(0);
        // Determine whether `base` can outlive `owner`:
        // - If `base` is an unowned parameter/external pointer, it outlives EVERY local variable.
        // - If `base` is a local owned/arena variable, compare declaration scope depths.
        let base_lives_longer = match (base_local, base_origin) {
            (Some(b), _)
                if matches!(
                    self.slot_states[b],
                    SlotState::Owned { .. } | SlotState::MaybeOwned { .. } | SlotState::Arena { .. }
                ) =>
            {
                let b_depth = self.slot_decl_depth.get(b).copied().flatten().unwrap_or(0);
                b_depth < owner_depth
            }
            (_, ExprOrigin::BorrowedFrom(b_owner))
            | (_, ExprOrigin::BorrowedElem(b_owner)) => {
                let b_depth = self
                    .slot_decl_depth
                    .get(*b_owner)
                    .copied()
                    .flatten()
                    .unwrap_or(0);
                b_depth < owner_depth
            }
            _ => true,
        };
        if base_lives_longer {
            return Err(self
                .err(
                    "E0406",
                    span,
                    format!(
                        "borrowed value '{}' does not live long enough to be stored here",
                        self.slot_names[*owner]
                    ),
                )
                .with_hint(format!(
                    "transfer ownership with `move {}`",
                    self.slot_names[*owner]
                )));
        }
        Ok(())
    }

    fn root_owner_of(&self, mut slot: usize) -> usize {
        for _ in 0..8 {
            match self.slot_states.get(slot) {
                Some(SlotState::BorrowedFrom { owner })
                | Some(SlotState::BorrowedElem { owner }) => slot = *owner,
                _ => break,
            }
        }
        slot
    }

    fn consume_slot(
        &mut self,
        slot: usize,
        span: Span,
        pre: &mut Vec<TStmt>,
    ) -> (usize, ExprOrigin) {
        let prev = self.slot_states[slot].clone();
        match prev {
            SlotState::Owned { drop } | SlotState::MaybeOwned { drop } => {
                // Save the value into a temp slot; for pointer-like values null out
                // `slot` so conditional merges are null-safe. Inline aggregates are
                // copied into the temp and the source is marked Moved (no null store).
                let ty = self.slot_types[slot].clone();
                let tmp = self.alloc_temp_slot("__moved", ty.clone());
                pre.push(TStmt::StoreLocal {
                    slot: tmp,
                    value: TExpr {
                        kind: TExprKind::LoadLocal(slot),
                        ty: ty.clone(),
                        span,
                    },
                    span,
                });
                if !ty.is_value_aggregate(self.layouts) {
                    pre.push(TStmt::StoreLocal {
                        slot,
                        value: TExpr {
                            kind: TExprKind::NullLit,
                            ty,
                            span,
                        },
                        span,
                    });
                }
                self.slot_states[slot] = SlotState::Moved { span };
                (tmp, ExprOrigin::Owned(drop))
            }
            SlotState::Arena { scope_depth } => {
                self.slot_states[slot] = SlotState::Moved { span };
                (slot, ExprOrigin::Arena(scope_depth))
            }
            _ => (slot, ExprOrigin::Unowned),
        }
    }

    fn check_store_arena_escape(
        &self,
        base_origin: &ExprOrigin,
        val_origin: &ExprOrigin,
        span: Span,
    ) -> Result<(), CompileError> {
        if let ExprOrigin::Arena(val_depth) = val_origin {
            let allowed = match base_origin {
                ExprOrigin::Arena(base_depth) => *base_depth >= *val_depth,
                _ => false,
            };
            if !allowed {
                return Err(self
                    .err(
                        "E0408",
                        span,
                        "arena-allocated value cannot be stored into outer/heap memory",
                    )
                    .with_hint("allocate both containers in the same `arena` or use heap allocation"));
            }
        }
        Ok(())
    }

    fn merge_loop_states(&mut self, before: &[SlotState]) {
        for i in 0..before.len() {
            self.slot_states[i] = merge_slot_states(&before[i], &self.slot_states[i]);
        }
    }

    fn emit_scope_cleanups(&mut self, depth: usize) -> Result<Vec<TStmt>, CompileError> {
        let cleanups = self.scopes[depth].cleanups.clone();
        let mut out = Vec::new();
        for item in cleanups.into_iter().rev() {
            match item {
                ScopeCleanup::DropSlot(slot) => {
                    let st = self.slot_states[slot].clone();
                    if matches!(st, SlotState::Owned { .. } | SlotState::MaybeOwned { .. }) {
                        out.extend(self.build_drop_for_slot(slot, &st));
                    }
                }
                ScopeCleanup::DeferStmt(stmt) => {
                    let lowered = self.lower_stmt(stmt)?;
                    out.extend(lowered);
                }
                ScopeCleanup::DestroyArena(arena_slot) => {
                    out.push(TStmt::ArenaDestroy {
                        arena_slot,
                        zeroize: self.cfg.zeroize,
                    });
                }
            }
        }
        Ok(out)
    }

    fn emit_all_scopes_cleanups(&mut self) -> Result<Vec<TStmt>, CompileError> {
        let mut out = Vec::new();
        for depth in (0..self.scopes.len()).rev() {
            out.extend(self.emit_scope_cleanups(depth)?);
        }
        Ok(out)
    }

    fn emit_loop_exit_cleanups(&mut self) -> Result<Vec<TStmt>, CompileError> {
        let mut out = Vec::new();
        for depth in (0..self.scopes.len()).rev() {
            out.extend(self.emit_scope_cleanups(depth)?);
            if self.scopes[depth].is_loop_body {
                break;
            }
        }
        Ok(out)
    }

    fn build_drop_for_slot(&mut self, slot: usize, state: &SlotState) -> Vec<TStmt> {
        let drop = match state {
            SlotState::Owned { drop } | SlotState::MaybeOwned { drop } => drop.clone(),
            _ => return Vec::new(),
        };
        self.build_drop_for_kind(slot, &drop, 0)
    }

    fn build_cell_array_drop(
        &mut self,
        container_slot: usize,
        cap_off: usize,
        states_off: usize,
        arr_off: usize,
        elem_ty: &Type,
        elem_drop: &DropKind,
        depth: usize,
    ) -> Vec<TStmt> {
        let mut out = Vec::new();
        let cont_ty = self.slot_types[container_slot].clone();
        let states_ptr_ty = Type::Pointer(Box::new(Type::U8));
        let arr_ptr_ty = Type::Pointer(Box::new(elem_ty.clone()));
        let cap_slot = self.alloc_temp_slot("__md_cap", Type::Int);
        let states_slot = self.alloc_temp_slot("__md_states", states_ptr_ty.clone());
        let arr_slot = self.alloc_temp_slot("__md_arr", arr_ptr_ty.clone());
        let idx_slot = self.alloc_temp_slot("__md_idx", Type::Int);
        let elem_slot = self.alloc_temp_slot("__md_elem", elem_ty.clone());
        for (slot_dst, off, fty) in [
            (cap_slot, cap_off, Type::Int),
            (states_slot, states_off, states_ptr_ty),
            (arr_slot, arr_off, arr_ptr_ty),
        ] {
            out.push(TStmt::StoreLocal {
                slot: slot_dst,
                value: TExpr {
                    kind: TExprKind::FieldLoad {
                        base: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(container_slot),
                            ty: cont_ty.clone(),
                            span: Span::dummy(),
                        }),
                        offset: off,
                        field_ty: fty,
                    },
                    ty: self.slot_types[slot_dst].clone(),
                    span: Span::dummy(),
                },
                span: Span::dummy(),
            });
        }
        out.push(TStmt::StoreLocal {
            slot: idx_slot,
            value: TExpr {
                kind: TExprKind::IntLit(0),
                ty: Type::Int,
                span: Span::dummy(),
            },
            span: Span::dummy(),
        });
        let state_at = TExpr {
            kind: TExprKind::IndexLoad {
                base: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(states_slot),
                    ty: Type::Pointer(Box::new(Type::U8)),
                    span: Span::dummy(),
                }),
                index: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(idx_slot),
                    ty: Type::Int,
                    span: Span::dummy(),
                }),
                elem_ty: Type::U8,
                is_slice: false,
                check_bounds: false,
            },
            ty: Type::U8,
            span: Span::dummy(),
        };
        let mut inner = vec![TStmt::StoreLocal {
            slot: elem_slot,
            value: TExpr {
                kind: TExprKind::IndexLoad {
                    base: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(arr_slot),
                        ty: self.slot_types[arr_slot].clone(),
                        span: Span::dummy(),
                    }),
                    index: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(idx_slot),
                        ty: Type::Int,
                        span: Span::dummy(),
                    }),
                    elem_ty: elem_ty.clone(),
                    is_slice: false,
                    check_bounds: false,
                },
                ty: elem_ty.clone(),
                span: Span::dummy(),
            },
            span: Span::dummy(),
        }];
        inner.extend(self.build_drop_for_kind(elem_slot, elem_drop, depth + 1));
        let cond = TExpr {
            kind: TExprKind::Binary {
                op: BinOp::Eq,
                lhs: Box::new(state_at),
                rhs: Box::new(TExpr {
                    kind: TExprKind::IntLit(1),
                    ty: Type::U8,
                    span: Span::dummy(),
                }),
                check_div_zero: false,
            },
            ty: Type::Bool,
            span: Span::dummy(),
        };
        let mut loop_body = vec![TStmt::If {
            cond,
            then_body: inner,
            else_body: None,
            span: Span::dummy(),
        }];
        loop_body.push(TStmt::StoreLocal {
            slot: idx_slot,
            value: TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(idx_slot),
                        ty: Type::Int,
                        span: Span::dummy(),
                    }),
                    rhs: Box::new(TExpr {
                        kind: TExprKind::IntLit(1),
                        ty: Type::Int,
                        span: Span::dummy(),
                    }),
                    check_div_zero: false,
                },
                ty: Type::Int,
                span: Span::dummy(),
            },
            span: Span::dummy(),
        });
        let while_cond = TExpr {
            kind: TExprKind::Binary {
                op: BinOp::Lt,
                lhs: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(idx_slot),
                    ty: Type::Int,
                    span: Span::dummy(),
                }),
                rhs: Box::new(TExpr {
                    kind: TExprKind::LoadLocal(cap_slot),
                    ty: Type::Int,
                    span: Span::dummy(),
                }),
                check_div_zero: false,
            },
            ty: Type::Bool,
            span: Span::dummy(),
        };
        out.push(TStmt::While {
            cond: while_cond,
            invariants: Vec::new(),
            body: loop_body,
            span: Span::dummy(),
        });
        out
    }

    fn build_drop_for_kind(&mut self, slot: usize, drop: &DropKind, depth: usize) -> Vec<TStmt> {
        if depth > 16 {
            return Vec::new();
        }
        match drop {
            DropKind::Ptr { zero_bytes } => vec![TStmt::DropPtr {
                slot,
                zero_bytes: if self.cfg.zeroize { *zero_bytes } else { None },
            }],
            DropKind::Slice { elem_size } => vec![TStmt::DropSlice {
                slot,
                elem_size: *elem_size,
                zeroize: self.cfg.zeroize,
            }],
            DropKind::DataEnum { key, size_bytes } => {
                let variants = self
                    .layouts
                    .get(key)
                    .map(|l| l.enum_variants.clone())
                    .unwrap_or_default();
                let mut chain: Option<Vec<TStmt>> = None;
                let slot_ty = self.slot_types[slot].clone();
                for (tag, payload_ty) in variants.into_iter().rev() {
                    let Some(pty) = payload_ty else { continue };
                    let Some(pdrop) = DropKind::from_type(&pty, self.layouts) else {
                        continue;
                    };
                    let pslot = self.alloc_temp_slot("__enum_payload", pty.clone());
                    let mut body = Vec::new();
                    body.push(TStmt::StoreLocal {
                        slot: pslot,
                        value: TExpr {
                            kind: TExprKind::FieldLoad {
                                base: Box::new(TExpr {
                                    kind: TExprKind::LoadLocal(slot),
                                    ty: slot_ty.clone(),
                                    span: Span::dummy(),
                                }),
                                offset: 8,
                                field_ty: pty.clone(),
                            },
                            ty: pty.clone(),
                            span: Span::dummy(),
                        },
                        span: Span::dummy(),
                    });
                    body.extend(self.build_drop_for_kind(pslot, &pdrop, depth + 1));
                    let cond = TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Eq,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::FieldLoad {
                                    base: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(slot),
                                        ty: slot_ty.clone(),
                                        span: Span::dummy(),
                                    }),
                                    offset: 0,
                                    field_ty: Type::Int,
                                },
                                ty: Type::Int,
                                span: Span::dummy(),
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::IntLit(tag),
                                ty: Type::Int,
                                span: Span::dummy(),
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span: Span::dummy(),
                    };
                    let else_body = chain.take();
                    chain = Some(vec![TStmt::If {
                        cond,
                        then_body: body,
                        else_body,
                        span: Span::dummy(),
                    }]);
                }
                let _ = size_bytes;
                chain.unwrap_or_default()
            }
            DropKind::Struct { key, size_bytes } => {
                let layout_info = self
                    .layouts
                    .get(key)
                    .map(|l| (l.owned_fields.clone(), l.live_elems.clone(), l.map_drop.clone()));
                let (owned_fields, live_elems, map_drop) =
                    layout_info.unwrap_or_else(|| (Vec::new(), None, None));

                if owned_fields.is_empty() && live_elems.is_none() {
                    return vec![TStmt::DropPtr {
                        slot,
                        zero_bytes: if self.cfg.zeroize {
                            Some(*size_bytes)
                        } else {
                            None
                        },
                    }];
                }

                // Deep recursive drop: if slot != null { drop owned fields; free(slot); }
                let mut body = Vec::new();

                if let Some((keys_off, vals_off, states_off, cap_off, key_ty, val_ty)) = map_drop {
                    if let Some(kdrop) = DropKind::from_type(&key_ty, self.layouts) {
                        body.extend(self.build_cell_array_drop(
                            slot,
                            cap_off,
                            states_off,
                            keys_off,
                            &key_ty,
                            &kdrop,
                            depth + 1,
                        ));
                    }
                    if let Some(vdrop) = DropKind::from_type(&val_ty, self.layouts) {
                        body.extend(self.build_cell_array_drop(
                            slot,
                            cap_off,
                            states_off,
                            vals_off,
                            &val_ty,
                            &vdrop,
                            depth + 1,
                        ));
                    }
                }

                // Destroy only the live element range 0..len for canonical containers
                // whose raw `own data: *T` field would otherwise free just the buffer.
                if let Some((data_off, len_off, elem_ty)) = live_elems {
                    if let Some(elem_drop) = DropKind::from_type(&elem_ty, self.layouts) {
                        let ptr_ty = Type::Pointer(Box::new(elem_ty.clone()));
                        let len_slot = self.alloc_temp_slot("__drop_len", Type::Int);
                        let data_slot = self.alloc_temp_slot("__drop_data", ptr_ty.clone());
                        let idx_slot = self.alloc_temp_slot("__drop_idx", Type::Int);
                        let elem_slot = self.alloc_temp_slot("__drop_elem", elem_ty.clone());
                        let slot_ty = self.slot_types[slot].clone();
                        body.push(TStmt::StoreLocal {
                            slot: len_slot,
                            value: TExpr {
                                kind: TExprKind::FieldLoad {
                                    base: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(slot),
                                        ty: slot_ty.clone(),
                                        span: Span::dummy(),
                                    }),
                                    offset: len_off,
                                    field_ty: Type::Int,
                                },
                                ty: Type::Int,
                                span: Span::dummy(),
                            },
                            span: Span::dummy(),
                        });
                        body.push(TStmt::StoreLocal {
                            slot: data_slot,
                            value: TExpr {
                                kind: TExprKind::FieldLoad {
                                    base: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(slot),
                                        ty: slot_ty,
                                        span: Span::dummy(),
                                    }),
                                    offset: data_off,
                                    field_ty: ptr_ty.clone(),
                                },
                                ty: ptr_ty.clone(),
                                span: Span::dummy(),
                            },
                            span: Span::dummy(),
                        });
                        body.push(TStmt::StoreLocal {
                            slot: idx_slot,
                            value: TExpr {
                                kind: TExprKind::IntLit(0),
                                ty: Type::Int,
                                span: Span::dummy(),
                            },
                            span: Span::dummy(),
                        });
                        let mut loop_body = Vec::new();
                        loop_body.push(TStmt::StoreLocal {
                            slot: elem_slot,
                            value: TExpr {
                                kind: TExprKind::IndexLoad {
                                    base: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(data_slot),
                                        ty: ptr_ty.clone(),
                                        span: Span::dummy(),
                                    }),
                                    index: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(idx_slot),
                                        ty: Type::Int,
                                        span: Span::dummy(),
                                    }),
                                    elem_ty: elem_ty.clone(),
                                    is_slice: false,
                                    check_bounds: false,
                                },
                                ty: elem_ty.clone(),
                                span: Span::dummy(),
                            },
                            span: Span::dummy(),
                        });
                        loop_body.extend(self.build_drop_for_kind(
                            elem_slot,
                            &elem_drop,
                            depth + 1,
                        ));
                        loop_body.push(TStmt::StoreLocal {
                            slot: idx_slot,
                            value: TExpr {
                                kind: TExprKind::Binary {
                                    op: BinOp::Add,
                                    lhs: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(idx_slot),
                                        ty: Type::Int,
                                        span: Span::dummy(),
                                    }),
                                    rhs: Box::new(TExpr {
                                        kind: TExprKind::IntLit(1),
                                        ty: Type::Int,
                                        span: Span::dummy(),
                                    }),
                                    check_div_zero: false,
                                },
                                ty: Type::Int,
                                span: Span::dummy(),
                            },
                            span: Span::dummy(),
                        });
                        let cond = TExpr {
                            kind: TExprKind::Binary {
                                op: BinOp::Lt,
                                lhs: Box::new(TExpr {
                                    kind: TExprKind::LoadLocal(idx_slot),
                                    ty: Type::Int,
                                    span: Span::dummy(),
                                }),
                                rhs: Box::new(TExpr {
                                    kind: TExprKind::LoadLocal(len_slot),
                                    ty: Type::Int,
                                    span: Span::dummy(),
                                }),
                                check_div_zero: false,
                            },
                            ty: Type::Bool,
                            span: Span::dummy(),
                        };
                        body.push(TStmt::While {
                            cond,
                            invariants: Vec::new(),
                            body: loop_body,
                            span: Span::dummy(),
                        });
                    }
                }

                if owned_fields.is_empty() {
                    body.push(TStmt::DropPtr {
                        slot,
                        zero_bytes: if self.cfg.zeroize {
                            Some(*size_bytes)
                        } else {
                            None
                        },
                    });
                    let not_null = TExpr {
                        kind: TExprKind::Binary {
                            op: BinOp::Neq,
                            lhs: Box::new(TExpr {
                                kind: TExprKind::LoadLocal(slot),
                                ty: self.slot_types[slot].clone(),
                                span: Span::dummy(),
                            }),
                            rhs: Box::new(TExpr {
                                kind: TExprKind::NullLit,
                                ty: self.slot_types[slot].clone(),
                                span: Span::dummy(),
                            }),
                            check_div_zero: false,
                        },
                        ty: Type::Bool,
                        span: Span::dummy(),
                    };
                    return vec![TStmt::If {
                        cond: not_null,
                        then_body: body,
                        else_body: None,
                        span: Span::dummy(),
                    }];
                }
                for (offset, fty) in owned_fields {
                    if let Some(fdrop) = DropKind::from_type(&fty, self.layouts) {
                        let fslot = self.alloc_temp_slot("__drop_field", fty.clone());
                        body.push(TStmt::StoreLocal {
                            slot: fslot,
                            value: TExpr {
                                kind: TExprKind::FieldLoad {
                                    base: Box::new(TExpr {
                                        kind: TExprKind::LoadLocal(slot),
                                        ty: self.slot_types[slot].clone(),
                                        span: Span::dummy(),
                                    }),
                                    offset,
                                    field_ty: fty,
                                },
                                ty: self.slot_types[fslot].clone(),
                                span: Span::dummy(),
                            },
                            span: Span::dummy(),
                        });
                        body.extend(self.build_drop_for_kind(fslot, &fdrop, depth + 1));
                    }
                }
                body.push(TStmt::DropPtr {
                    slot,
                    zero_bytes: if self.cfg.zeroize {
                        Some(*size_bytes)
                    } else {
                        None
                    },
                });

                let not_null = TExpr {
                    kind: TExprKind::Binary {
                        op: BinOp::Neq,
                        lhs: Box::new(TExpr {
                            kind: TExprKind::LoadLocal(slot),
                            ty: self.slot_types[slot].clone(),
                            span: Span::dummy(),
                        }),
                        rhs: Box::new(TExpr {
                            kind: TExprKind::NullLit,
                            ty: self.slot_types[slot].clone(),
                            span: Span::dummy(),
                        }),
                        check_div_zero: false,
                    },
                    ty: Type::Bool,
                    span: Span::dummy(),
                };
                vec![TStmt::If {
                    cond: not_null,
                    then_body: body,
                    else_body: None,
                    span: Span::dummy(),
                }]
            }
        }
    }
}

fn extract_returned_local_slot(expr: &TExpr) -> Option<usize> {
    match &expr.kind {
        TExprKind::LoadLocal(s) | TExprKind::Move { slot: s } => Some(*s),
        TExprKind::Cast { expr: inner, .. } => extract_returned_local_slot(inner),
        _ => None,
    }
}

fn subst_expr_slots(expr: &TExpr, args: &[TExpr]) -> TExpr {
    let kind = match &expr.kind {
        TExprKind::LoadLocal(slot) => {
            if let Some(arg) = args.get(*slot) {
                return arg.clone();
            }
            TExprKind::LoadLocal(*slot)
        }
        TExprKind::Unary { op, expr: inner } => TExprKind::Unary {
            op: *op,
            expr: Box::new(subst_expr_slots(inner, args)),
        },
        TExprKind::Binary {
            op,
            lhs,
            rhs,
            check_div_zero,
        } => TExprKind::Binary {
            op: *op,
            lhs: Box::new(subst_expr_slots(lhs, args)),
            rhs: Box::new(subst_expr_slots(rhs, args)),
            check_div_zero: *check_div_zero,
        },
        TExprKind::Cast {
            expr: inner,
            from_ty,
            to_ty,
        } => TExprKind::Cast {
            expr: Box::new(subst_expr_slots(inner, args)),
            from_ty: from_ty.clone(),
            to_ty: to_ty.clone(),
        },
        TExprKind::Call {
            target_sym,
            callee_key,
            args: cargs,
            ret_is_i32,
            runtime_requires,
        } => TExprKind::Call {
            target_sym: target_sym.clone(),
            callee_key: callee_key.clone(),
            args: cargs.iter().map(|a| subst_expr_slots(a, args)).collect(),
            ret_is_i32: *ret_is_i32,
            runtime_requires: runtime_requires
                .iter()
                .map(|(r, m)| (subst_expr_slots(r, args), m.clone()))
                .collect(),
        },
        TExprKind::BuiltinPrint { newline, stderr, args: pargs } => TExprKind::BuiltinPrint {
            newline: *newline,
            stderr: *stderr,
            args: pargs.iter().map(|a| subst_expr_slots(a, args)).collect(),
        },
        TExprKind::BuiltinFree { ptr_expr, is_slice } => TExprKind::BuiltinFree {
            ptr_expr: Box::new(subst_expr_slots(ptr_expr, args)),
            is_slice: *is_slice,
        },
        TExprKind::IndexLoad {
            base,
            index,
            elem_ty,
            is_slice,
            check_bounds,
        } => TExprKind::IndexLoad {
            base: Box::new(subst_expr_slots(base, args)),
            index: Box::new(subst_expr_slots(index, args)),
            elem_ty: elem_ty.clone(),
            is_slice: *is_slice,
            check_bounds: *check_bounds,
        },
        TExprKind::FieldLoad {
            base,
            offset,
            field_ty,
        } => TExprKind::FieldLoad {
            base: Box::new(subst_expr_slots(base, args)),
            offset: *offset,
            field_ty: field_ty.clone(),
        },
        TExprKind::SliceLen { slice } => TExprKind::SliceLen {
            slice: Box::new(subst_expr_slots(slice, args)),
        },
        TExprKind::SlicePtr { slice } => TExprKind::SlicePtr {
            slice: Box::new(subst_expr_slots(slice, args)),
        },
        TExprKind::StrLen { expr: inner } => TExprKind::StrLen {
            expr: Box::new(subst_expr_slots(inner, args)),
        },
        TExprKind::StrBuild { parts, specs, arena_slot } => TExprKind::StrBuild {
            specs: specs.clone(),
            parts: parts.iter().map(|p| subst_expr_slots(p, args)).collect(),
            arena_slot: *arena_slot,
        },
        TExprKind::NewArray {
            elem_ty,
            len,
            check_non_neg,
            arena_slot,
        } => TExprKind::NewArray {
            elem_ty: elem_ty.clone(),
            len: Box::new(subst_expr_slots(len, args)),
            check_non_neg: *check_non_neg,
            arena_slot: *arena_slot,
        },
        TExprKind::MakeSlice {
            elem_ty,
            len,
            check_non_neg,
            arena_slot,
        } => TExprKind::MakeSlice {
            elem_ty: elem_ty.clone(),
            len: Box::new(subst_expr_slots(len, args)),
            check_non_neg: *check_non_neg,
            arena_slot: *arena_slot,
        },
        TExprKind::ArrayLit {
            elem_ty,
            elems,
            arena_slot,
        } => TExprKind::ArrayLit {
            elem_ty: elem_ty.clone(),
            elems: elems.iter().map(|e| subst_expr_slots(e, args)).collect(),
            arena_slot: *arena_slot,
        },
        TExprKind::NewStruct {
            struct_key,
            size_bytes,
            field_inits,
            arena_slot,
        } => TExprKind::NewStruct {
            struct_key: struct_key.clone(),
            size_bytes: *size_bytes,
            field_inits: field_inits
                .iter()
                .map(|(off, ty, e)| (*off, ty.clone(), subst_expr_slots(e, args)))
                .collect(),
            arena_slot: *arena_slot,
        },
        TExprKind::CallIndirect { callee, args } => TExprKind::CallIndirect {
            callee: Box::new(subst_expr_slots(callee, args)),
            args: args.iter().map(|a| subst_expr_slots(a, args)).collect(),
        },
        other => other.clone(),
    };
    TExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    }
}

fn replace_inner_local_slot(expr: &mut TExpr, new_slot: usize) {
    match &mut expr.kind {
        TExprKind::LoadLocal(s) => *s = new_slot,
        TExprKind::Move { .. } => expr.kind = TExprKind::LoadLocal(new_slot),
        TExprKind::Cast { expr: inner, .. } => replace_inner_local_slot(inner, new_slot),
        _ => {}
    }
}

fn ends_with_terminator(stmts: &[TStmt]) -> bool {
    match stmts.last() {
        Some(TStmt::Return { .. } | TStmt::Break | TStmt::Continue) => true,
        Some(TStmt::Block(inner)) => ends_with_terminator(inner),
        Some(TStmt::If {
            then_body,
            else_body: Some(eb),
            ..
        }) => ends_with_terminator(then_body) && ends_with_terminator(eb),
        _ => false,
    }
}
