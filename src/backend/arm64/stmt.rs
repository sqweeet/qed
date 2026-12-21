use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

impl Codegen {
    /// Fast conditional branch: emits direct `cmp` + `b.<inv_cc>` for simple integer comparisons,
    /// avoiding `cset` + `cbz` on every `if` / `while` / `for`.
    pub(super) fn emit_branch_if_false(
        &mut self,
        cond: &TExpr,
        false_lbl: &str,
        slot_types: &[Type],
    ) {
        if let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind {
            if lhs.ty == Type::Int {
                let inv_cc = match op {
                    BinOp::Eq => Some("ne"),
                    BinOp::Neq => Some("eq"),
                    BinOp::Lt => Some("ge"),
                    BinOp::Lte => Some("gt"),
                    BinOp::Gt => Some("le"),
                    BinOp::Gte => Some("lt"),
                    _ => None,
                };
                if let Some(cc) = inv_cc {
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        if (0..=4095).contains(&imm) {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("cmp x0, #{}", imm));
                            self.ins(&format!("b.{} {}", cc, false_lbl));
                            return;
                        }
                    }
                    if let TExprKind::LoadLocal(rslot) = rhs.kind {
                        self.emit_expr(lhs, slot_types);
                        self.emit_load_local(rslot, "x1");
                        self.ins("cmp x0, x1");
                        self.ins(&format!("b.{} {}", cc, false_lbl));
                        return;
                    }
                }
            }
        }
        self.emit_expr(cond, slot_types);
        self.ins(&format!("cbz x0, {}", false_lbl));
    }
    pub(super) fn emit_stmt(&mut self, stmt: &TStmt, slot_types: &[Type]) {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                self.emit_expr(value, slot_types);
                self.emit_store_local(*slot, if value.ty == Type::Float { "d0" } else { "x0" });
            }
            TStmt::StoreIndex {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
                value,
                ..
            } => {
                self.emit_expr(base, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(index, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(value, slot_types);
                self.ins("ldr x2, [sp], #16"); // index
                self.ins("ldr x1, [sp], #16"); // base (or slice header)
                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("ldr x10, [x1, #8]");
                        self.ins("cmp x2, x10");
                        self.ins(&format!("b.lo {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("ldr x1, [x1]"); // unwrap data ptr
                }
                if *elem_ty == Type::U8 {
                    self.ins("add x9, x1, x2");
                    self.ins("strb w0, [x9]");
                } else {
                    self.ins("add x9, x1, x2, lsl #3");
                    self.ins(if *elem_ty == Type::Float {
                        "str d0, [x9]"
                    } else {
                        "str x0, [x9]"
                    });
                }
            }
            TStmt::StoreField { base, offset, field_ty, value, .. } => {
                self.emit_expr(base, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(value, slot_types);
                self.ins("ldr x9, [sp], #16");
                if *offset > 0 {
                    if *offset <= 4095 {
                        self.ins(&format!("add x9, x9, #{}", offset));
                    } else {
                        self.emit_load_imm("x10", *offset as i64);
                        self.ins("add x9, x9, x10");
                    }
                }
                self.ins(if *field_ty == Type::Float { "str d0, [x9]" } else { "str x0, [x9]" });
            }
            TStmt::Expr(expr) => self.emit_expr(expr, slot_types),
            TStmt::Block(stmts) => {
                for s in stmts {
                    self.emit_stmt(s, slot_types);
                }
            }
            TStmt::Prove { cond, raw_text, emit_runtime_check, .. } => {
                if *emit_runtime_check {
                    let ok_lbl = self.next_label("prove_ok");
                    self.emit_expr(cond, slot_types);
                    self.ins(&format!("cbnz x0, {}", ok_lbl));
                    self.emit_trap_with_message(&format!("prove({}) failed at runtime", raw_text));
                    self.line(&format!("{}:", ok_lbl));
                }
            }
            TStmt::Assert { cond, message, location, .. } => {
                let ok_lbl = self.next_label("assert_ok");
                self.emit_expr(cond, slot_types);
                self.ins(&format!("cbnz x0, {}", ok_lbl));
                self.emit_print_cstr_literal(&format!("ASSERTION FAILED ({}): {}\n", location, message));
                self.ins("mov x0, #1");
                self.ins("bl _exit");
                self.line(&format!("{}:", ok_lbl));
            }
            TStmt::Return { value, runtime_ensures, .. } => {
                if let Some(expr) = value {
                    self.emit_expr(expr, slot_types);
                    if !runtime_ensures.is_empty() {
                        if let Some(rslot) = self.current_result_slot {
                            let reg = if self.current_return_type == Type::Float { "d0" } else { "x0" };
                            self.emit_store_local(rslot, reg);
                            for ens in runtime_ensures {
                                let ok_lbl = self.next_label("ens_ok");
                                self.emit_expr(&ens.expr, slot_types);
                                self.ins(&format!("cbnz x0, {}", ok_lbl));
                                self.emit_trap_with_message(&format!(
                                    "postcondition '{}' failed",
                                    ens.raw_text
                                ));
                                self.line(&format!("{}:", ok_lbl));
                            }
                            self.emit_load_local(rslot, reg);
                        }
                    }
                } else {
                    for ens in runtime_ensures {
                        let ok_lbl = self.next_label("ens_ok");
                        self.emit_expr(&ens.expr, slot_types);
                        self.ins(&format!("cbnz x0, {}", ok_lbl));
                        self.emit_trap_with_message(&format!(
                            "postcondition '{}' failed",
                            ens.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("mov x0, #0");
                }
                let ret = self.current_ret_label.clone();
                self.ins(&format!("b {}", ret));
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                if let Some(else_stmts) = else_body {
                    let else_lbl = self.next_label("else");
                    let end_lbl = self.next_label("endif");
                    self.emit_branch_if_false(cond, &else_lbl, slot_types);
                    for s in then_body {
                        self.emit_stmt(s, slot_types);
                    }
                    self.ins(&format!("b {}", end_lbl));
                    self.line(&format!("{}:", else_lbl));
                    for s in else_stmts {
                        self.emit_stmt(s, slot_types);
                    }
                    self.line(&format!("{}:", end_lbl));
                } else {
                    let end_lbl = self.next_label("endif");
                    self.emit_branch_if_false(cond, &end_lbl, slot_types);
                    for s in then_body {
                        self.emit_stmt(s, slot_types);
                    }
                    self.line(&format!("{}:", end_lbl));
                }
            }
            TStmt::While { cond, invariants, body, .. } => {
                let start_lbl = self.next_label("while_start");
                let end_lbl = self.next_label("while_end");
                self.line(&format!("{}:", start_lbl));
                for inv in invariants {
                    if inv.runtime_check {
                        let ok_lbl = self.next_label("inv_ok");
                        self.emit_expr(&inv.expr, slot_types);
                        self.ins(&format!("cbnz x0, {}", ok_lbl));
                        self.emit_trap_with_message(&format!("loop invariant '{}' failed", inv.raw_text));
                        self.line(&format!("{}:", ok_lbl));
                    }
                }
                self.emit_branch_if_false(cond, &end_lbl, slot_types);
                self.loop_stack.push((start_lbl.clone(), end_lbl.clone()));
                for s in body {
                    self.emit_stmt(s, slot_types);
                }
                self.loop_stack.pop();
                self.ins(&format!("b {}", start_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::For { init, cond, step, invariants, body, .. } => {
                if let Some(init_stmt) = init {
                    self.emit_stmt(init_stmt, slot_types);
                }
                let cond_lbl = self.next_label("for_cond");
                let step_lbl = self.next_label("for_step");
                let end_lbl = self.next_label("for_end");

                self.line(&format!("{}:", cond_lbl));
                for inv in invariants {
                    if inv.runtime_check {
                        let ok_lbl = self.next_label("inv_ok");
                        self.emit_expr(&inv.expr, slot_types);
                        self.ins(&format!("cbnz x0, {}", ok_lbl));
                        self.emit_trap_with_message(&format!("loop invariant '{}' failed", inv.raw_text));
                        self.line(&format!("{}:", ok_lbl));
                    }
                }
                if let Some(c) = cond {
                    self.emit_branch_if_false(c, &end_lbl, slot_types);
                }
                self.loop_stack.push((step_lbl.clone(), end_lbl.clone()));
                for s in body {
                    self.emit_stmt(s, slot_types);
                }
                self.loop_stack.pop();

                self.line(&format!("{}:", step_lbl));
                if let Some(step_stmt) = step {
                    self.emit_stmt(step_stmt, slot_types);
                }
                self.ins(&format!("b {}", cond_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::Break => {
                let (_, break_lbl) = self.loop_stack.last().expect("break outside loop").clone();
                self.ins(&format!("b {}", break_lbl));
            }
            TStmt::Continue => {
                let (cont_lbl, _) = self.loop_stack.last().expect("continue outside loop").clone();
                self.ins(&format!("b {}", cont_lbl));
            }
            TStmt::StateMachine {
                state_slot,
                entry_id,
                exit_id,
                xor_key,
                blocks,
            } => {
                self.emit_state_machine(
                    *state_slot,
                    *entry_id,
                    *exit_id,
                    *xor_key,
                    blocks,
                    slot_types,
                );
            }
        }
    }
}
