use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

impl Codegen {
    pub(super) fn emit_branch_if_false(
        &mut self,
        cond: &TExpr,
        false_lbl: &str,
        slot_types: &[Type],
    ) {
        if let TExprKind::Binary { op, lhs, rhs, .. } = &cond.kind {
            if lhs.ty == Type::Int {
                let inv_jcc = match op {
                    BinOp::Eq => Some("jne"),
                    BinOp::Neq => Some("je"),
                    BinOp::Lt => Some("jge"),
                    BinOp::Lte => Some("jg"),
                    BinOp::Gt => Some("jle"),
                    BinOp::Gte => Some("jl"),
                    _ => None,
                };
                if let Some(jcc) = inv_jcc {
                    if let TExprKind::IntLit(imm) = rhs.kind {
                        if (i32::MIN as i64..=i32::MAX as i64).contains(&imm) {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("cmp rax, {}", imm));
                            self.ins(&format!("{} {}", jcc, false_lbl));
                            return;
                        }
                    }
                    if let TExprKind::LoadLocal(rslot) = rhs.kind {
                        self.emit_expr(lhs, slot_types);
                        self.emit_load_local_int(rslot, "rcx");
                        self.ins("cmp rax, rcx");
                        self.ins(&format!("{} {}", jcc, false_lbl));
                        return;
                    }
                }
            }
        }
        self.emit_expr(cond, slot_types);
        self.ins("test rax, rax");
        self.ins(&format!("jz {}", false_lbl));
    }
    pub(super) fn emit_stmt(&mut self, stmt: &TStmt, slot_types: &[Type]) {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                self.emit_expr(value, slot_types);
                if value.ty == Type::Float {
                    self.emit_store_local_flt(*slot, "xmm0");
                } else {
                    self.emit_store_local_int(*slot, "rax");
                }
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
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(index, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(value, slot_types);
                self.ins("mov rcx, qword ptr [rsp]"); // index
                self.ins("add rsp, 16");
                self.ins("mov rdx, qword ptr [rsp]"); // base (or slice header)
                self.ins("add rsp, 16");

                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("mov r10, qword ptr [rdx + 8]");
                        self.ins("cmp rcx, r10");
                        self.ins(&format!("jb {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("mov rdx, qword ptr [rdx]"); // data ptr
                }

                if *elem_ty == Type::U8 {
                    self.ins("mov byte ptr [rdx + rcx], al");
                } else if *elem_ty == Type::Float {
                    self.ins("movsd qword ptr [rdx + rcx * 8], xmm0");
                } else {
                    self.ins("mov qword ptr [rdx + rcx * 8], rax");
                }
            }
            TStmt::StoreField {
                base,
                offset,
                field_ty,
                value,
                ..
            } => {
                self.emit_expr(base, slot_types);
                self.ins("sub rsp, 16");
                self.ins("mov qword ptr [rsp], rax");
                self.emit_expr(value, slot_types);
                self.ins("mov rdx, qword ptr [rsp]");
                self.ins("add rsp, 16");
                if *field_ty == Type::Float {
                    self.ins(&format!("movsd qword ptr [rdx + {}], xmm0", offset));
                } else {
                    self.ins(&format!("mov qword ptr [rdx + {}], rax", offset));
                }
            }
            TStmt::Expr(expr) => self.emit_expr(expr, slot_types),
            TStmt::Block(stmts) => {
                for s in stmts {
                    self.emit_stmt(s, slot_types);
                }
            }
            TStmt::Prove {
                cond,
                raw_text,
                emit_runtime_check,
                ..
            } => {
                if *emit_runtime_check {
                    let ok_lbl = self.next_label("prove_ok");
                    self.emit_expr(cond, slot_types);
                    self.ins("test rax, rax");
                    self.ins(&format!("jnz {}", ok_lbl));
                    self.emit_trap_with_message(&format!("prove({}) failed at runtime", raw_text));
                    self.line(&format!("{}:", ok_lbl));
                }
            }
            TStmt::Assert {
                cond,
                message,
                location,
                ..
            } => {
                let ok_lbl = self.next_label("assert_ok");
                self.emit_expr(cond, slot_types);
                self.ins("test rax, rax");
                self.ins(&format!("jnz {}", ok_lbl));
                self.emit_print_cstr_literal(&format!(
                    "ASSERTION FAILED ({}): {}\n",
                    location, message
                ));
                self.ins("mov edi, 1");
                self.ins("call exit@PLT");
                self.line(&format!("{}:", ok_lbl));
            }
            TStmt::Return {
                value,
                runtime_ensures,
                ..
            } => {
                if let Some(expr) = value {
                    self.emit_expr(expr, slot_types);
                    if !runtime_ensures.is_empty() {
                        if let Some(rslot) = self.current_result_slot {
                            let is_flt = self.current_return_type == Type::Float;
                            if is_flt {
                                self.emit_store_local_flt(rslot, "xmm0");
                            } else {
                                self.emit_store_local_int(rslot, "rax");
                            }
                            for ens in runtime_ensures {
                                let ok_lbl = self.next_label("ens_ok");
                                self.emit_expr(&ens.expr, slot_types);
                                self.ins("test rax, rax");
                                self.ins(&format!("jnz {}", ok_lbl));
                                self.emit_trap_with_message(&format!(
                                    "postcondition '{}' failed",
                                    ens.raw_text
                                ));
                                self.line(&format!("{}:", ok_lbl));
                            }
                            if is_flt {
                                self.emit_load_local_flt(rslot, "xmm0");
                            } else {
                                self.emit_load_local_int(rslot, "rax");
                            }
                        }
                    }
                } else {
                    for ens in runtime_ensures {
                        let ok_lbl = self.next_label("ens_ok");
                        self.emit_expr(&ens.expr, slot_types);
                        self.ins("test rax, rax");
                        self.ins(&format!("jnz {}", ok_lbl));
                        self.emit_trap_with_message(&format!(
                            "postcondition '{}' failed",
                            ens.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("xor eax, eax");
                }
                let ret = self.current_ret_label.clone();
                self.ins(&format!("jmp {}", ret));
            }
            TStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if let Some(else_stmts) = else_body {
                    let else_lbl = self.next_label("else");
                    let end_lbl = self.next_label("endif");
                    self.emit_branch_if_false(cond, &else_lbl, slot_types);
                    for s in then_body {
                        self.emit_stmt(s, slot_types);
                    }
                    self.ins(&format!("jmp {}", end_lbl));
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
            TStmt::While {
                cond,
                invariants,
                body,
                ..
            } => {
                let start_lbl = self.next_label("while_start");
                let end_lbl = self.next_label("while_end");
                self.line(&format!("{}:", start_lbl));
                for inv in invariants {
                    if inv.runtime_check {
                        let ok_lbl = self.next_label("inv_ok");
                        self.emit_expr(&inv.expr, slot_types);
                        self.ins("test rax, rax");
                        self.ins(&format!("jnz {}", ok_lbl));
                        self.emit_trap_with_message(&format!(
                            "loop invariant '{}' failed",
                            inv.raw_text
                        ));
                        self.line(&format!("{}:", ok_lbl));
                    }
                }
                self.emit_branch_if_false(cond, &end_lbl, slot_types);
                self.loop_stack.push((start_lbl.clone(), end_lbl.clone()));
                for s in body {
                    self.emit_stmt(s, slot_types);
                }
                self.loop_stack.pop();
                self.ins(&format!("jmp {}", start_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::For {
                init,
                cond,
                step,
                invariants,
                body,
                ..
            } => {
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
                        self.ins("test rax, rax");
                        self.ins(&format!("jnz {}", ok_lbl));
                        self.emit_trap_with_message(&format!(
                            "loop invariant '{}' failed",
                            inv.raw_text
                        ));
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
                self.ins(&format!("jmp {}", cond_lbl));
                self.line(&format!("{}:", end_lbl));
            }
            TStmt::Break => {
                let (_, break_lbl) = self.loop_stack.last().expect("break outside loop").clone();
                self.ins(&format!("jmp {}", break_lbl));
            }
            TStmt::Continue => {
                let (cont_lbl, _) = self
                    .loop_stack
                    .last()
                    .expect("continue outside loop")
                    .clone();
                self.ins(&format!("jmp {}", cont_lbl));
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
