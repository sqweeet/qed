use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::Codegen;

impl Codegen {
    /// Evaluates expression: Float result in `d0`, all other results in `x0`.
    pub(super) fn emit_expr(&mut self, expr: &TExpr, slot_types: &[Type]) {
        match &expr.kind {
            TExprKind::IntLit(v) => self.emit_load_imm("x0", *v),
            TExprKind::EncodedInt(enc) => self.emit_encoded_int(*enc),
            TExprKind::FloatLit(v) => {
                self.emit_load_imm("x0", v.to_bits() as i64);
                self.ins("fmov d0, x0");
            }
            TExprKind::BoolLit(b) => self.ins(&format!("mov x0, #{}", if *b { 1 } else { 0 })),
            TExprKind::NullLit => self.ins("mov x0, #0"),
            TExprKind::StrLit(s) => {
                let lbl = self.intern_string(s);
                self.ins(&format!("adrp x0, {}@PAGE", lbl));
                self.ins(&format!("add x0, x0, {}@PAGEOFF", lbl));
            }
            TExprKind::EncryptedStr { bytes, key, step } => {
                self.emit_encrypted_str(bytes, *key, *step);
            }
            TExprKind::LoadLocal(slot) => {
                let reg = if slot_types.get(*slot) == Some(&Type::Float) {
                    "d0"
                } else {
                    "x0"
                };
                self.emit_load_local(*slot, reg);
            }
            TExprKind::Unary { op, expr: inner } => {
                self.emit_expr(inner, slot_types);
                match op {
                    UnaryOp::Neg => {
                        self.ins(if inner.ty == Type::Float {
                            "fneg d0, d0"
                        } else {
                            "neg x0, x0"
                        });
                    }
                    UnaryOp::Not => self.ins("eor x0, x0, #1"),
                    UnaryOp::BitNot => {
                        self.ins("mvn x0, x0");
                        if inner.ty == Type::U8 {
                            self.ins("and x0, x0, #255");
                        }
                    }
                }
            }
            TExprKind::Cast {
                expr: inner,
                from_ty,
                to_ty,
            } => {
                self.emit_expr(inner, slot_types);
                match (from_ty, to_ty) {
                    (Type::Int | Type::U8, Type::Float) => self.ins("scvtf d0, x0"),
                    (Type::Float, Type::Int) => self.ins("fcvtzs x0, d0"),
                    (Type::Float, Type::U8) => {
                        self.ins("fcvtzs x0, d0");
                        self.ins("and x0, x0, #255");
                    }
                    (_, Type::U8) => self.ins("and x0, x0, #255"),
                    _ => {}
                }
            }
            TExprKind::Binary {
                op,
                lhs,
                rhs,
                check_div_zero,
            } => {
                self.emit_binary(*op, lhs, rhs, *check_div_zero, slot_types);
            }
            TExprKind::Call {
                target_sym,
                args,
                ret_is_i32,
                runtime_requires,
                ..
            } => {
                for (req_expr, msg) in runtime_requires {
                    let ok_lbl = self.next_label("req_ok");
                    self.emit_expr(req_expr, slot_types);
                    self.ins(&format!("cbnz x0, {}", ok_lbl));
                    self.emit_trap_with_message(msg);
                    self.line(&format!("{}:", ok_lbl));
                }

                // Fast path: single-argument call needs zero stack pushes!
                if args.len() == 1 {
                    self.emit_expr(&args[0], slot_types);
                    self.ins(&format!("bl {}", target_sym));
                    if *ret_is_i32 {
                        self.ins("sxtw x0, w0");
                    }
                    return;
                }

                let mut reg_plan = Vec::with_capacity(args.len());
                let (mut int_idx, mut flt_idx) = (0usize, 0usize);
                for arg in args {
                    self.emit_expr(arg, slot_types);
                    if arg.ty == Type::Float {
                        self.ins("str d0, [sp, #-16]!");
                        reg_plan.push((true, flt_idx));
                        flt_idx += 1;
                    } else {
                        self.ins("str x0, [sp, #-16]!");
                        reg_plan.push((false, int_idx));
                        int_idx += 1;
                    }
                }
                for &(is_flt, idx) in reg_plan.iter().rev() {
                    self.ins(&format!(
                        "ldr {}{}, [sp], #16",
                        if is_flt { "d" } else { "x" },
                        idx
                    ));
                }
                self.ins(&format!("bl {}", target_sym));
                if *ret_is_i32 {
                    self.ins("sxtw x0, w0");
                }
            }
            TExprKind::IndexLoad {
                base,
                index,
                elem_ty,
                is_slice,
                check_bounds,
            } => {
                self.emit_expr(base, slot_types);
                self.ins("str x0, [sp, #-16]!");
                self.emit_expr(index, slot_types);
                self.ins("ldr x1, [sp], #16");
                if *is_slice {
                    if *check_bounds {
                        let ok_lbl = self.next_label("bnd_ok");
                        self.ins("ldr x10, [x1, #8]");
                        self.ins("cmp x0, x10");
                        self.ins(&format!("b.lo {}", ok_lbl));
                        self.emit_trap_with_message("array index out of bounds");
                        self.line(&format!("{}:", ok_lbl));
                    }
                    self.ins("ldr x1, [x1]"); // data ptr
                }
                if *elem_ty == Type::U8 {
                    self.ins("add x9, x1, x0");
                    self.ins("ldrb w0, [x9]");
                } else {
                    self.ins("add x9, x1, x0, lsl #3");
                    self.ins(if *elem_ty == Type::Float {
                        "ldr d0, [x9]"
                    } else {
                        "ldr x0, [x9]"
                    });
                }
            }
            TExprKind::FieldLoad {
                base,
                offset,
                field_ty,
            } => {
                self.emit_expr(base, slot_types);
                if *offset > 0 {
                    if *offset <= 4095 {
                        self.ins(&format!("add x9, x0, #{}", offset));
                    } else {
                        self.emit_load_imm("x10", *offset as i64);
                        self.ins("add x9, x0, x10");
                    }
                } else {
                    self.ins("mov x9, x0");
                }
                self.ins(if *field_ty == Type::Float {
                    "ldr d0, [x9]"
                } else {
                    "ldr x0, [x9]"
                });
            }
            TExprKind::SliceLen { slice } => {
                self.emit_expr(slice, slot_types);
                self.ins("ldr x0, [x0, #8]");
            }
            TExprKind::SlicePtr { slice } => {
                self.emit_expr(slice, slot_types);
                self.ins("ldr x0, [x0]");
            }
            TExprKind::NewArray { elem_ty, len } => {
                self.emit_expr(len, slot_types);
                self.ins(&format!("mov x1, #{}", elem_ty.elem_size_bytes()));
                self.ins("bl _calloc");
            }
            TExprKind::MakeSlice { elem_ty, len } => {
                self.emit_expr(len, slot_types);
                self.ins("str x0, [sp, #-16]!"); // save len
                self.ins(&format!("mov x1, #{}", elem_ty.elem_size_bytes()));
                self.ins("bl _calloc");
                self.ins("str x0, [sp, #-16]!"); // save data ptr
                self.ins("mov x0, #1");
                self.ins("mov x1, #16");
                self.ins("bl _calloc"); // header { data, len }
                self.ins("ldr x1, [sp], #16"); // data
                self.ins("ldr x2, [sp], #16"); // len
                self.ins("str x1, [x0]");
                self.ins("str x2, [x0, #8]");
            }
            TExprKind::ArrayLit { elem_ty, elems } => {
                let n = elems.len() as i64;
                let stride = elem_ty.elem_size_bytes() as i64;
                self.emit_load_imm("x0", n.max(1));
                self.ins(&format!("mov x1, #{}", stride));
                self.ins("bl _calloc");
                self.ins("str x0, [sp, #-16]!"); // save data ptr

                for (i, e) in elems.iter().enumerate() {
                    self.emit_expr(e, slot_types);
                    self.ins("ldr x9, [sp]");
                    let off = (i as i64) * stride;
                    if off > 0 {
                        if off <= 4095 {
                            self.ins(&format!("add x9, x9, #{}", off));
                        } else {
                            self.emit_load_imm("x10", off);
                            self.ins("add x9, x9, x10");
                        }
                    }
                    if *elem_ty == Type::U8 {
                        self.ins("strb w0, [x9]");
                    } else if *elem_ty == Type::Float {
                        self.ins("str d0, [x9]");
                    } else {
                        self.ins("str x0, [x9]");
                    }
                }

                self.ins("mov x0, #1");
                self.ins("mov x1, #16");
                self.ins("bl _calloc");
                self.ins("ldr x1, [sp], #16"); // data ptr
                self.emit_load_imm("x2", n);
                self.ins("str x1, [x0]");
                self.ins("str x2, [x0, #8]");
            }
            TExprKind::NewStruct {
                size_bytes,
                field_inits,
            } => {
                self.ins("mov x0, #1");
                self.emit_load_imm("x1", *size_bytes as i64);
                self.ins("bl _calloc");
                self.ins("str x0, [sp, #-16]!");
                for (offset, fty, fexpr) in field_inits {
                    self.emit_expr(fexpr, slot_types);
                    self.ins("ldr x9, [sp]");
                    if *offset > 0 {
                        if *offset <= 4095 {
                            self.ins(&format!("add x9, x9, #{}", offset));
                        } else {
                            self.emit_load_imm("x10", *offset as i64);
                            self.ins("add x9, x9, x10");
                        }
                    }
                    self.ins(if *fty == Type::Float {
                        "str d0, [x9]"
                    } else {
                        "str x0, [x9]"
                    });
                }
                self.ins("ldr x0, [sp], #16");
            }
            TExprKind::BuiltinFree { ptr_expr, is_slice } => {
                self.emit_expr(ptr_expr, slot_types);
                if *is_slice {
                    let skip_lbl = self.next_label("free_skip");
                    self.ins(&format!("cbz x0, {}", skip_lbl));
                    self.ins("str x0, [sp, #-16]!");
                    self.ins("ldr x0, [x0]");
                    self.ins("bl _free");
                    self.ins("ldr x0, [sp], #16");
                    self.ins("bl _free");
                    self.line(&format!("{}:", skip_lbl));
                } else {
                    self.ins("bl _free");
                }
            }
            TExprKind::BuiltinPrint { newline, args } => {
                self.emit_print(*newline, args, slot_types);
            }
        }
    }

    fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &TExpr,
        rhs: &TExpr,
        check_div_zero: bool,
        slot_types: &[Type],
    ) {
        if op == BinOp::And {
            let end_lbl = self.next_label("and_end");
            self.emit_expr(lhs, slot_types);
            self.ins(&format!("cbz x0, {}", end_lbl));
            self.emit_expr(rhs, slot_types);
            self.line(&format!("{}:", end_lbl));
            return;
        }
        if op == BinOp::Or {
            let end_lbl = self.next_label("or_end");
            self.emit_expr(lhs, slot_types);
            self.ins(&format!("cbnz x0, {}", end_lbl));
            self.emit_expr(rhs, slot_types);
            self.line(&format!("{}:", end_lbl));
            return;
        }

        if lhs.ty == Type::Float {
            self.emit_expr(lhs, slot_types);
            self.ins("str d0, [sp, #-16]!");
            self.emit_expr(rhs, slot_types);
            self.ins("ldr d1, [sp], #16");
            match op {
                BinOp::Add => self.ins("fadd d0, d1, d0"),
                BinOp::Sub => self.ins("fsub d0, d1, d0"),
                BinOp::Mul => self.ins("fmul d0, d1, d0"),
                BinOp::Div => self.ins("fdiv d0, d1, d0"),
                BinOp::Eq => { self.ins("fcmp d1, d0"); self.ins("cset x0, eq"); }
                BinOp::Neq => { self.ins("fcmp d1, d0"); self.ins("cset x0, ne"); }
                BinOp::Lt => { self.ins("fcmp d1, d0"); self.ins("cset x0, mi"); }
                BinOp::Lte => { self.ins("fcmp d1, d0"); self.ins("cset x0, ls"); }
                BinOp::Gt => { self.ins("fcmp d1, d0"); self.ins("cset x0, gt"); }
                BinOp::Gte => { self.ins("fcmp d1, d0"); self.ins("cset x0, ge"); }
                _ => unreachable!(),
            }
            return;
        }

        // Fast path 1: integer binary op with small immediate RHS (no stack push/pop!)
        if lhs.ty == Type::Int {
            if let TExprKind::IntLit(imm) = rhs.kind {
                if (0..=4095).contains(&imm) {
                    match op {
                        BinOp::Add => {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("add x0, x0, #{}", imm));
                            return;
                        }
                        BinOp::Sub => {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("sub x0, x0, #{}", imm));
                            return;
                        }
                        BinOp::Shl if imm < 64 => {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("lsl x0, x0, #{}", imm));
                            return;
                        }
                        BinOp::Shr if imm < 64 => {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("asr x0, x0, #{}", imm));
                            return;
                        }
                        BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                            self.emit_expr(lhs, slot_types);
                            self.ins(&format!("cmp x0, #{}", imm));
                            let cond = match op {
                                BinOp::Eq => "eq",
                                BinOp::Neq => "ne",
                                BinOp::Lt => "lt",
                                BinOp::Lte => "le",
                                BinOp::Gt => "gt",
                                BinOp::Gte => "ge",
                                _ => unreachable!(),
                            };
                            self.ins(&format!("cset x0, {}", cond));
                            return;
                        }
                        _ => {}
                    }
                }
            }

            // Fast path 2: RHS is a local variable (load directly into x1 — no stack!)
            if let TExprKind::LoadLocal(rslot) = rhs.kind {
                if matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::BitXor
                        | BinOp::Eq
                        | BinOp::Neq
                        | BinOp::Lt
                        | BinOp::Lte
                        | BinOp::Gt
                        | BinOp::Gte
                ) {
                    self.emit_expr(lhs, slot_types);
                    self.emit_load_local(rslot, "x1");
                    match op {
                        BinOp::Add => self.ins("add x0, x0, x1"),
                        BinOp::Sub => self.ins("sub x0, x0, x1"),
                        BinOp::Mul => self.ins("mul x0, x0, x1"),
                        BinOp::BitAnd => self.ins("and x0, x0, x1"),
                        BinOp::BitOr => self.ins("orr x0, x0, x1"),
                        BinOp::BitXor => self.ins("eor x0, x0, x1"),
                        BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                            self.ins("cmp x0, x1");
                            let cond = match op {
                                BinOp::Eq => "eq",
                                BinOp::Neq => "ne",
                                BinOp::Lt => "lt",
                                BinOp::Lte => "le",
                                BinOp::Gt => "gt",
                                BinOp::Gte => "ge",
                                _ => unreachable!(),
                            };
                            self.ins(&format!("cset x0, {}", cond));
                        }
                        _ => unreachable!(),
                    }
                    return;
                }
            }
        }

        self.emit_expr(lhs, slot_types);
        self.ins("str x0, [sp, #-16]!");
        self.emit_expr(rhs, slot_types);
        self.ins("ldr x1, [sp], #16");

        if lhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
            self.ins("bl _strcmp");
            self.ins("cmp w0, #0");
            self.ins(if op == BinOp::Eq { "cset x0, eq" } else { "cset x0, ne" });
            return;
        }

        if check_div_zero && matches!(op, BinOp::Div | BinOp::Mod) {
            let ok_lbl = self.next_label("div_ok");
            self.ins(&format!("cbnz x0, {}", ok_lbl));
            self.emit_trap_with_message("division by zero");
            self.line(&format!("{}:", ok_lbl));
        }

        match op {
            BinOp::Add => self.ins("add x0, x1, x0"),
            BinOp::Sub => self.ins("sub x0, x1, x0"),
            BinOp::Mul => self.ins("mul x0, x1, x0"),
            BinOp::Div => self.ins("sdiv x0, x1, x0"),
            BinOp::Mod => {
                self.ins("sdiv x2, x1, x0");
                self.ins("msub x0, x2, x0, x1");
            }
            BinOp::BitAnd => self.ins("and x0, x1, x0"),
            BinOp::BitOr => self.ins("orr x0, x1, x0"),
            BinOp::BitXor => self.ins("eor x0, x1, x0"),
            BinOp::Shl => self.ins("lsl x0, x1, x0"),
            BinOp::Shr => {
                self.ins(if lhs.ty == Type::U8 {
                    "lsr x0, x1, x0"
                } else {
                    "asr x0, x1, x0"
                });
            }
            BinOp::Eq => { self.ins("cmp x1, x0"); self.ins("cset x0, eq"); }
            BinOp::Neq => { self.ins("cmp x1, x0"); self.ins("cset x0, ne"); }
            BinOp::Lt => { self.ins("cmp x1, x0"); self.ins("cset x0, lt"); }
            BinOp::Lte => { self.ins("cmp x1, x0"); self.ins("cset x0, le"); }
            BinOp::Gt => { self.ins("cmp x1, x0"); self.ins("cset x0, gt"); }
            BinOp::Gte => { self.ins("cmp x1, x0"); self.ins("cset x0, ge"); }
            BinOp::And | BinOp::Or => unreachable!(),
        }

        if lhs.ty == Type::U8
            && matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr
            )
        {
            self.ins("and x0, x0, #255");
        }
    }

    fn emit_print(&mut self, newline: bool, args: &[TExpr], slot_types: &[Type]) {
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.ins("mov x0, #32");
                self.ins("bl _putchar");
            }
            self.emit_expr(arg, slot_types);
            match arg.ty {
                Type::Int | Type::U8 | Type::Enum(_, _) => {
                    self.uses_fmt_int = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_int@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_int@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Float => {
                    self.uses_fmt_flt = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str d0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_flt@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_flt@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Str => {
                    self.uses_fmt_str = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_str@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_str@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Null => {
                    self.uses_fmt_ptr = true;
                    self.ins("sub sp, sp, #16");
                    self.ins("str x0, [sp]");
                    self.ins("adrp x0, Lqed_fmt_ptr@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_ptr@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Bool => {
                    self.uses_fmt_str = true;
                    self.uses_bool_strs = true;
                    self.ins("adrp x1, Lqed_true@PAGE");
                    self.ins("add x1, x1, Lqed_true@PAGEOFF");
                    self.ins("adrp x2, Lqed_false@PAGE");
                    self.ins("add x2, x2, Lqed_false@PAGEOFF");
                    self.ins("cmp x0, #0");
                    self.ins("csel x1, x1, x2, ne");
                    self.ins("sub sp, sp, #16");
                    self.ins("str x1, [sp]");
                    self.ins("adrp x0, Lqed_fmt_str@PAGE");
                    self.ins("add x0, x0, Lqed_fmt_str@PAGEOFF");
                    self.ins("bl _printf");
                    self.ins("add sp, sp, #16");
                }
                Type::Void | Type::CInt32 | Type::Struct(_, _) => unreachable!(),
            }
        }
        if newline {
            self.ins("mov x0, #10");
            self.ins("bl _putchar");
        }
    }
}
