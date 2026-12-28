//! Expression lowering.
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::names::{c_string, func_name};
use super::value::Val;
use super::CGen;

pub(super) fn int_lit(v: i64) -> String {
    match v {
        i64::MIN => "(-9223372036854775807LL-1)".into(),
        v if v < 0 => format!("({v}LL)"),
        v => format!("{v}LL"),
    }
}

fn float_lit(v: f64) -> String {
    if v.is_nan() {
        "__builtin_nan(\"\")".into()
    } else if v.is_infinite() {
        if v > 0.0 { "__builtin_inf()" } else { "(-__builtin_inf())" }.into()
    } else {
        // Rust prints the shortest decimal that reads back to the same value.
        format!("({v:?})")
    }
}

impl CGen<'_> {
    pub(super) fn expr(&mut self, e: &TExpr) -> Val {
        let v = self.lower(e);
        // The text of an inline struct is a place that callers may address.
        if self.is_agg(&e.ty) { v } else { self.shorten(v, &e.ty) }
    }

    fn lower(&mut self, e: &TExpr) -> Val {
        match &e.kind {
            TExprKind::IntLit(v) => Val::atom(int_lit(*v)),
            TExprKind::FloatLit(v) => Val::atom(float_lit(*v)),
            TExprKind::BoolLit(b) => Val::atom(if *b { "1" } else { "0" }),
            TExprKind::NullLit => Val {
                parts: matches!(e.ty, Type::Slice(_)).then(|| ("((void *)0)".into(), "0LL".into())),
                ..Val::atom("((void *)0)")
            },
            TExprKind::StrLit(s) => Val::atom(format!("((void *){})", c_string(s))),
            TExprKind::EncodedInt(_) | TExprKind::EncryptedStr { .. } => {
                unreachable!("--safe builds use the assembly backends")
            }
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => self.local(*slot),
            TExprKind::Unary { op, expr } => self.unary(*op, expr),
            TExprKind::Cast { expr, from_ty, to_ty } => self.cast(expr, from_ty, to_ty),
            TExprKind::Binary { op, lhs, rhs, check_div_zero } => self.binary(*op, lhs, rhs, *check_div_zero),
            TExprKind::FuncRef { target_sym } => self.func_ref(target_sym),
            TExprKind::Call { target_sym, callee_key, args, runtime_requires, .. } => {
                for (cond, message) in runtime_requires {
                    let c = self.expr(cond);
                    self.violation_unless(&c.s, message);
                }
                self.call(target_sym, callee_key, args, &e.ty)
            }
            TExprKind::CallIndirect { callee, args } => self.call_indirect(callee, args, &e.ty),
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds } => {
                let mut v = self.seq(&[base, index]);
                let (i, b) = (v.pop().unwrap(), v.pop().unwrap());
                let place = self.index_place(b, &base.ty, i, elem_ty, *is_slice, *check_bounds);
                let s = if *elem_ty == Type::Bool { Self::loaded(elem_ty, place) } else { place };
                Val::text(s, true)
            }
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let b = self.object(base);
                let place = self.field(&b.s, *offset, field_ty);
                Val::text(Self::loaded(field_ty, place), true)
            }
            TExprKind::SliceLen { slice } => {
                let v = self.expr(slice);
                // A header behind a pointer may be freed by a later sibling.
                let volatile = v.parts.is_none();
                let (_, n) = self.slice_parts(v, &slice.ty);
                Val { volatile, ..Val::atom(n) }
            }
            TExprKind::SlicePtr { slice } => {
                let v = self.expr(slice);
                let volatile = v.parts.is_none();
                let (p, _) = self.slice_parts(v, &slice.ty);
                Val { volatile, ..Val::atom(p) }
            }
            TExprKind::StrLen { expr } => {
                let v = self.expr(expr);
                Val::text(format!("((i64)strlen({}))", v.s), true)
            }
            TExprKind::StrBuild { parts, arena_slot } => self.str_build(parts, *arena_slot),
            TExprKind::NewArray { elem_ty, len, check_non_neg, arena_slot } => {
                let n = self.length(len, *check_non_neg);
                let stride = elem_ty.size_bytes_with(self.layouts);
                Val::atom(self.array(&n, stride, *arena_slot))
            }
            TExprKind::MakeSlice { elem_ty, len, check_non_neg, arena_slot } => {
                let n = self.length(len, *check_non_neg);
                let stride = elem_ty.size_bytes_with(self.layouts);
                let data = self.array(&n, stride, *arena_slot);
                self.slice(data, n, *arena_slot)
            }
            TExprKind::ArrayLit { elem_ty, elems, arena_slot } => self.array_lit(elem_ty, elems, *arena_slot),
            TExprKind::NewStruct { size_bytes, field_inits, arena_slot, .. } => {
                self.new_struct(&e.ty, *size_bytes, field_inits, *arena_slot)
            }
            TExprKind::BuiltinFree { ptr_expr, is_slice } => {
                let v = self.expr(ptr_expr);
                let f = if *is_slice { "qed_slice_free" } else { "free" };
                self.line(&format!("{f}({});", v.s));
                Val::atom("")
            }
            TExprKind::BuiltinPrint { newline, args } => {
                self.print(*newline, args);
                Val::atom("")
            }
        }
    }

    fn func_ref(&mut self, target_sym: &str) -> Val {
        let ext = self.registry.values().find(|f| f.is_extern && f.target_sym == target_sym);
        let name = match ext {
            Some(f) => self.extern_name(f),
            None => func_name(target_sym),
        };
        Val::atom(format!("((void *){name})"))
    }

    fn print(&mut self, newline: bool, args: &[TExpr]) {
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.line("putchar(32);");
            }
            let s = self.expr(arg).s;
            self.line(&match arg.ty {
                Type::Int | Type::U8 | Type::Enum(_, _) => format!("printf(\"%lld\", (i64){s});"),
                Type::Float => format!("printf(\"%.6g\", {s});"),
                Type::Str => format!("printf(\"%s\", (const char *){s});"),
                Type::Bool => format!("printf(\"%s\", {s} ? \"true\" : \"false\");"),
                _ => format!("printf(\"%p\", (void *){s});"),
            });
        }
        if newline {
            self.line("putchar(10);");
        }
    }
}
