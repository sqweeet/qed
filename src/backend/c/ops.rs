//! Operators and casts.
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::value::Val;
use super::CGen;

impl CGen<'_> {
    pub(super) fn unary(&mut self, op: UnaryOp, expr: &TExpr) -> Val {
        let v = self.expr(expr);
        let s = match op {
            UnaryOp::Neg => format!("(-{})", v.s),
            UnaryOp::Not => format!("(!{})", v.s),
            UnaryOp::BitNot if expr.ty == Type::U8 => format!("((u8)~{})", v.s),
            UnaryOp::BitNot => format!("(~{})", v.s),
        };
        Val::text(s, v.volatile)
    }

    pub(super) fn cast(&mut self, expr: &TExpr, from: &Type, to: &Type) -> Val {
        // The address of an inline struct: a receiver, or a place saved for later.
        if self.is_agg(from) && !self.is_agg(to) {
            return self.object(expr);
        }
        let v = self.expr(expr);
        let is_number = from.is_integer() || matches!(from, Type::Bool | Type::Enum(_, _));
        let s = match (from, to) {
            _ if from == to => return v,
            (Type::Float, Type::Int) => format!("qed_f2i({})", v.s),
            (Type::Float, _) if to.is_u64() => format!("qed_f2u({})", v.s),
            (_, Type::Float | Type::F32) if from.is_u64() => format!("(({})(u64){})", self.ctype(to), v.s),
            (Type::Float, Type::U8) => format!("((u8)qed_f2i({}))", v.s),
            (_, Type::Float | Type::F32 | Type::Narrow(_)) => format!("(({}){})", self.ctype(to), v.s),
            (_, Type::Bool) => format!("({} != 0)", v.s),
            (_, Type::U8) => format!("((u8)(i64){})", v.s),
            (_, Type::Int | Type::Enum(_, _)) => format!("((i64){})", v.s),
            _ if is_number => format!("((void *)(i64){})", v.s),
            _ => return v,
        };
        Val::text(s, v.volatile)
    }

    /// `&&` and `||`. The right side only runs when it decides the result.
    fn short_circuit(&mut self, op: BinOp, lhs: &TExpr, rhs: &TExpr) -> Val {
        let l = self.expr(lhs);
        let outer = std::mem::take(&mut self.out);
        let r = self.expr(rhs);
        let inner = std::mem::replace(&mut self.out, outer);
        if inner.is_empty() {
            let c = if op == BinOp::And { "&&" } else { "||" };
            return Val::text(format!("({} {c} {})", l.s, r.s), l.volatile || r.volatile);
        }
        let t = self.spill(&l, &Type::Bool);
        let not = if op == BinOp::And { "" } else { "!" };
        self.line(&format!("if ({not}{}) {{", t.s));
        self.out.push_str(&inner);
        self.line(&format!("{} = {}; }}", t.s, r.s));
        t
    }

    pub(super) fn binary(&mut self, op: BinOp, lhs: &TExpr, rhs: &TExpr, check_zero: bool) -> Val {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.short_circuit(op, lhs, rhs);
        }
        let mut v = self.seq(&[lhs, rhs]);
        let (mut r, l) = (v.pop().unwrap(), v.pop().unwrap());
        let volatile = l.volatile || r.volatile;
        if check_zero && op.divides() && !lhs.ty.is_float() {
            r = self.to_atom(r, &rhs.ty);
            self.violation_unless(&format!("{} != 0", r.s), "division by zero");
        }
        let (l, r) = (l.s, r.s);
        if lhs.ty == Type::Str && rhs.ty == Type::Str && matches!(op, BinOp::Eq | BinOp::Neq) {
            let c = if op == BinOp::Eq { "==" } else { "!=" };
            return Val::text(format!("(qed_strcmp({l}, {r}) {c} 0)"), true);
        }
        let byte = lhs.ty == Type::U8;
        // Only a divisor of -1 can overflow, and zero is checked above.
        let safe_divisor = byte || matches!(rhs.kind, TExprKind::IntLit(k) if k != 0 && k != -1);
        let s = match op {
            BinOp::Div if !safe_divisor && !lhs.ty.is_float() => format!("qed_div({l}, {r})"),
            BinOp::Mod if !safe_divisor => format!("qed_mod({l}, {r})"),
            BinOp::UShr => format!("((i64)((u64){l} >> ({r} & 63)))"),
            BinOp::UDiv | BinOp::UMod => format!("((i64)((u64){l} {} (u64){r}))", operator(op)),
            BinOp::ULt | BinOp::ULte | BinOp::UGt | BinOp::UGte => format!("((u64){l} {} (u64){r})", operator(op)),
            BinOp::Shl => format!("qed_shl({l}, {r})"),
            BinOp::Shr => format!("qed_shr({l}, {r})"),
            _ => format!("({l} {} {r})", operator(op)),
        };
        Val::text(if byte && !op.compares() { format!("((u8){s})") } else { s }, volatile)
    }
}

fn operator(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div | BinOp::UDiv => "/",
        BinOp::Mod | BinOp::UMod => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr | BinOp::UShr => ">>",
        BinOp::Eq => "==",
        BinOp::Neq => "!=",
        BinOp::Lt | BinOp::ULt => "<",
        BinOp::Lte | BinOp::ULte => "<=",
        BinOp::Gt | BinOp::UGt => ">",
        BinOp::Gte | BinOp::UGte => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}
