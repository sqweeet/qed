//! Lowered values: when to keep text, when to store it in a temporary, and
//! how memory is addressed.
use crate::sema::effects::has_effects;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::names::c_string;
use super::CGen;

/// Longer text goes to a temporary. It bounds the nesting of parentheses,
/// which clang limits, and keeps generation linear on huge expressions.
const MAX_TEXT: usize = 400;

/// A lowered expression: C text without side effects.
#[derive(Clone)]
pub(super) struct Val {
    pub s: String,
    /// Reads memory another expression could write, so it must be captured
    /// before any later call in the same QED expression.
    pub volatile: bool,
    /// A name or a literal: free to repeat.
    pub atom: bool,
    /// Known data pointer and length of a slice.
    pub parts: Option<(String, String)>,
}

impl Val {
    pub fn atom(s: impl Into<String>) -> Self {
        Val { s: s.into(), volatile: false, atom: true, parts: None }
    }

    pub fn text(s: impl Into<String>, volatile: bool) -> Self {
        Val { s: s.into(), volatile, atom: false, parts: None }
    }
}

impl CGen<'_> {
    pub(super) fn spill(&mut self, v: &Val, ty: &Type) -> Val {
        let t = self.temp();
        let c = self.ctype(ty);
        self.line(&format!("{c} {t} = {};", v.s));
        Val { parts: v.parts.clone(), ..Val::atom(t) }
    }

    pub(super) fn to_atom(&mut self, v: Val, ty: &Type) -> Val {
        if v.atom { v } else { self.spill(&v, ty) }
    }

    pub(super) fn shorten(&mut self, v: Val, ty: &Type) -> Val {
        if v.atom || v.s.len() <= MAX_TEXT { v } else { self.spill(&v, ty) }
    }

    /// Evaluates siblings left to right, capturing memory reads that a later
    /// sibling could change.
    pub(super) fn seq(&mut self, es: &[&TExpr]) -> Vec<Val> {
        let mut out = Vec::with_capacity(es.len());
        for (i, e) in es.iter().enumerate() {
            let v = self.expr(e);
            out.push(self.keep(v, &e.ty, es[i + 1..].iter().any(|n| has_effects(n))));
        }
        out
    }

    pub(super) fn keep(&mut self, v: Val, ty: &Type, effects_follow: bool) -> Val {
        if v.volatile && effects_follow { self.spill(&v, ty) } else { v }
    }

    pub(super) fn local(&self, slot: usize) -> Val {
        let name = &self.slot_names[slot];
        let ty = &self.slot_types[slot];
        Val {
            parts: matches!(ty, Type::Slice(_)).then(|| (format!("{name}_p"), format!("{name}_n"))),
            // A method can change an inline struct through its address.
            volatile: self.is_agg(ty),
            ..Val::atom(name)
        }
    }

    /// Data pointer and length text of a slice value.
    pub(super) fn slice_parts(&mut self, v: Val, ty: &Type) -> (String, String) {
        if let Some(parts) = v.parts {
            return parts;
        }
        let h = self.to_atom(v, ty).s;
        (format!("{h}->p"), format!("{h}->n"))
    }

    pub(super) fn trap_unless(&mut self, cond: &str, message: &str) {
        let text = c_string(&format!("{message}\n"));
        self.line(&format!("if (!QLIKELY({cond})) qed_die({text});"));
    }

    pub(super) fn violation_unless(&mut self, cond: &str, message: &str) {
        self.trap_unless(cond, &format!("RUNTIME CONTRACT VIOLATION: {message}"));
    }

    /// Element of a slice. Only bytes are packed; a bool takes eight.
    pub(super) fn slice_element(&mut self, data: &str, index: &str, elem: &Type) -> String {
        let c = match elem {
            _ if self.is_agg(elem) => self.ctype(elem),
            Type::U8 => "u8".into(),
            Type::Int | Type::Bool | Type::Enum(_, _) => "eint".into(),
            Type::Float => "edouble".into(),
            Type::Slice(_) => "erow".into(),
            _ => "eptr".into(),
        };
        format!("(({c} *)({data}))[{index}]")
    }

    /// Element behind a raw pointer, which other types may view as well.
    fn raw_element(&mut self, data: &str, index: &str, elem: &Type) -> String {
        let c = if *elem == Type::U8 { "u8".into() } else { self.field_type(elem) };
        format!("(({c} *)({data}))[{index}]")
    }

    /// Every scalar field occupies eight bytes.
    fn field_type(&mut self, ty: &Type) -> String {
        if self.is_agg(ty) {
            return self.ctype(ty);
        }
        match ty {
            Type::Float => "mdouble",
            Type::Int | Type::U8 | Type::Bool | Type::Enum(_, _) => "many",
            _ => "mptr",
        }
        .into()
    }

    pub(super) fn field(&mut self, base: &str, offset: usize, ty: &Type) -> String {
        let c = self.field_type(ty);
        if offset == 0 {
            format!("(*({c} *)({base}))")
        } else {
            format!("(*({c} *)((char *)({base}) + {offset}))")
        }
    }

    /// Value of an eight-byte memory cell.
    pub(super) fn loaded(ty: &Type, lvalue: String) -> String {
        match ty {
            Type::Bool => format!("({lvalue} != 0)"),
            Type::U8 => format!("((u8){lvalue})"),
            _ => lvalue,
        }
    }

    pub(super) fn index_place(
        &mut self, base: Val, base_ty: &Type, index: Val, elem: &Type, is_slice: bool, check: bool,
    ) -> String {
        if !is_slice {
            return self.raw_element(&base.s, &index.s, elem);
        }
        let (data, len) = self.slice_parts(base, base_ty);
        let index = if check { self.to_atom(index, &Type::Int) } else { index };
        if check {
            self.violation_unless(&format!("(u64){} < (u64){len}", index.s), "array index out of bounds");
        }
        self.slice_element(&data, &index.s, elem)
    }

    /// Address of the object a field belongs to: a pointer value, or the
    /// place of an inline struct. Never the address of a copy of the latter.
    pub(super) fn object(&mut self, base: &TExpr) -> Val {
        if !self.is_agg(&base.ty) {
            return self.expr(base);
        }
        let v = match &base.kind {
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
                Val::text(format!("(&{})", self.slot_names[*slot]), false)
            }
            TExprKind::FieldLoad { base, offset, .. } => {
                let b = self.object(base);
                Val::text(format!("((char *)({}) + {offset})", b.s), b.volatile)
            }
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds } => {
                let mut v = self.seq(&[base, index]);
                let (i, b) = (v.pop().unwrap(), v.pop().unwrap());
                let volatile = b.volatile || i.volatile || b.parts.is_none();
                let place = self.index_place(b, &base.ty, i, elem_ty, *is_slice, *check_bounds);
                Val::text(format!("(&{place})"), volatile)
            }
            _ => {
                let v = self.expr(base);
                let v = self.to_atom(v, &base.ty);
                Val::text(format!("(&{})", v.s), false)
            }
        };
        self.shorten(v, &Type::Ptr)
    }
}
