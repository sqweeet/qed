//! Inline arrays, `T[16]` in an `extern struct`. `h.data[i]` calls `get` and
//! `h.data[i] = x` calls `set`, which have the check of the index in their
//! contracts. See `syntax/array.rs`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::effects::has_effects;
use crate::sema::ir::*;
use crate::syntax::array::array_len;
use crate::syntax::ast::*;

use super::index::load;
use super::FnChecker;

/// Names that a program cannot write.
const ITEMS: &str = "items of the array";
const AT: &str = "position in the array";

impl FnChecker<'_> {
    /// The type and the number of the elements of an inline array.
    pub(super) fn array_layout(&self, ty: &Type) -> Option<(Type, usize)> {
        let Type::Struct(Some(_), name) = ty else { return None };
        let len = array_len(name)?;
        let (_, elem, _) = ty.struct_layout(self.struct_layouts)?.fields.first()?;
        Some((elem.clone(), len))
    }

    /// Is there an inline array in a value of this type?
    pub(super) fn holds_array(&self, ty: &Type) -> bool {
        self.array_layout(ty).is_some()
            || matches!(ty, Type::Struct(..))
                && ty.struct_layout(self.struct_layouts).is_some_and(|l| l.fields.iter().any(|(_, ty, _)| self.holds_array(ty)))
    }

    /// `h.data.len` and `h.data.ptr`.
    pub(super) fn array_property(&self, array: TExpr, field: &str, span: Span) -> Result<TExpr, CompileError> {
        match (field, self.array_layout(&array.ty)) {
            ("len", Some((_, len))) if !has_effects(&array) => {
                Ok(TExpr { kind: TExprKind::IntLit(len as i64), ty: Type::Int, span })
            }
            ("len", _) => self.container_call("count", vec![array], span),
            ("ptr", _) => {
                let mut array = array;
                if !self.reach_in_place(&mut array)? {
                    return Err(self.err("E0301", span, "this would be the address of a temporary copy")
                        .with_hint("give the struct a name first: `let h = ...;`"));
                }
                self.container_call("raw", vec![array], span)
            }
            _ => Err(self
                .err("E0313", span, format!("the inline array '{}' has no property '{field}'", array.ty))
                .with_hint("it has `[i]`, `len`, `ptr` and `for`; `data[..]` copies it into a slice, which has more")),
        }
    }

    /// Finds the array itself for `h.rows[i].cells[j] = x`, not a copy of it.
    pub(super) fn reach_array(&self, array: &mut TExpr) -> Result<(), CompileError> {
        if self.array_layout(&array.ty).is_none() || self.reach_in_place(array)? {
            return Ok(());
        }
        Err(self.err("E0301", array.span, "this would change an element of a temporary copy")
            .with_hint("name the copy with `let`, or write to the place it came from"))
    }

    /// The element of an array in place, given what `get` was called with.
    pub(super) fn array_element(&self, args: Vec<TExpr>, span: Span) -> Result<Option<TExpr>, CompileError> {
        let [mut array, index] = <[TExpr; 2]>::try_from(args).expect("the array and an index");
        let (elem, _) = self.array_layout(&array.ty).expect("an inline array");
        if !self.reach_in_place(&mut array)? {
            return Ok(None);
        }
        let ty = array.ty.clone();
        let base = self.container_call("raw", vec![array], span)?;
        let index = self.container_method(&ty, "bound", vec![index], span)?;
        Ok(Some(load(base, index, elem, false, span)))
    }

    /// `[1, 2, 3]` where an array of three elements is expected.
    pub(super) fn check_array_value(&mut self, elems: &[Expr], ty: &Type, span: Span) -> Result<TExpr, CompileError> {
        let (elem, len) = self.array_layout(ty).expect("an inline array");
        if elems.len() != len {
            let count = elems.len();
            return Err(self
                .err("E0301", span, format!("'{ty}' needs {len} elements, found {count}"))
                .with_hint(format!("`[0; {len}]` repeats a value")));
        }
        let TExprKind::ArrayLit { elems, .. } = self.check_array(elems, Some(&elem), span)?.kind else {
            unreachable!("a list");
        };
        let layout = ty.struct_layout(self.struct_layouts).expect("the struct of the array");
        let field_inits = layout.fields.iter().zip(elems).map(|((_, ty, at), value)| (*at, ty.clone(), value)).collect();
        let (struct_key, size_bytes) = (layout.canonical_key.clone(), layout.size_bytes);
        Ok(TExpr { kind: TExprKind::NewStruct { struct_key, size_bytes, field_inits, arena_slot: None }, ty: ty.clone(), span })
    }

    /// `{ let items = h.data; for at in 0..16 { let x = items[at]; { ... } } }`
    pub(super) fn check_for_array(
        &mut self,
        (index, var): (Option<&str>, &str),
        iter: &Expr,
        len: usize,
        invariants: &[ContractClause],
        body: &Block,
        span: Span,
    ) -> Result<TStmt, CompileError> {
        let expr = |kind| Expr { kind, span: iter.span };
        let bind = |name: &str, init| Stmt::Let { name: name.to_string(), ty: None, init, span };
        let at = index.unwrap_or(AT);
        let items = Box::new(expr(ExprKind::Var(ITEMS.to_string())));
        let element = expr(ExprKind::Index { base: items, index: Box::new(expr(ExprKind::Var(at.to_string()))) });
        let body = Block { stmts: vec![bind(var, element), Stmt::Block(body.clone())], span };
        let run = Stmt::ForRange {
            var: at.to_string(),
            start: expr(ExprKind::IntLit(0)),
            end: expr(ExprKind::IntLit(len as i64)),
            invariants: invariants.to_vec(),
            body,
            span,
        };
        self.check_stmt(&Stmt::Block(Block { stmts: vec![bind(ITEMS, iter.clone()), run], span }))
    }
}
