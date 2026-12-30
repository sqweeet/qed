//! `Vec`, `Map`, `Set` and `StrBuf` rely on their own fields: `v[i]` is in
//! bounds because `v.len` never exceeds the buffer. Only the standard library
//! may write them. A program reads every field, and may shorten a list with
//! `v.len = n`, which is a call with a contract.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::Type;

use super::FnChecker;

impl FnChecker<'_> {
    /// `object.field` is written, moved away or freed.
    pub(super) fn keep_sealed(&self, object: &Type, offset: usize, span: Span) -> Result<(), CompileError> {
        let Some(layout) = self.sealed(object) else { return Ok(()) };
        let field = layout.fields.iter().find(|(_, _, at)| *at == offset).map_or("", |(name, _, _)| name);
        let ty = object.pointee();
        Err(self
            .err("E0313", span, format!("only the standard library may change '{field}' of '{ty}'"))
            .with_hint(match layout.sealed.as_ref().map(|s| s.kind) {
                Some(Container::Vec) => "use `push`, `pop`, `truncate`, `clear` or `reserve`; `v.len = n` can shorten the list",
                Some(Container::Text) => "use `append`, `truncate`, `clear` or `reserve`; `b.len = n` can shorten the text",
                Some(Container::Map) => "use `m[key] = value`, `remove`, `take` or `clear`",
                _ => "use `insert`, `remove` or `clear`",
            }))
    }

    /// A struct literal, which could claim room that does not exist.
    pub(super) fn keep_unbuilt(&self, object: &Type, span: Span) -> Result<(), CompileError> {
        let Some(layout) = self.sealed(object) else { return Ok(()) };
        Err(self
            .err("E0313", span, format!("only the standard library may build a '{object}' from its fields"))
            .with_hint(match layout.sealed.as_ref().map(|s| s.kind) {
                Some(Container::Vec) => "use `new_vec<T>()`, `with_capacity<T>(n)` or `from_slice(items)`",
                Some(Container::Text) => "use `new_strbuf()` or `strbuf_with_capacity(bytes)`",
                Some(Container::Map) => "use `new_map<K, V>()`",
                _ => "use `new_set<T>()`",
            }))
    }

    /// `v.len = value` of a `Vec` or a `StrBuf`. `None`: an ordinary field.
    pub(super) fn shorten(
        &self, object: &TExpr, offset: usize, value: &TExpr, span: Span,
    ) -> Result<Option<TStmt>, CompileError> {
        let Some(layout) = self.sealed(&object.ty) else { return Ok(None) };
        let is_len = layout.fields.iter().any(|(name, _, at)| *at == offset && name == "len");
        let kind = layout.sealed.as_ref().map(|s| s.kind);
        if !is_len || !matches!(kind, Some(Container::Vec | Container::Text)) {
            self.keep_sealed(&object.ty, offset, span)?;
        }
        if let Some((_, _, elem)) = layout.live_elems.as_ref().filter(|(_, _, e)| *e == Type::Str || self.has_one_owner(e)) {
            return Err(self
                .err("E0313", span, format!("this would lose the memory of the removed elements of type '{elem}'"))
                .with_hint("use `truncate(n)`, `clear()` or `pop()`, which free the elements or return them"));
        }
        let call = self.container_call("shorten", vec![object.clone(), value.clone()], span)?;
        Ok(Some(TStmt::Expr(call)))
    }

    fn sealed(&self, object: &Type) -> Option<&StructLayout> {
        let Type::Struct(Some(module), name) = object.pointee() else { return None };
        let layout = self.struct_layouts.get(&format!("{module}::{name}"))?;
        let sealed = layout.sealed.as_ref()?;
        (self.module.path.parent() != Some(&*sealed.library)).then_some(layout)
    }
}
