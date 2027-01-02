//! Elements of slices that own them: the strings of a `str[]`, the rows of a
//! `T[][]`, and structs and enums that own something.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::state::Except;
use super::super::value::{Cause, Val};
use super::super::walk::direct_local;
use super::below::pointer_slot;
use super::take::Taker;
use super::{Analyzer, Operand, Res};

impl Analyzer<'_> {
    /// `words[i] = s` or `rows[i] = r`: the slice owns its elements, so it gets
    /// a copy of the string or the row itself, and the old one is freed.
    pub(super) fn store_owned(
        &mut self,
        object: &Val,
        (base, index, ty, is_slice, check_bounds): (TExpr, TExpr, &Type, bool, bool),
        value: &TExpr,
        val: Res,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        self.pending.push(Operand::new(object.clone(), pointer_slot(&base)));
        let given = self.take(value, val, Taker::Slice, out);
        let object = self.pending.pop().expect("the slice").val;
        let given = given?;
        self.check_alive(&object, span)?;
        let new = self.spill(given.expr, out);
        let place = TExprKind::IndexLoad {
            base: Box::new(base.clone()),
            index: Box::new(index.clone()),
            elem_ty: ty.clone(),
            is_slice,
            check_bounds,
        };
        let old = self.spill(TExpr { kind: place, ty: ty.clone(), span }, out);
        let list = base.ty.clone();
        out.push(TStmt::StoreIndex {
            base,
            index,
            elem_ty: ty.clone(),
            is_slice,
            check_bounds: false,
            value: new,
            span,
        });
        let old = direct_local(&old).expect("a temporary");
        out.extend(self.drop_code(old));
        let released = self.ctx.types.released_with(ty);
        self.release(&object, None, &released, Cause::Overwritten, span, Except::default());
        self.lose(&object, (&list, None), ty, Cause::Overwritten, span);
        if *ty == Type::Str {
            return Ok(());
        }
        self.note_origin(&object, &given.val, ty);
        self.hold_part(&object, (None, self.ctx.types.id(ty)), &given.val.held, span)
    }

    /// `move a[i]`: takes the element out and leaves an empty row or null.
    pub(super) fn take_element(&mut self, source: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let TExprKind::IndexLoad { base, index, elem_ty, is_slice, check_bounds } = &source.kind else {
            unreachable!("called for an element");
        };
        let span = source.span;
        let [buffer, at] = self.reads([base, index], out)?;
        self.note_write(&buffer.val, &base.ty, span)?;
        let val = self.load_element(&buffer, base, elem_ty, *is_slice, span)?;
        let (object, shared) = (buffer.val, self.arena_of(&val).is_some());
        let mut args = [buffer.expr, at.expr];
        self.save_all(&mut args, out);
        let [base, index] = args;
        let owner = base.ty.clone();
        let place = TExprKind::IndexLoad {
            base: Box::new(base.clone()),
            index: Box::new(index.clone()),
            elem_ty: elem_ty.clone(),
            is_slice: *is_slice,
            check_bounds: *check_bounds,
        };
        let expr = self.spill(TExpr { kind: place, ty: elem_ty.clone(), span }, out);
        if shared {
            // The arena frees the element, whoever refers to it.
            return Ok(Res { expr, val });
        }
        let value = self.nothing(source, elem_ty, span)?;
        let (elem_ty, is_slice) = (elem_ty.clone(), *is_slice);
        let ty = elem_ty.clone();
        out.push(TStmt::StoreIndex { base, index, elem_ty, is_slice, check_bounds: false, value, span });

        let held = self.held_by_place(&object, (&owner, None), &val, &ty, span);
        let released = self.ctx.types.released_with(&ty);
        self.release(&val, None, &released, Cause::Taken, span, Except::default());
        self.lose(&object, (&owner, None), &ty, Cause::Taken, span);
        let mut val = Val { id: self.fresh_id(), known: self.is_known(&object, &owner), ..Val::owned() };
        held.into_iter().for_each(|entry| val.hold(entry));
        Ok(Res { expr, val })
    }
}
