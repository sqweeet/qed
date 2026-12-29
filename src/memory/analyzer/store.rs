//! Stores into fields and elements.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::super::build::{address, compare, field, store_field, when};
use super::super::state::Except;
use super::super::value::{Cause, Loan, Owns, Reach, Root, Val};
use super::super::walk::direct_local;
use super::place::{same_place, with_object};
use super::take::Taker;
use super::{Analyzer, Res};

/// A place that does not own what is stored in it.
#[derive(Clone, Copy, Default)]
pub(super) struct Holder {
    /// The arena that the object belongs to.
    pub arena: Option<usize>,
    /// The place would own its value outside an arena.
    pub owning: bool,
}

impl Analyzer<'_> {
    pub(super) fn store_field(
        &mut self,
        base: &TExpr,
        offset: usize,
        ty: &Type,
        value: &TExpr,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let types = self.ctx.types;
        let owned = types.owns_field(&base.ty, offset);
        if owned && same_place(base, offset, value) {
            // `a.b = a.b` keeps the value.
            return self.operand(base, out).map(|_| ());
        }
        if owned {
            self.replaced_field = match base.kind {
                TExprKind::LoadLocal(slot) => Some((slot, offset)),
                _ => None,
            };
        }
        let (source, at) = self.inner_field(base, offset).unwrap_or((base, offset));
        let parts = self.sequence(&[source, value], out);
        self.replaced_field = None;
        let [object, val] = <[Res; 2]>::try_from(parts?).expect("two operands");
        let object = self.keep_temp(object, out);

        let changed = types.cell_buffers(&object.expr.ty);
        self.end_iterations(&object.val, &changed, span);
        if owned {
            self.only_in_arena(&object.val, base)?;
        }
        let arena = self.arena_of(&object.val);
        if !owned || arena.is_some() || !types.tracks(ty) {
            let is_place = types.is_aggregate(&object.expr.ty);
            let val = self.give_plain(value, val, Holder { arena, owning: owned }, out)?;
            if is_place {
                self.store_into_value(&object, &val, span)?;
            } else if types.tracks(ty) {
                let own = self.own_loans(&object, value);
                self.hold_in(&self.known_part(source, &object.val), Some(at), ty, &val.val, &own, span)?;
            }
            let (base, value) = (with_object(base, source, object.expr), val.expr);
            out.push(TStmt::StoreField { base, offset, field_ty: ty.clone(), value, span });
            return Ok(());
        }

        // Evaluate first, then free the old value, then store.
        let target = self.reusable(object.expr, out);
        self.pending.push(object.val.into());
        let given = self.take(value, val, Taker::Field, out);
        let object = self.pending.pop().expect("the object");
        let given = given?;
        self.check_alive(&object, span)?;
        let new = if super::stmt::is_constant(&given.expr) { given.expr } else { self.spill(given.expr, out) };
        let old = self.spill(field(target.clone(), offset, ty.clone()), out);
        let old_slot = direct_local(&old).expect("a temporary");
        let drop = self.drop_code(old_slot);
        if matches!(new.kind, TExprKind::NullLit) {
            out.extend(drop);
        } else {
            // Raw pointers may be stored back where they came from.
            out.push(when(compare(BinOp::Neq, address(old), address(new.clone())), drop, None));
        }
        out.push(store_field(target.clone(), offset, new));

        let released = types.released_with(ty);
        if self.overwrite(&object, offset, given.val.is_nothing(), span) {
            let except = Except { slot: direct_local(&target), id: object.id };
            self.release(&object, Some(offset), &released, Cause::Changed, span, except);
            self.lose(&object, (&target.ty, Some(offset)), ty, Cause::Changed, span);
        } else {
            object.loans.iter().for_each(|l| self.note_release(&l.part(Some(offset), l.ty), &released));
        }
        if let Some(root) = self.exact_root(&object) {
            self.replace_field(root, offset);
        }
        self.note_origin(&object, &given.val, ty);
        self.hold_part(&object, (Some(offset), self.ctx.types.id(ty)), &given.val.held, span)
    }

    /// The object is a value struct. In a local, its pointers become part of
    /// the local's value. Inside another object, that one holds the borrow.
    fn store_into_value(&mut self, object: &Res, val: &Res, span: Span) -> Result<(), CompileError> {
        self.check_alive(&val.val, span)?;
        let mut whole = &object.expr;
        while let TExprKind::FieldLoad { base, .. } = &whole.kind {
            if !self.ctx.types.is_aggregate(&base.ty) {
                break;
            }
            whole = base;
        }
        let Some(slot) = direct_local(whole) else {
            let id = self.ctx.types.id(&object.expr.ty);
            // An element of a slice or a container, which holds the borrow. It
            // was read as a plain value that lies in some field of the holder.
            let places = object.val.loans.iter().filter(|l| l.ty == id && l.reach != Reach::Whole);
            let inside = |l: &Loan| match l.reach {
                Reach::Via => Loan { root: self.holder_root(l.root), reach: Reach::Inside, ..*l },
                _ => *l,
            };
            let places = Val::borrowed(places.map(inside).collect());
            return self.hold_value(&places, None, &val.expr.ty, &val.val, &[], span);
        };
        self.check_arena_escape(slot, &val.val, span)?;
        let known = self.is_known(&val.val, &val.expr.ty);
        let into = self.state.slot_mut(slot);
        into.known &= known;
        for loan in &val.val.loans {
            into.add_loan(*loan);
        }
        into.raw |= val.val.raw;
        into.literal |= val.val.literal;
        into.hold_behind(&val.val);
        Ok(())
    }

    /// Prepares a value for a place that does not own it. An owned value moves
    /// there; freeing it is then up to the programmer. An object in an arena
    /// can borrow instead: the scope frees the value after the last use.
    pub(super) fn give_plain(
        &mut self,
        source: &TExpr,
        res: Res,
        holder: Holder,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        self.check_alive(&res.val, source.span)?;
        let arena_depth = holder.arena.and_then(|slot| self.declared.get(&slot).copied());
        let mut res = res;
        if let Some(slot) = direct_local(source) {
            if self.state.slot(slot).is_owned() {
                let depth = self.declared.get(&slot).copied().unwrap_or(0);
                if arena_depth.is_some_and(|arena| depth <= arena) || self.plan.lent.contains(&source.span) {
                    return Ok(res);
                }
                self.plain_moves.push(source.span);
                res = self.move_local(slot, &res.expr, source.span, out)?;
            }
        }
        if !res.val.is_owned() {
            return Ok(res);
        }
        if arena_depth.is_some_and(|arena| holder.owning || self.scopes.len() <= arena + 1) {
            return Ok(self.keep_temp(res, out));
        }
        let val = Val { owns: Owns::No, text: false, raw: true, id: self.fresh_id(), ..res.val };
        Ok(Res { expr: res.expr, val })
    }

    pub(super) fn store_index(
        &mut self,
        base: &TExpr,
        index: &TExpr,
        (elem_ty, is_slice, check_bounds): (&Type, bool, bool),
        value: &TExpr,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let parts = self.sequence(&[base, index, value], out)?;
        let [buffer, at, val] = <[Res; 3]>::try_from(parts).expect("three operands");
        let buffer = self.keep_temp(buffer, out);
        let at = self.keep_temp(at, out);
        let mut args = [buffer.expr, at.expr];
        let object = buffer.val;
        let strings = *elem_ty == Type::Str
            && (is_slice || object.loans.iter().any(|l| self.ctx.types.is_str_slice(l.ty)));
        if strings && !self.only_in_arena(&object, base)? {
            self.save_all(&mut args, out);
            let [buffer, at] = args;
            let place = (buffer, at, is_slice, check_bounds);
            return self.store_string(&object, place, value, val, span, out);
        }
        let mut setup = Vec::new();
        let val = if !self.ctx.types.tracks(elem_ty) {
            self.keep_temp(val, &mut setup)
        } else {
            self.pending.push(object.clone().into());
            let stored = self.store_element(&object, elem_ty, is_slice, value, val, span, &mut setup);
            let object = self.pending.pop().expect("the buffer");
            let stored = stored?;
            self.check_alive(&object, span)?;
            stored
        };
        if !setup.is_empty() {
            self.save_all(&mut args, out);
        }
        out.extend(setup);
        let [base, index] = args;
        out.push(TStmt::StoreIndex {
            base,
            index,
            elem_ty: elem_ty.clone(),
            is_slice,
            check_bounds,
            value: val.expr,
            span,
        });
        Ok(())
    }

    /// `words[i] = s` in a `str[]`: the slice owns its strings, so it gets its
    /// own copy and the old string is freed.
    fn store_string(
        &mut self,
        object: &Val,
        (base, index, is_slice, check_bounds): (TExpr, TExpr, bool, bool),
        value: &TExpr,
        val: Res,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        self.pending.push(object.clone().into());
        let given = self.take(value, val, Taker::Element, out);
        let object = self.pending.pop().expect("the slice");
        let given = given?.expr;
        self.check_alive(&object, span)?;
        let new = self.spill(given, out);
        let place = TExprKind::IndexLoad {
            base: Box::new(base.clone()),
            index: Box::new(index.clone()),
            elem_ty: Type::Str,
            is_slice,
            check_bounds,
        };
        let old = self.spill(TExpr { kind: place, ty: Type::Str, span }, out);
        let list = base.ty.clone();
        out.push(TStmt::StoreIndex {
            base,
            index,
            elem_ty: Type::Str,
            is_slice,
            check_bounds: false,
            value: new,
            span,
        });
        let old = direct_local(&old).expect("a temporary");
        out.extend(self.drop_code(old));
        let text = [self.ctx.types.id(&Type::Str)];
        self.release(&object, None, &text, Cause::Overwritten, span, Except::default());
        self.lose(&object, (&list, None), &Type::Str, Cause::Overwritten, span);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn store_element(
        &mut self,
        object: &Val,
        elem_ty: &Type,
        is_slice: bool,
        value: &TExpr,
        val: Res,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        self.check_alive(&val.val, span)?;
        // `own *T` buffers and the cells of `Vec` and `Map` own what is put in.
        let owning = !is_slice
            && self.ctx.types.has_drop(elem_ty)
            && object.loans.iter().any(|l| matches!(l.reach, Reach::Inside | Reach::Cells) && !self.is_arena(l.root));
        if val.val.cell {
            self.note_origin(object, &val.val, elem_ty);
            return Ok(val);
        }
        if owning && !self.moves_within(object, &val.val) {
            let given = self.take(value, val, Taker::Element, out)?;
            // An element of any other buffer is read like one behind a plain field.
            self.note_origin(object, &given.val, elem_ty);
            for loan in &object.loans {
                let buffer = Val { id: object.id, ..Val::borrowed(vec![*loan]) };
                match loan.reach {
                    Reach::Cells => self.hold_part(&buffer, (None, self.ctx.types.id(elem_ty)), &given.val.held, span)?,
                    _ => self.hold_value(&buffer, None, elem_ty, &given.val, &[], span)?,
                }
            }
            return Ok(given);
        }
        if owning {
            return Ok(val);
        }
        if let Some(index) = self.whole_param(value, &val.val) {
            self.summary.params[index].leaks = true;
        }
        let holder = Holder { arena: self.arena_of(object), owning: false };
        let val = self.give_plain(value, val, holder, out)?;
        if *elem_ty == Type::Str {
            for loan in &object.loans {
                if let Root::Param(index) = loan.root {
                    self.summary.params[index].fills = true;
                }
            }
        }
        self.hold_in(object, None, elem_ty, &val.val, &[], span)?;
        Ok(val)
    }

    /// `v.data[i] = v.data[j]` reorders elements of one container.
    fn moves_within(&self, object: &Val, val: &Val) -> bool {
        let same = |l: &Loan| {
            l.reach == Reach::Inside
                && object.loans.iter().any(|o| {
                    o.root == l.root
                        && o.reach == Reach::Cells
                        && self.ctx.types.element(o.ty) == Some(l.ty)
                })
        };
        !val.loans.is_empty() && val.loans.iter().all(same)
    }

    pub(super) fn arena_of(&self, object: &Val) -> Option<usize> {
        object.loans.iter().find_map(|l| match l.root {
            Root::Slot(slot) if self.is_arena(l.root) => Some(slot),
            _ => None,
        })
    }

    fn whole_param(&self, source: &TExpr, val: &Val) -> Option<usize> {
        let slot = direct_local(source)?;
        let index = self.func.params.iter().position(|p| p.1 == slot)?;
        val.loans
            .iter()
            .any(|l| l.root == Root::Param(index) && l.reach == Reach::Whole)
            .then_some(index)
    }
}
