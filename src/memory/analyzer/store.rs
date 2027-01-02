//! Stores into fields and elements.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::super::build::{address, compare, field, store_field, when};
use super::super::state::Except;
use super::super::value::{Cause, Loan, Owns, Pieces, Reach, Root, Val};
use super::super::walk::direct_local;
use super::chains::Given;
use super::below::pointer_slot;
use super::follow::Followers;
use super::place::{same_element, same_place, with_object};
use super::take::Taker;
use super::{Analyzer, Operand, Res};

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
        let followers = if owned { self.followers(source, value)? } else { Followers::default() };
        // A struct stored by value is changed where it is.
        let inline = types.is_owner(&source.ty);
        let in_place = source.ty.is_value_aggregate(types.layouts);
        let kinds: (&dyn Fn(usize) -> bool, &dyn Fn(usize) -> bool) =
            (&|index| index == 0 && inline, &|index| index == 0 && in_place);
        let parts = self.sequence_places(&[source, value], kinds, out);
        self.replaced_field = None;
        let [object, val] = <[Res; 2]>::try_from(parts?).expect("two operands");
        let object = self.keep_temp(object, out);

        let changed = types.cell_buffers(&object.expr.ty);
        let changed = changed.into_iter().map(|ty| (None, ty)).collect();
        self.end_iterations(&object.val, &changed, false, span);
        if owned {
            self.check_place(&object.expr, "a part of it cannot be replaced", span)?;
            self.only_in_arena(&object.val, base)?;
        }
        let arena = self.arena_of(&object.val);
        if !owned || arena.is_some() || !types.tracks(ty) {
            let is_place = types.is_aggregate(&object.expr.ty);
            if direct_local(value).is_some_and(|slot| direct_local(&object.expr) == Some(slot)) {
                // `a.b = a`: the object keeps its owner.
                self.plan.lent.push(value.span);
            }
            let mut setup = Vec::new();
            let val = self.give_plain(value, val, Holder { arena, owning: owned }, &mut setup)?;
            let mut object = object;
            if !setup.is_empty() && !is_place {
                // In `a.b.c = a`, the path must be read before `a` is given away.
                object.expr = self.reusable(object.expr, out);
            }
            out.extend(setup);
            if is_place {
                self.store_into_value(&object, &val, span)?;
            } else if types.tracks(ty) {
                let own = self.own_loans(&object, value);
                self.reset_behind(source, &object.val, at);
                self.store_behind(&object.val, &source.ty, at, &val.val);
                self.storing = self.early_store(&object.val, at, value);
                let held = self.hold_in(&self.known_part(source, &object.val), Some(at), ty, &val.val, &own, span);
                if let Some(early) = self.storing.take() {
                    self.early_spans.insert(early, span);
                    self.state.early.insert(early);
                }
                held?;
            }
            let (base, value) = (with_object(base, source, object.expr), val.expr);
            out.push(TStmt::StoreField { base, offset, field_ty: ty.clone(), value, span });
            self.forget_null(&source.ty, at, ty);
            return Ok(());
        }

        // Evaluate first, then free the old value, then store.
        let target = if inline { object.expr } else { self.reusable(object.expr, out) };
        let above = self.owner_slot(source);
        self.pending.push(Operand::new(object.val, pointer_slot(source)));
        let given = self.take(value, val, Taker::Field, out);
        let object = self.pending.pop().expect("the object").val;
        let given = given?;
        let given_null = matches!(given.expr.kind, TExprKind::NullLit);
        self.check_alive(&object, span)?;
        let new = if super::stmt::is_constant(&given.expr) { given.expr } else { self.spill(given.expr, out) };
        let old = self.spill(field(target.clone(), offset, ty.clone()), out);
        let old_slot = direct_local(&old).expect("a temporary");
        let drop = match types.is_buffer(&target.ty, offset) {
            true => vec![TStmt::DropPtr { slot: old_slot, zero_bytes: None }],
            false => self.drop_code(old_slot),
        };
        if matches!(new.kind, TExprKind::NullLit) || types.is_data_enum(ty) || types.is_owner(ty) {
            out.extend(drop);
        } else {
            // Raw pointers may be stored back where they came from.
            out.push(when(compare(BinOp::Neq, address(old), address(new.clone())), drop, None));
        }
        let load = field(source.clone(), offset, ty.clone());
        out.push(store_field(target.clone(), offset, new));

        let released = types.released_from(&target.ty, offset, ty);
        if self.overwrite(&object, (source, offset), &Given { value, val: &given.val }, span) {
            let except = Except { slot: above.or(direct_local(&target)), id: object.id };
            self.release(&object, Some(offset), &released, Cause::Changed, span, except);
            self.lose(&object, (&target.ty, Some(offset)), ty, Cause::Changed, span);
            if !self.from_link((source, offset), &Given { value, val: &given.val }) {
                self.part_lost(&object, &target.ty, offset, span);
            }
        } else {
            object.loans.iter().for_each(|l| self.note_release(&l.part(Some(offset), l.ty), &released));
        }
        if let Some(root) = self.exact_root(&object) {
            self.replace_field(root, offset);
            self.refresh_pieces(root, offset);
        }
        self.put_pieces(&object, &source.ty, Some(offset), &given.val);
        self.forget_null(&source.ty, offset, ty);
        if given_null {
            self.learn_null(source, offset);
        }
        self.note_origin(&object, &given.val, ty);
        self.hold_part(&object, (Some(offset), self.ctx.types.id(ty)), &given.val.held, span)?;
        self.follow(followers, load, span)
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
        let is_inner = arena_depth.is_some_and(|arena| self.scopes.len() > arena + 1);
        if let (Some(arena), true, Type::Str) = (holder.arena, is_inner, &res.expr.ty) {
            return Ok(self.copy_to_arena(arena, res, out));
        }
        if arena_depth.is_some() && (holder.owning || !is_inner) {
            return Ok(self.keep_temp(res, out));
        }
        self.lose_sight(&res.val.pieces);
        let val = Val { owns: Owns::No, text: false, raw: true, id: self.fresh_id(), pieces: Pieces::new(), ..res.val };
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
        if is_slice && self.ctx.types.is_owned_element(elem_ty) && same_element(base, index, value) {
            // `a[i] = a[i]` keeps the value. Reading it checks the index.
            let object = self.operand(base, out)?;
            self.note_write(&object.val, &base.ty, base.span)?;
            let kept = self.operand(value, out)?;
            self.check_alive(&kept.val, span)?;
            out.push(TStmt::Expr(kept.expr));
            return Ok(());
        }
        let parts = self.sequence(&[base, index, value], out)?;
        let [buffer, at, val] = <[Res; 3]>::try_from(parts).expect("three operands");
        let buffer = self.keep_temp(buffer, out);
        let at = self.keep_temp(at, out);
        let mut args = [buffer.expr, at.expr];
        let object = buffer.val;
        if self.ctx.types.is_aggregate(elem_ty) || self.ctx.types.is_owner(elem_ty) {
            self.state.nulls.clear();
            self.state.names.clear();
        }
        self.note_write(&object, &base.ty, base.span)?;
        let owning = self.ctx.types.is_owned_element(elem_ty)
            && (is_slice || object.loans.iter().any(|l| self.ctx.types.is_owning_slice(l.ty)));
        if owning && !self.only_in_arena(&object, base)? {
            self.save_all(&mut args, out);
            let [buffer, at] = args;
            let place = (buffer, at, elem_ty, is_slice, check_bounds);
            return self.store_owned(&object, place, value, val, span, out);
        }
        let mut setup = Vec::new();
        let val = if !self.ctx.types.tracks(elem_ty) {
            self.keep_temp(val, &mut setup)
        } else {
            self.pending.push(Operand::new(object.clone(), pointer_slot(base)));
            let stored = self.store_element(&object, elem_ty, is_slice, value, val, span, &mut setup);
            let object = self.pending.pop().expect("the buffer").val;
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
            && object.loans.iter().any(|l| {
                matches!(l.reach, Reach::Inside | Reach::Cells) && !self.is_arena(l.root)
                    || self.is_object(object, l, elem_ty)
            });
        if val.val.cell {
            self.note_origin(object, &val.val, elem_ty);
            return Ok(val);
        }
        if owning && !self.moves_within(object, &val.val) {
            let given = self.take(value, val, Taker::Element, out)?;
            self.lose_sight(&given.val.pieces);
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
        if !is_slice && self.ctx.types.is_owner(elem_ty) {
            // Structs change places between raw arrays, as in `std/sort`. Who
            // frees them is up to the programmer who made the arrays.
            return Ok(val);
        }
        self.hold_in(object, None, elem_ty, &val.val, &[], span)?;
        Ok(val)
    }

    /// Does the pointer lead to one object of this type, and not to an array?
    /// Only generic code makes arrays of structs that own memory (`E0301`), so
    /// any other function works with objects, and so does all code of a program
    /// that has no such array. Generic code knows its variables.
    fn is_object(&self, object: &Val, target: &Loan, ty: &Type) -> bool {
        if !self.ctx.types.is_owner(ty) || object.buffer && !object.mixed || self.is_arena(target.root) {
            return false;
        }
        let is_generic = self.func.name.contains('<');
        !is_generic
            || !self.ctx.arrays.may_be(&self.func.key, ty)
            || target.reach == Reach::Whole && matches!(target.root, Root::Slot(slot) if self.state.slot(slot).is_owned())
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
}
