//! New objects, arrays and enum values: what they own and what they hold.

use crate::diagnostics::CompileError;
use crate::sema::closures::is_environment;
use crate::sema::checker::range::COPY;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::build::{not_null, null, store, when};
use super::super::types::ANY;
use super::super::value::{add_pieces, Held, Loan, Owns, Reach, Root, Val, BEYOND};
use super::super::walk::direct_local;
use super::store::Holder;
use super::take::Taker;
use super::within::within;
use super::{Analyzer, Res};

impl Analyzer<'_> {
    pub(super) fn arena_slot(&self) -> Option<usize> {
        self.arenas
            .iter()
            .filter_map(|slot| self.declared.get(slot).map(|depth| (*depth, *slot)))
            .max()
            .map(|(_, slot)| slot)
    }

    /// Takes the new slice of `v[..]` out of the arena, see `Plan::copies_in_arena`.
    pub(super) fn own_copy(&mut self, slot: usize, made: Res) -> Res {
        let TExpr { kind: TExprKind::MakeSlice { elem_ty, arena_slot: Some(_), .. }, .. } = &made.expr else { return made };
        if self.plan.copies_in_arena || self.slots.names[slot] != COPY {
            return made;
        }
        let mut part = elem_ty;
        while let Type::Slice(inner) = part {
            part = inner;
        }
        let owns = *part != Type::Str && Type::Slice(Box::new(part.clone())).owned_elements(self.ctx.types.layouts).is_some();
        if !owns {
            return made;
        }
        self.owned_copies = true;
        let val = self.allocated(None, &made.expr.ty);
        let mut expr = made.expr;
        if let TExprKind::MakeSlice { arena_slot, .. } = &mut expr.kind {
            *arena_slot = None;
        }
        Res { expr, val }
    }

    /// The value of a new allocation: owned, or part of the current arena.
    pub(super) fn allocated(&mut self, arena: Option<usize>, ty: &Type) -> Val {
        let id = self.fresh_id();
        match arena {
            Some(slot) => {
                let ty = self.ctx.types.id(ty);
                let loan = Loan::new(Root::Slot(slot), Reach::Whole, ty, None);
                Val { id, ..Val::borrowed(vec![loan]) }
            }
            None => Val { id, known: true, ..Val::owned() },
        }
    }

    /// A copy of a string that this block frees before the arena ends.
    pub(super) fn copy_to_arena(&mut self, arena: usize, text: Res, out: &mut Vec<TStmt>) -> Res {
        let text = self.keep_temp(text, out).expr;
        let span = text.span;
        let copy = self.slots.add("copy", Type::Str);
        out.push(store(copy, null(Type::Str, span)));
        let kind = TExprKind::StrBuild { parts: vec![text.clone()], specs: Vec::new(), arena_slot: Some(arena) };
        out.push(when(not_null(text), vec![store(copy, TExpr { kind, ty: Type::Str, span })], None));
        Res { expr: self.slots.load(copy, span), val: self.allocated(Some(arena), &Type::Str) }
    }

    pub(super) fn array(
        &mut self,
        elem_ty: &Type,
        elems: &[TExpr],
        whole: &TExpr,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let sources: Vec<&TExpr> = elems.iter().collect();
        let parts = self.sequence(&sources, out)?;
        let arena_slot = self.arena_slot();
        let mut val = self.allocated(arena_slot, &whole.ty);
        let owning = whole.ty.owned_elements(self.ctx.types.layouts).is_some();
        let parts = if owning {
            self.give_each(&sources, parts, out, &mut |this, index, part, setup| match arena_slot {
                None => this.take(sources[index], part, Taker::Slice, setup),
                Some(_) => {
                    let holder = Holder { arena: arena_slot, owning: true };
                    this.give_plain(sources[index], part, holder, setup)
                }
            })?
        } else {
            parts
        };
        let mut elems = Vec::with_capacity(parts.len());
        for part in parts {
            if !owning && part.val.is_owned() {
                // Nobody owns this element from now on.
                self.forget_origins(&val);
                val.known = false;
            }
            self.keep_in_value(&mut val, arena_slot, (None, elem_ty), &part.val);
            elems.push(part.expr);
        }
        let kind = TExprKind::ArrayLit { elem_ty: elem_ty.clone(), elems, arena_slot };
        Ok(Res { expr: TExpr { kind, ..whole.clone() }, val })
    }

    /// Records a borrow stored in a value that is being built. All objects of
    /// an arena share one owner, so the arena keeps their borrows.
    fn keep_in_value(
        &mut self,
        into: &mut Val,
        arena: Option<usize>,
        (offset, ty): (Option<usize>, &Type),
        part: &Val,
    ) {
        let ties = self.held(offset, ty, part);
        let copied = self.copied_behind(part);
        let known = self.is_known(part, ty);
        let ty = self.ctx.types.id(ty);
        let (into, place) = match arena {
            Some(slot) => {
                let root = Root::Slot(slot);
                (self.state.root_mut(root), root)
            }
            None => (into, Root::Holder),
        };
        into.known &= known;
        if part.is_owned() {
            add_pieces(&mut into.pieces, &part.pieces);
        }
        for mut entry in ties {
            if let Some(loan) = entry.loan.as_mut().filter(|l| l.root == place) {
                loan.root = Root::Holder;
            }
            into.hold(entry);
        }
        // A copied pointer may lead to an object that knows nothing itself.
        for mut entry in copied {
            if let Some(loan) = entry.loan.as_mut().filter(|l| l.root == place) {
                loan.root = Root::Holder;
            }
            into.hold(entry);
        }
        let whole = Loan::new(Root::Holder, Reach::Whole, ANY, None);
        for entry in &part.held {
            // A part that nobody owns does not know its own borrows any more.
            if entry.is_own() && !part.is_owned() {
                continue;
            }
            let outside = |l: Loan| if l.root == Root::Holder { whole.part(offset, l.ty).outside(&l) } else { l };
            // A part without an owner is behind the plain field that got it.
            let offset = if part.is_owned() { offset } else { Some(BEYOND) };
            let within = within(entry, ty).filter(|_| place == Root::Holder);
            let at = self.ctx.types.spot_in(entry, ty);
            into.hold(Held { offset, loan: entry.loan.map(outside), at, within, only: 0, ..entry.clone() });
        }
    }

    pub(super) fn new_struct(&mut self, whole: &TExpr, out: &mut Vec<TStmt>) -> Result<Res, CompileError> {
        let TExprKind::NewStruct { struct_key, size_bytes, field_inits, .. } = &whole.kind else {
            unreachable!("called for a struct literal");
        };
        let types = self.ctx.types;
        let inline = types.is_aggregate(&whole.ty);
        let is_enum = types.is_data_enum(&whole.ty);
        let is_number = |e: &TExpr| matches!(e.kind, TExprKind::IntLit(_) | TExprKind::FloatLit(_)) && e.ty.is_numeric();
        if inline && !is_enum && field_inits.iter().all(|(_, _, e)| is_number(e)) {
            // `[0; 4096]`: nothing to follow, and the general way compares all
            // operands with each other.
            return Ok(Res { expr: whole.clone(), val: Val::none() });
        }
        let borrows = is_environment(struct_key);
        let arena_slot = self.arena_slot();
        let owned: &[(usize, Type)] =
            types.layouts.get(struct_key).map(|l| l.owned_fields.as_slice()).unwrap_or_default();

        let sources: Vec<&TExpr> = field_inits.iter().map(|(_, _, e)| e).collect();
        let mut parts = self.sequence(&sources, out)?;
        let along = match inline || is_enum || arena_slot.is_some() {
            true => Vec::new(),
            false => self.moved_along(field_inits, owned, &mut parts),
        };
        let mut val = if inline { Val::none() } else { self.allocated(arena_slot, &whole.ty) };
        let parts = self.give_each(&sources, parts, out, &mut |this, index, part, setup| {
            let (offset, ty, source) = &field_inits[index];
            if borrows {
                this.note_capture(struct_key, *offset, &part.val, source)?;
            }
            let is_owned = owned.iter().any(|(o, _)| o == offset);
            if is_enum {
                let given = this.take_payload(source, part, &mut val, setup)?;
                val.carriers = Some(vec![types.id(ty)]);
                return Ok(given);
            }
            let given = if borrows && !is_owned && direct_local(source).is_some() {
                // A closure only looks at a variable that it did not take.
                this.check_alive(&part.val, source.span)?;
                part
            } else if is_owned && arena_slot.is_none() {
                this.take(source, part, Taker::Field, setup)?
            } else {
                let arena = arena_slot.filter(|_| !inline);
                this.give_plain(source, part, Holder { arena, owning: is_owned }, setup)?
            };
            if inline {
                given.val.loans.iter().for_each(|l| val.add_loan(*l));
                val.raw |= given.val.raw;
                val.literal |= given.val.literal;
                val.known &= this.is_known(&given.val, ty);
                val.hold_behind(&given.val);
            } else {
                if arena_slot.is_none() && given.val.loans.iter().any(|l| this.is_arena(l.root)) {
                    return Err(this.arena_store_error(source.span));
                }
                this.keep_in_value(&mut val, arena_slot, (Some(*offset), ty), &given.val);
            }
            Ok(given)
        })?;
        along.into_iter().for_each(|entry| val.hold(entry));
        let field_inits = field_inits
            .iter()
            .zip(parts)
            .map(|((offset, ty, _), part)| (*offset, ty.clone(), part.expr))
            .collect();
        let kind = TExprKind::NewStruct {
            struct_key: struct_key.clone(),
            size_bytes: *size_bytes,
            field_inits,
            arena_slot,
        };
        Ok(Res { expr: TExpr { kind, ..whole.clone() }, val })
    }

    /// A field may hold a borrow of an owner that moves into another field of
    /// the same new object. It stays alive there: from now on it is a borrow of
    /// the new object itself. Takes such borrows out of the operands and returns
    /// them as the new object holds them.
    fn moved_along(&mut self, inits: &[(usize, Type, TExpr)], owned: &[(usize, Type)], parts: &mut [Res]) -> Vec<Held> {
        let is_owned = |offset: usize| owned.iter().any(|(o, _)| *o == offset);
        // Only what a pointer leads to stays where it is.
        let moves: Vec<(usize, Loan)> = inits
            .iter()
            .filter(|(offset, ty, _)| is_owned(*offset) && matches!(ty, Type::Pointer(_)))
            .filter_map(|(offset, ty, source)| {
                let slot = direct_local(source).filter(|slot| self.state.slot(*slot).owns == Owns::Yes)?;
                let whole = Loan::new(Root::Holder, Reach::Whole, ANY, None);
                Some((slot, whole.part(Some(*offset), self.ctx.types.id(ty))))
            })
            .collect();
        let place = |entry: &Held| {
            let loan = entry.loan.filter(|l| l.reach.is_tied())?;
            let (_, part) = moves.iter().find(|(slot, _)| loan.root == Root::Slot(*slot))?;
            Some(part.outside(&Loan { root: Root::Holder, ..loan }))
        };
        let mut out = Vec::new();
        for ((offset, ty, source), part) in inits.iter().zip(parts).filter(|((offset, ..), _)| is_owned(*offset)) {
            let ty = self.ctx.types.id(ty);
            let local = direct_local(source).filter(|slot| self.state.slot(*slot).owns == Owns::Yes);
            let val = match local {
                Some(slot) => self.state.slot_mut(slot),
                None if part.val.owns == Owns::Yes => &mut part.val,
                None => continue,
            };
            let found: Vec<(Held, Loan)> = val.held.iter().filter_map(|h| Some((h.clone(), place(h)?))).collect();
            val.held.retain(|h| place(h).is_none());
            for (entry, loan) in found {
                let at = self.ctx.types.spot_in(&entry, ty);
                out.push(Held { offset: Some(*offset), loan: Some(loan), at, within: None, only: 0, ..entry });
            }
        }
        out
    }

    /// The payload decides who owns an enum value. Strings are always owned.
    /// Other payloads are owned if they come from an owner, else the whole
    /// value is a borrow.
    fn take_payload(
        &mut self,
        source: &TExpr,
        mut part: Res,
        whole: &mut Val,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let is_loan = matches!(&source.kind, TExprKind::Cast { from_ty, to_ty, .. } if from_ty == to_ty);
        if is_loan {
            if let TExprKind::Cast { expr, .. } = part.expr.kind {
                part.expr = *expr;
            }
        }
        if !self.ctx.types.tracks(&part.expr.ty) {
            return Ok(part);
        }
        self.check_alive(&part.val, source.span)?;
        let owner = direct_local(source)
            .filter(|_| !is_loan)
            .filter(|slot| self.state.slot(*slot).is_owned());
        let taken = if part.expr.ty == Type::Str {
            self.take(source, part, Taker::Payload, out)?
        } else if let Some(slot) = owner {
            self.move_local(slot, &part.expr, source.span, out)?
        } else {
            part
        };
        *whole = Val { cell: false, ..taken.val.clone() };
        if taken.expr.ty == Type::Str {
            // A string payload says nothing about pointers in other variants.
            whole.owns = Owns::No;
            whole.text = true;
            whole.known = true;
        }
        Ok(taken)
    }
}
