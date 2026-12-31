//! Giving a value to a new owner: moves, copies, and `free`.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::super::build::{field, not_null, store, store_field, when};
use super::super::state::Except;
use super::super::value::{Cause, Gone, Held, Loan, Owns, Reach, Root, Val};
use super::super::walk::{direct_field, direct_local};
use super::hold::from_caller;
use super::{Analyzer, Res};

/// The place that takes ownership, for messages.
#[derive(Clone, Copy)]
pub(super) enum Taker<'t> {
    Field,
    Element,
    Slice,
    Payload,
    Argument(&'t str),
}

impl Taker<'_> {
    pub fn name(&self) -> String {
        match self {
            Taker::Field => "an owned field".to_string(),
            Taker::Element | Taker::Slice => "an owned buffer".to_string(),
            Taker::Payload => "an owned value".to_string(),
            Taker::Argument(callee) => format!("'{callee}', which takes ownership"),
        }
    }
}

impl Analyzer<'_> {
    /// Makes the value of `source` owned. Strings are copied when somebody
    /// else owns them. Other borrowed values are an error.
    pub(super) fn take(
        &mut self,
        source: &TExpr,
        res: Res,
        taker: Taker,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let span = source.span;
        self.check_alive(&res.val, span)?;
        if !self.ctx.types.tracks(&res.expr.ty) {
            return Ok(res);
        }
        let mut res = res;
        if let Some(slot) = direct_local(source) {
            if self.state.slot(slot).is_owned() {
                res = self.move_local(slot, &res.expr, span, out)?;
            }
        }
        if res.val.is_owned() {
            // An enum may own its text and still borrow its other payload.
            return match res.val.owns {
                Owns::No if res.val.tied().next().is_some() => {
                    Err(self.borrowed_take_error(source, &res.val, taker, span))
                }
                _ => {
                    let known = self.is_known(&res.val, &res.expr.ty);
                    Ok(Res { val: Val { owns: Owns::Yes, loans: Vec::new(), known, ..res.val }, ..res })
                }
            };
        }
        if self.replaced_field.is_some() && direct_field(source) == self.replaced_field {
            return self.take_field(source, res, out);
        }
        let ty = res.expr.ty.clone();
        if res.val.cell && !matches!(taker, Taker::Payload) {
            // Container code moves elements out of its own buffer.
            let types = self.ctx.types.released_with(&ty);
            self.release(&res.val, None, &types, Cause::Taken, span, Except::default());
            let mut val = Val { known: self.is_known(&res.val, &ty), ..Val::owned() };
            if let Some((owner, field)) = self.buffer_owner(source) {
                let object = self.object_of(owner, &res.val)?;
                self.lose(&object, (&owner.ty, Some(field)), &ty, Cause::Taken, span);
                let from = object.tied().flat_map(|l| self.callers(l.root));
                from.for_each(|index| val.hold(from_caller(index)));
            }
            return Ok(Res { expr: res.expr, val });
        }
        // What a handle of `std/thread` keeps has no other owner.
        let kept = res.val.raw && res.val.tied().next().is_none();
        if kept && (ty == Type::Str || self.ctx.types.is_owner(&ty)) && self.ctx.types.is_handle_module(&self.func.key) {
            return Ok(Res { expr: res.expr, val: Val::owned() });
        }
        if ty == Type::Str {
            let expr = self.copy_string(res.expr);
            return Ok(Res { expr, val: Val::owned() });
        }
        if !self.ctx.types.has_drop(&ty) {
            return Ok(res);
        }
        if matches!(taker, Taker::Slice) && !res.val.is_nothing() && self.ctx.types.is_text_enum(&ty) {
            let expr = self.ctx.glue.borrow_mut().copy_enum(self.ctx.types, res.expr);
            return Ok(Res { expr, val: Val::owned() });
        }
        if res.val.literal {
            return Err(self.constant_take_error(span));
        }
        if res.val.loans.iter().any(|l| self.is_arena(l.root)) {
            return Err(self.arena_take_error(taker, span));
        }
        if self.consume_param(source, &res.val) {
            return Ok(Res { expr: res.expr, val: Val { known: true, ..Val::owned() } });
        }
        if self.ctx.types.is_owner(&ty) && (!res.val.is_nothing()) {
            return Err(self.copy_take_error(source, &taker.name(), span));
        }
        if res.val.tied().next().is_some() {
            return Err(self.borrowed_take_error(source, &res.val, taker, span));
        }
        // Null, or a pointer the programmer vouches for.
        self.note_given(&res.val, source, false);
        if let Some(slot) = direct_local(source) {
            let gone = Gone { freed: false, span, always: true };
            self.state.slot_mut(slot).gone = Some(gone);
        }
        let known = self.is_known(&res.val, &ty);
        let mut val = Val { known, buffer: res.val.buffer, ..Val::owned() };
        self.held_behind(&res.val).into_iter().for_each(|entry| val.hold(entry));
        // The caller knows what the object borrows: whatever it read there.
        for loan in res.val.loans.iter().filter(|l| !l.reach.is_tied() && matches!(l.root, Root::Param(_))) {
            val.hold(Held { itself: true, ..Held::new(None, loan.ty, *loan) });
        }
        Ok(Res { expr: res.expr, val })
    }

    /// `expr` has no owner that is known here. What else leads to it is a
    /// matter for the whole program, see `given`.
    pub(super) fn note_given(&mut self, val: &Val, expr: &TExpr, freed: bool) {
        self.note_raw_take(val);
        if !val.is_nothing() && !self.func.is_library {
            self.given.takes.push(super::super::given::Take { span: expr.span, shape: format!("{expr:?}"), freed });
        }
    }

    /// The caller may know more about a pointer from a plain field.
    pub(super) fn note_raw_take(&mut self, val: &Val) {
        for loan in val.loans.iter().filter(|l| !l.reach.is_tied() && matches!(l.root, Root::Param(_))) {
            self.summary.takes.insert(Loan { doubt: 0, ..*loan });
        }
    }

    /// A parameter given away as a whole becomes an owned parameter.
    pub(super) fn consume_param(&mut self, source: &TExpr, val: &Val) -> bool {
        let Some(slot) = direct_local(source) else { return false };
        let Some(index) = self.func.params.iter().position(|p| p.1 == slot) else { return false };
        let whole = |l: &Loan| l.root == Root::Param(index) && l.reach == Reach::Whole;
        let val = self.source_val(source, val);
        if !val.single_loan().is_some_and(|l| whole(&l)) {
            return false;
        }
        self.wanted.consumed[index] = true;
        self.summary.params[index].consumes = true;
        true
    }

    pub(super) fn whole_param(&self, source: &TExpr, val: &Val) -> Option<usize> {
        let slot = direct_local(source)?;
        let index = self.func.params.iter().position(|p| p.1 == slot)?;
        self.source_val(source, val)
            .loans
            .iter()
            .any(|l| l.root == Root::Param(index) && l.reach == Reach::Whole)
            .then_some(index)
    }

    /// Moves a local out and leaves null behind, so later drops do nothing.
    /// `expr` is the load of the slot, perhaps inside casts.
    pub(super) fn move_local(
        &mut self,
        slot: usize,
        expr: &TExpr,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        self.check_usable(slot, span)?;
        let old = self.state.slot(slot);
        let ty = self.slots.types[slot].clone();
        let temp = self.slots.add("__qed_moved", ty.clone());
        let taken = self.slots.load(temp, span);
        if old.owns == Owns::Maybe {
            self.move_partly_owned(slot, temp, span, out)?;
        } else {
            out.push(store(temp, self.slots.load(slot, span)));
        }
        out.push(self.clear_slot(slot, span));
        if let Some(&hidden) = self.hidden.get(&slot) {
            out.push(self.clear_slot(hidden, span));
        }
        self.end_root(slot, Cause::Moved, span);
        let gone = Gone { freed: false, span, always: true };
        self.state.set(slot, Val { gone: Some(gone), ..Val::none() });

        let mut expr = expr.clone();
        replace_inside_casts(&mut expr, &taken);
        let known = self.is_known(&old, &expr.ty);
        let mut val = Val { id: self.fresh_id(), known, gone: None, dead: None, ..Val::clone(&old) };
        if let Root::Param(index) = self.origin(Root::Slot(slot)) {
            val.hold(from_caller(index));
        }
        if old.owns != Owns::No {
            val = Val { owns: Owns::Yes, loans: Vec::new(), raw: false, literal: false, ..val };
        }
        Ok(Res { expr, val })
    }

    /// The slot owns its value on some paths. A string is copied on the others.
    fn move_partly_owned(
        &mut self,
        slot: usize,
        temp: usize,
        span: Span,
        out: &mut Vec<TStmt>,
    ) -> Result<(), CompileError> {
        let val = self.state.slot(slot);
        let load = self.slots.load(slot, span);
        if load.ty != Type::Str {
            if val.tied().next().is_some() {
                return Err(self.partly_owned_error(slot, &val, span));
            }
            if val.literal {
                return Err(self.constant_take_error(span));
            }
            out.push(store(temp, load));
            return Ok(());
        }
        let copy = self.copy_string(load.clone());
        // Without a hidden owner this attempt is thrown away.
        let owner = self.hidden.get(&slot).copied().unwrap_or(slot);
        let owner = self.slots.load(owner, span);
        out.push(when(
            not_null(owner.clone()),
            vec![store(temp, owner)],
            Some(vec![store(temp, copy)]),
        ));
        Ok(())
    }

    /// `move a.b`: takes the value out of an owned field and leaves null, an
    /// empty slice, because slices are never null, or the empty variant.
    pub(super) fn take_field(
        &mut self,
        source: &TExpr,
        res: Res,
        out: &mut Vec<TStmt>,
    ) -> Result<Res, CompileError> {
        let span = source.span;
        let mut place = &res.expr;
        while let TExprKind::Cast { expr, .. } = &place.kind {
            place = expr;
        }
        let TExprKind::FieldLoad { base, offset, field_ty } = &place.kind else { return Ok(res) };
        self.check_place(base, "`move` takes a part of it", span)?;
        let holder = direct_local(base);
        let source_object = (**base).clone();
        let shared = self.object_of(base, &res.val).and_then(|object| self.only_in_arena(&object, base))?;
        let object = match base.ty.is_value_struct() {
            true => self.settled((**base).clone(), out),
            false => self.reusable((**base).clone(), out),
        };
        let (offset, field_ty) = (*offset, field_ty.clone());
        let taken = self.spill(field(object.clone(), offset, field_ty.clone()), out);
        let mut expr = res.expr;
        replace_inside_casts(&mut expr, &taken);
        let nothing = self.nothing(source, &field_ty, span)?;
        out.push(store_field(object, offset, nothing));
        if shared || !self.ctx.types.owns_field(&source_object.ty, offset) {
            // The field of an arena object only refers to its value, and so
            // does one whose type owns nothing.
            return Ok(Res { expr, val: Val { id: self.fresh_id(), ..res.val } });
        }

        let types = self.ctx.types.released_from(&source_object.ty, offset, &field_ty);
        let object = self.object_of(&source_object, &res.val)?;
        let held = self.held_by_place(&object, (&source_object.ty, Some(offset)), &res.val, &field_ty, span);
        // The object itself stays: it cannot be a part of its own field.
        let except = match holder {
            Some(slot) => Except { slot: Some(slot), id: self.state.slot(slot).id },
            None => Except::default(),
        };
        let whole = self.note_taken(&object, offset);
        self.release(&res.val, None, &types, Cause::Taken, span, except);
        self.lose(&object, (&source_object.ty, Some(offset)), &field_ty, Cause::Taken, span);
        let known = self.is_known(&object, &source_object.ty);
        let mut val = Val { id: self.fresh_id(), taken: whole, known, buffer: res.val.buffer, ..Val::owned() };
        held.into_iter().for_each(|entry| val.hold(entry));
        Ok(Res { expr, val })
    }

    /// True if the object behind these plain loads is in an arena.
    pub(super) fn in_arena(&mut self, object: &TExpr) -> Result<bool, CompileError> {
        let val = self.peek(object)?;
        self.only_in_arena(&val, object)
    }

    /// The same for a value that is known already. An object that is in an
    /// arena on some paths only is an error: nobody knows who owns its parts.
    pub(super) fn only_in_arena(&self, val: &Val, object: &TExpr) -> Result<bool, CompileError> {
        let count = val.loans.iter().filter(|l| self.is_arena(l.root)).count();
        if count > 0 && (count < val.loans.len() || val.raw) {
            return Err(self.maybe_arena_error(object));
        }
        Ok(count > 0)
    }

    /// The object behind `object`, one of whose parts is `part`. The loans of
    /// the part tell where an element or the result of a call is.
    fn object_of(&mut self, object: &TExpr, part: &Val) -> Result<Val, CompileError> {
        let val = self.peek(object)?;
        if !val.loans.is_empty() || part.loans.is_empty() {
            return Ok(val);
        }
        let ty = self.ctx.types.id(&object.ty);
        let mut val = Val { id: self.fresh_id(), raw: part.raw, ..val };
        for loan in &part.loans {
            let reach = if loan.reach.is_tied() { Reach::Inside } else { loan.reach };
            val.add_loan(Loan { ty, reach, ..*loan });
        }
        Ok(val)
    }

    fn peek(&mut self, object: &TExpr) -> Result<Val, CompileError> {
        match &object.kind {
            TExprKind::LoadLocal(slot) => Ok(self.load_local(*slot, object)?.val),
            TExprKind::FieldLoad { base, offset, field_ty } => {
                let (base, offset) = self.inner_field(base, *offset).unwrap_or((base, *offset));
                let base = Res { expr: base.clone(), val: self.peek(base)? };
                self.load_field(&base, offset, field_ty, object.span)
            }
            TExprKind::Cast { expr, .. } => self.peek(expr),
            _ => Ok(Val::none()),
        }
    }

    /// A load that can be repeated without repeating the work.
    pub(super) fn reusable(&mut self, expr: TExpr, out: &mut Vec<TStmt>) -> TExpr {
        match expr.kind {
            TExprKind::LoadLocal(_) => expr,
            _ => self.spill(expr, out),
        }
    }
}

fn replace_inside_casts(expr: &mut TExpr, with: &TExpr) {
    match &mut expr.kind {
        TExprKind::Cast { expr, .. } => replace_inside_casts(expr, with),
        _ => *expr = with.clone(),
    }
}
