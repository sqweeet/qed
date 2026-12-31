//! Values that leave an object or arrive in another one, and the borrows of
//! themselves that they bring along.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;

use super::super::part::{Harm, Within};
use super::super::release::{Loss, Move};
use super::super::spot::Spot;
use super::super::summary::{param_of, ParamEffect, Part, Summary};
use super::super::types::TyId;
use super::super::value::{may_match, Cause, Dead, Held, Loan, Reach, Root, Val};
use super::hold::from_caller;
use super::mapping::Args;
use super::Analyzer;

impl Analyzer<'_> {
    /// The borrows in the result of a call. It may contain consumed arguments,
    /// or parts that the callee took out of the others, as `pop` does.
    pub(super) fn parts_from_args(&self, summary: &Summary, args: &Args, ty: &Type, span: Span) -> Vec<Held> {
        let mut out = Vec::new();
        if *ty == Type::Str {
            return out;
        }
        let into = self.ctx.types.id(ty);
        let goal = Goal { ty: into, is_field: false };
        for (index, val) in args.vals.iter().enumerate() {
            let Some(effect) = summary.params.get(index) else { continue };
            if val.is_owned() {
                out.extend(self.parts_of_arg(args, index, effect, goal, span));
            }
            let taken = self.taken_parts(args, index, summary, goal, span);
            out.extend(taken.into_iter().flat_map(|(_, held)| held));
            out.extend(self.taken_behind(args, index, summary));
        }
        out
    }

    /// The borrows of every part that the callee took out of the argument and
    /// that may be in the goal, by type of the part.
    fn taken_parts(
        &self,
        args: &Args,
        index: usize,
        summary: &Summary,
        goal: Goal,
        span: Span,
    ) -> Vec<(TyId, Vec<Held>)> {
        let types = self.ctx.types;
        let effect = &summary.params[index];
        let inner = effect.on_part();
        let mut out = Vec::new();
        for (field, ty) in self.taken_from(effect, goal.ty) {
            // Everything that the field owned, not one element of a buffer
            // or one node of a chain.
            let all = |l: &Loss| l.moved && l.outer && l.field == *field && l.part == *ty;
            let is_whole = effect.losses.keys().filter(|l| l.moved).all(all);
            let is_whole = is_whole && types.field_type(&args.sources[index].ty, *field) == Some(*ty);
            for object in args.vals[index].tied() {
                let from = object.part(*field, *ty);
                let is_whole = is_whole && object.reach == Reach::Whole;
                let effect = if object.reach == Reach::Whole { effect } else { &inner };
                let mut held = self.held_by_part(&from, goal, effect, is_whole, span);
                // The callee gave this field a new value in all elements first.
                held.retain(|h| !h.at.is_some_and(|at| summary.has_cleared(index, *field, at)));
                out.push((*ty, held));
            }
        }
        out
    }

    /// The borrows of objects that the callee took out of plain fields.
    fn taken_behind(&self, args: &Args, index: usize, summary: &Summary) -> Vec<Held> {
        let mut found = Val::none();
        for take in summary.takes.iter().filter(|take| param_of(take) == Some(index)) {
            self.map_loan(take, args, None, &mut found);
        }
        self.held_behind(&found)
    }

    /// Fields that the callee took values from which may be in a `goal` now.
    fn taken_from<'e>(&self, effect: &'e ParamEffect, goal: TyId) -> impl Iterator<Item = &'e Part> {
        let text = self.ctx.types.id(&Type::Str);
        let parts = self.ctx.types.parts_of(goal);
        effect.releases.iter().filter(move |(_, ty)| *ty != text && parts.binary_search(ty).is_ok())
    }

    /// Parts of one argument that belong to another one after the call.
    pub(super) fn parts_moved(&self, summary: &Summary, args: &Args, span: Span) -> Vec<Moved> {
        let mut out = Vec::new();
        for Move { from, into, offset } in &summary.moves {
            let (Some(old), Some(effect)) = (args.vals.get(*from), summary.params.get(*from)) else { continue };
            let mut object = Val::none();
            self.map_loan(into, args, None, &mut object);
            let object = Rc::new(object);
            // `place_args` does this for a consumed argument.
            if old.is_owned() || object.loans.is_empty() {
                continue;
            }
            let goal = Goal { ty: into.ty, is_field: true };
            if into.reach == Reach::Whole && param_of(into) == Some(*from) && self.has_one_place(into.ty, *offset, effect) {
                // It went back to where it was.
                let held = old.tied().flat_map(|l| self.callers(l.root)).map(from_caller).collect();
                out.push(Moved { object, offset: *offset, ty: into.ty, held });
                continue;
            }
            let behind = self.taken_behind(args, *from, summary);
            if !behind.is_empty() {
                out.push(Moved { object: object.clone(), offset: *offset, ty: into.ty, held: behind });
            }
            for (ty, held) in self.taken_parts(args, *from, summary, goal, span) {
                out.push(Moved { object: object.clone(), offset: *offset, ty, held });
            }
        }
        out
    }

    /// Did the callee put the nodes of this `own` field back after it had taken
    /// them out? Then what they point at is still true.
    pub(super) fn went_back(&self, summary: &Summary, param: usize, offset: usize) -> bool {
        summary.moves.iter().any(|Move { from, into, offset: to }| {
            let is_home = into.reach == Reach::Whole && param_of(into) == Some(param) && *from == param;
            is_home && to.is_none_or(|at| at == offset)
        })
    }

    /// True if everything taken out of the object was in the field at `offset`.
    fn has_one_place(&self, object: TyId, offset: Option<usize>, effect: &ParamEffect) -> bool {
        let layout = self.ctx.types.pointee(&self.ctx.types.name(object));
        layout.is_some_and(|l| l.owned_fields.len() == 1)
            || offset.is_some() && self.taken_from(effect, object).all(|(field, _)| *field == offset)
    }

    pub(super) fn place_moved(&mut self, moved: Vec<Moved>, span: Span) -> Result<(), CompileError> {
        for part in moved {
            self.hold_part(&part.object, (part.offset, part.ty), &part.held, span)?;
        }
        Ok(())
    }

    /// The borrows of a value that `move a.b` takes out of the field, or
    /// `move a[i]` out of the slice.
    pub(super) fn held_by_place(
        &self,
        object: &Val,
        (owner, field): (&Type, Option<usize>),
        val: &Val,
        ty: &Type,
        span: Span,
    ) -> Vec<Held> {
        if !self.ctx.types.can_borrow(ty) {
            return Vec::new();
        }
        let (owner, part) = (self.ctx.types.id(owner), self.ctx.types.id(ty));
        let outer = self.exact_root(object).is_some();
        let goal = Goal { ty: part, is_field: false };
        let mut out = Vec::new();
        for from in val.tied() {
            let chain = self.trusted_nodes(from).contains(&part);
            let loss = Loss { owner, field, part, moved: true, chain, outer, out: false };
            let effect = ParamEffect { losses: [(loss, BTreeSet::new())].into(), ..Default::default() };
            out.extend(self.held_by_part(from, goal, &effect, outer && field.is_some(), span));
        }
        out
    }

    /// The borrows of a part that leaves the object. `from` tells where the part was. If its field is not known, the
    /// borrows of all parts count, and a borrow of the object may lead into this
    /// part or into another one. Pointers to other nodes of a chain are trusted,
    /// see `fields.rs`. `is_whole`: everything in the field leaves.
    fn held_by_part(
        &self,
        from: &Loan,
        goal: Goal,
        effect: &ParamEffect,
        is_whole: bool,
        span: Span,
    ) -> Vec<Held> {
        let mut out = Vec::new();
        let types = self.ctx.types;
        let holder = self.state.root(from.root);
        let nodes = self.trusted_nodes(from);
        let dead = self.changed(from.root, span);
        let is_freed = |ty: TyId| effect.frees.iter().any(|f| types.has_part(*f, ty));
        for entry in holder.held.iter().filter(|h| may_match(h.offset, from.field)) {
            if let Some(within) = entry.within.filter(|_| entry.is_own()) {
                let nothing = ParamEffect::default();
                let effect = if is_whole && entry.offset == from.field { &nothing } else { effect };
                match self.settle(&within, false, effect, goal, &dead) {
                    Settled::Known(place) => {
                        out.extend(place.map(|p| p.entry(entry, entry.at)));
                        continue;
                    }
                    Settled::Unknown if is_freed(within.loan.ty) => {
                        out.push(gone(entry, &dead));
                        continue;
                    }
                    // Its memory is still somewhere in the old holder.
                    Settled::Unknown => {}
                }
            }
            let entry = Held { offset: None, within: None, ..entry.clone().without_ids() };
            let Some(own) = entry.loan.filter(|_| entry.is_own()) else {
                out.push(entry);
                continue;
            };
            let part = |loan: Loan| Held { loan: Some(loan), ..entry.clone() };
            if !own.reach.is_tied() {
                // Only the caller knows this pointer, whoever holds it now.
                if let root @ Root::Param(_) = self.origin(from.root) {
                    out.push(part(Loan { root, ..own }));
                }
                continue;
            }
            let is_node = own.reach == Reach::Inside && nodes.contains(&own.ty);
            if !is_node && (from.field.is_none() || own.field != from.field || !is_whole) {
                out.push(match is_freed(own.ty) {
                    true => Held { loan: None, dead: Some(dead.clone()), ..entry.clone() },
                    false => part(Loan { root: from.root, ..own }),
                });
            }
            if may_match(own.field, from.field) {
                out.push(part(Loan { reach: Reach::Inside, field: None, ..own }));
            }
        }
        if let Root::Param(index) = self.origin(from.root) {
            out.push(from_caller(index));
        }
        out
    }

    /// The borrows of a consumed argument in its new place.
    fn parts_of_arg(
        &self,
        args: &Args,
        index: usize,
        effect: &ParamEffect,
        goal: Goal,
        span: Span,
    ) -> Vec<Held> {
        let ty = self.ctx.types.id(&args.sources[index].ty);
        let owner = self.quoted_place(args.sources[index]);
        let dead = Rc::new(Dead { owner, cause: Cause::Changed, span });
        let mut out = Vec::new();
        for entry in &args.vals[index].held {
            let own = entry.loan.filter(|l| entry.is_own() && l.reach.is_tied());
            let Some(loan) = own else {
                let inside = |l: Loan| if entry.is_own() { Loan { reach: Reach::Inside, field: None, ..l } } else { l };
                let at = self.ctx.types.spot_in(entry, ty);
                out.push(Held { offset: None, loan: entry.loan.map(inside), at, ..entry.clone().without_ids() });
                continue;
            };
            let (within, is_top) = match entry.within {
                Some(within) => (within, false),
                None => (Within { ty, offset: entry.offset, loan }, true),
            };
            match self.settle(&within, is_top, effect, goal, &dead) {
                Settled::Known(place) => out.extend(place.map(|p| p.entry(entry, self.ctx.types.spot_in(entry, ty)))),
                Settled::Unknown => out.push(gone(entry, &dead)),
            }
        }
        out
    }

    /// Borrows inside a consumed argument live on wherever it went.
    pub(super) fn place_args(&mut self, summary: &Summary, args: &Args, span: Span) -> Result<(), CompileError> {
        for (index, _) in args.vals.iter().enumerate().filter(|(_, v)| v.is_owned()) {
            let Some(effect) = summary.params.get(index) else { continue };
            for (source, object) in args.sources.iter().zip(&args.vals).filter(|(_, o)| !o.loans.is_empty()) {
                let goal = Goal { ty: self.ctx.types.id(&source.ty), is_field: true };
                let held = self.parts_of_arg(args, index, effect, goal, span);
                let part = self.ctx.types.id(&args.sources[index].ty);
                self.hold_part(object, (self.only_place(&source.ty, part), part), &held, span)?;
            }
        }
        Ok(())
    }

    /// The field of the object that a consumed node is in, if no other one can
    /// own it.
    fn only_place(&self, object: &Type, part: TyId) -> Option<usize> {
        let types = self.ctx.types;
        let mut fields = types.pointee(object)?.owned_fields.iter().filter(|(_, ty)| types.has_part(types.id(ty), part));
        let (offset, ty) = fields.next()?;
        (fields.next().is_none() && types.is_link(part) && types.id(ty) == part).then_some(*offset)
    }

    /// Where a borrow inside a part is, after the callee moved the part or a
    /// piece of it into a value of type `into`.
    fn settle(&self, within: &Within, is_top: bool, effect: &ParamEffect, goal: Goal, dead: &Rc<Dead>) -> Settled {
        let types = self.ctx.types;
        let into = goal.ty;
        let is_same = into == within.ty && !goal.is_field;
        let harms = effect.losses.iter().map(|loss| types.harm(within, is_top, loss));
        if is_same || types.contains(into, within.ty) {
            let known = is_same
                && if is_top { !effect.losses.iter().any(|(l, _)| l.moved) } else { !types.is_link(into) };
            let offset = within.offset.filter(|_| known);
            return Settled::Known(Some(if harms.fold(false, |broken, h| broken || h == Harm::Broken) {
                Place { offset, loan: None, dead: Some(dead.clone()), within: None }
            } else if known {
                Place { offset, loan: Some(within.loan), dead: None, within: None }
            } else {
                Place { offset, loan: Some(inside(&within.loan)), dead: None, within: Some(*within) }
            }));
        }
        // Only a piece of the part can be there.
        let mut found = None;
        for (loss, fresh) in &effect.losses {
            let harm = types.harm(within, is_top, (loss, fresh));
            if harm == Harm::None || !types.moves_place(within, loss) || !types.has_part(into, loss.part) {
                continue;
            }
            if harm == Harm::Broken {
                return Settled::Unknown;
            }
            let loan = inside(&within.loan);
            let piece = Within { ty: loss.part, offset: None, loan };
            found = Some(Place { offset: None, loan: Some(loan), dead: None, within: Some(piece) });
        }
        Settled::Known(found)
    }

    fn changed(&self, root: Root, span: Span) -> Rc<Dead> {
        Rc::new(Dead { owner: self.root_name(root), cause: Cause::Changed, span })
    }
}

/// A part in its new holder, with the borrows that it brings along.
pub(super) struct Moved {
    pub object: Rc<Val>,
    pub offset: Option<usize>,
    pub ty: TyId,
    pub held: Vec<Held>,
}

enum Settled {
    /// None if the borrow did not come along.
    Known(Option<Place>),
    /// It came along, but its memory did not.
    Unknown,
}

/// A borrow in its new holder.
struct Place {
    offset: Option<usize>,
    loan: Option<Loan>,
    dead: Option<Rc<Dead>>,
    within: Option<Within>,
}

impl Place {
    /// `at`: where the entry was. A plain field of the value itself needs no
    /// spot, but an `own` field leads to the object that has the borrow.
    fn entry(self, old: &Held, at: Option<Spot>) -> Held {
        let at = if self.offset.is_none() { at } else { old.at };
        let at = at.map(|spot| Spot { object: 0, ..spot });
        Held { offset: self.offset, ty: old.ty, loan: self.loan, dead: self.dead, at, within: self.within, only: 0, itself: old.itself }
    }
}

/// Where a part goes: into a value of this type. `is_field` means that it is
/// stored inside an object that was there before.
#[derive(Clone, Copy)]
struct Goal {
    ty: TyId,
    is_field: bool,
}

fn gone(old: &Held, dead: &Rc<Dead>) -> Held {
    Held { offset: None, loan: None, dead: Some(dead.clone()), within: None, ..old.clone().without_ids() }
}

pub(super) fn inside(loan: &Loan) -> Loan {
    Loan { root: Root::Holder, reach: Reach::Inside, field: None, ..*loan }
}
