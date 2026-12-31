//! When borrowed values end, and which uses of them are allowed.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;

use super::super::release::{Clash, Release};
use super::super::state::{Ending, Except, Fate};
use super::super::types::{TyId, Types, ANY, HIDDEN};
use super::super::value::{may_match, Cause, Dead, Held, Loan, Reach, Root, Val};
use super::Analyzer;

/// Memory of some types is released. `at` tells where it was: owned by the
/// root's object or by something behind a plain pointer, and by which field.
pub(super) struct Released<'t> {
    pub at: Loan,
    pub types: &'t [TyId],
    /// Number of this release if it concerns a parameter.
    pub doubt: u16,
    /// See `Types::trusted_nodes`.
    pub nodes: Vec<TyId>,
    pub table: &'t Types<'t>,
}

impl Ending for Released<'_> {
    fn loan(&self, loan: &Loan) -> Fate {
        let hit = |ty: TyId| ty == HIDDEN || self.types.binary_search(&ty).is_ok();
        let concerned = match loan.reach {
            Reach::Cells => hit(loan.ty) || self.table.element(loan.ty).is_some_and(hit),
            // A copy of a struct shares these parts with the original.
            Reach::Whole | Reach::Inside if self.table.is_owner_id(loan.ty) => {
                self.table.shared_parts(loan.ty).iter().any(|ty| hit(*ty))
            }
            Reach::Whole | Reach::Inside => hit(loan.ty),
            // A value struct may hold any of these pointers.
            // An unknown `ptr` is a handle of foreign code.
            Reach::Via | Reach::Beyond => self.table.pointers_in(loan.ty).iter().any(|ty| hit(*ty)),
        };
        if !concerned {
            return Fate::Keep;
        }
        let same_owner = loan.root == self.at.root && loan.reach.is_tied() == self.at.reach.is_tied();
        match (loan.reach, loan.root) {
            // An object is never a part of itself.
            (Reach::Whole, _) if same_owner => Fate::Keep,
            (Reach::Inside | Reach::Cells | Reach::Beyond, _) if same_owner && may_match(loan.field, self.at.field) => {
                Fate::End
            }
            // Two `own` fields never share anything, but two plain ones may.
            (Reach::Inside | Reach::Cells, _) if same_owner => Fate::Keep,
            (_, Root::Param(_)) if self.doubt != 0 => Fate::Doubt(self.doubt),
            _ => Fate::Keep,
        }
    }

    fn entry(&self, place: Root, held: &Held) -> Fate {
        let Some(loan) = &held.loan else { return Fate::Keep };
        match loan.root {
            // See `parts.rs`.
            Root::Holder if place == self.at.root && held.within.is_some() => Fate::Keep,
            Root::Holder if place == self.at.root && self.nodes.contains(&loan.ty) => Fate::Keep,
            Root::Holder => self.loan(&Loan { root: place, ..*loan }),
            _ => self.loan(loan),
        }
    }
}

/// The root's object is gone, or belongs to somebody else now.
pub(super) struct RootGone(pub Root);

impl Ending for RootGone {
    fn loan(&self, loan: &Loan) -> Fate {
        if loan.root == self.0 && loan.reach.is_tied() { Fate::End } else { Fate::Keep }
    }

    /// Borrows of the holder itself go where the holder goes.
    fn entry(&self, _: Root, held: &Held) -> Fate {
        held.loan.map_or(Fate::Keep, |loan| self.loan(&loan))
    }
}

impl Analyzer<'_> {
    /// Rejects a local that was moved or freed, or whose owner is gone.
    pub(super) fn check_usable(&mut self, slot: usize, span: Span) -> Result<(), CompileError> {
        let val = self.state.slot(slot);
        let overwritten = val.dead.as_ref().is_some_and(|d| d.cause == Cause::Overwritten);
        if overwritten && !self.is_temp(slot) && self.slots.types[slot] == Type::Str {
            self.wanted.copied.insert(slot);
        }
        if let Some(gone) = val.gone {
            self.lend_at(gone.span);
            return Err(self.gone_error(slot, gone, span));
        }
        if let Some(dead) = &val.dead {
            self.lend_at(dead.span);
            return Err(self.dead_slot_error(slot, dead, span));
        }
        self.note_use(&val);
        Ok(())
    }

    /// A value is missing because of what happened at `span`. If it was moved
    /// into a plain field there, the next attempt lends it instead.
    pub(super) fn lend_at(&mut self, span: Span) {
        if self.plain_moves.contains(&span) && !self.wanted.lent.contains(&span) {
            self.wanted.lent.push(span);
        }
    }

    pub(super) fn check_alive(&mut self, val: &Val, span: Span) -> Result<(), CompileError> {
        if let Some(dead) = &val.dead {
            self.lend_at(dead.span);
            return Err(self.dead_error("this value", dead, span));
        }
        self.note_use(val);
        Ok(())
    }

    /// The value is used although a caller may have passed objects where it is
    /// released already.
    pub(super) fn note_use(&mut self, val: &Val) {
        for loan in val.loans.iter().filter(|l| l.doubt != 0) {
            self.note_loan_use(loan, false);
        }
    }

    pub(super) fn note_loan_use(&mut self, loan: &Loan, nodes: bool) {
        if loan.doubt != 0 {
            let by = self.doubts[loan.doubt as usize - 1];
            self.summary.clashes.insert(Clash { used: Loan { doubt: 0, ..*loan }, by, nodes });
        }
    }

    /// Rejects an object that still holds a borrow whose owner is gone, before
    /// somebody the analysis cannot follow gets the object.
    pub(super) fn check_contents(&mut self, val: &Val, span: Span) -> Result<(), CompileError> {
        let own = val.held.iter();
        if let Some(dead) = own.filter_map(|h| h.dead.as_ref()).next() {
            self.lend_at(dead.span);
            return Err(self.dead_error("a value stored in this object", dead, span));
        }
        for loan in val.tied() {
            let holder = self.state.root(loan.root);
            if let Some(dead) = holder.held.iter().filter_map(|h| h.dead.as_ref()).next() {
                self.lend_at(dead.span);
                let what = format!("a value stored in {}", self.root_name(loan.root));
                return Err(self.dead_error(&what, dead, span));
            }
        }
        Ok(())
    }

    /// Owned contents of these types were released in the object `target`
    /// points to: borrows of them end. `field` tells which field owned them.
    pub(super) fn release(
        &mut self,
        target: &Val,
        field: Option<usize>,
        types: &[TyId],
        cause: Cause,
        span: Span,
        except: Except,
    ) {
        for loan in &target.loans {
            self.release_at(loan.part(field, loan.ty), types, cause, span, except);
        }
    }

    pub(super) fn release_at(
        &mut self,
        at: Loan,
        types: &[TyId],
        cause: Cause,
        span: Span,
        except: Except,
    ) {
        if let Root::Param(param) = at.root {
            let doubt = self.doubt_of(Release { param, via: !at.reach.is_tied(), field: at.field, chain: false });
            self.note_other_releaser(doubt);
        }
        self.release_by_call(at, types, cause, span, except);
    }

    /// The same if `note_releaser` knows about it.
    pub(super) fn release_by_call(
        &mut self,
        at: Loan,
        types: &[TyId],
        cause: Cause,
        span: Span,
        except: Except,
    ) {
        if types.is_empty() {
            return;
        }
        self.note_release(&at, types);
        self.note_copy_change(&at, types, span);
        let mut doubt = 0;
        if let Root::Param(param) = at.root {
            let via = !at.reach.is_tied();
            doubt = self.doubt_of(Release { param, via, field: at.field, chain: false });
            self.state.released.insert(doubt);
        }
        let dead = Rc::new(Dead { owner: self.root_name(at.root), cause, span });
        let nodes = self.trusted_nodes(&at);
        let released = Released { at, types, doubt, nodes, table: self.ctx.types };
        self.end_loans(&released, &dead, except);
    }

    /// Tells the callers that this memory may get released or replaced.
    pub(super) fn note_release(&mut self, at: &Loan, types: &[TyId]) {
        if let Root::Param(param) = at.root {
            let effect = &mut self.summary.params[param];
            let parts = if at.reach.is_tied() { &mut effect.releases } else { &mut effect.releases_via };
            parts.extend(types.iter().map(|ty| (at.field, *ty)));
        }
    }

    pub(super) fn trusted_nodes(&self, at: &Loan) -> Vec<TyId> {
        let Some(holder) = self.type_of(at.root) else { return Vec::new() };
        self.ctx.types.trusted_nodes(holder, at.field.filter(|_| at.reach.is_tied()))
    }

    pub(super) fn type_of(&self, root: Root) -> Option<&Type> {
        match root {
            Root::Slot(slot) => Some(&self.slots.types[slot]),
            Root::Param(index) => Some(&self.func.params[index].2),
            Root::Holder => None,
        }
    }

    pub(super) fn doubt_of(&mut self, release: Release) -> u16 {
        let known = self.doubts.iter().position(|r| *r == release);
        let index = known.unwrap_or_else(|| {
            self.doubts.push(release);
            self.doubts.len() - 1
        });
        u16::try_from(index + 1).expect("one number per field of a parameter")
    }

    /// A pointer was read from a plain field. If it came from the caller, only
    /// the caller knows whether an earlier release has ended it. `inside` is the
    /// chain that the pointer was found in.
    pub(super) fn read_unknown(&mut self, loan: Loan, inside: Option<Release>, out: &mut Val) {
        if !matches!(loan.root, Root::Param(_)) || loan.reach.is_tied() || loan.doubt != 0 {
            return out.add_loan(loan);
        }
        self.summary.reads.insert(loan);
        let mut doubted = false;
        for doubt in self.state.released.clone() {
            let is_kept = |field| matches!(loan.root, Root::Param(param) if self.state.kept.contains(&(param, field, doubt)));
            if loan.reach == Reach::Via && loan.field.is_some_and(is_kept) {
                continue;
            }
            if inside.is_some_and(|chain| loan.root == Root::Param(chain.param) && self.doubts[doubt as usize - 1] == chain) {
                continue;
            }
            if self.may_end(doubt, &loan) {
                out.add_loan(Loan { doubt, ..loan });
                doubted = true;
            }
        }
        if !doubted {
            out.add_loan(loan);
        }
    }

    /// May the release of this number have ended the loan?
    pub(super) fn may_end(&self, doubt: u16, loan: &Loan) -> bool {
        let release = self.doubts[doubt as usize - 1];
        let types = self.summary.released_types(&release);
        let at = release.place(ANY);
        let released = Released { at, types: &types, doubt, nodes: Vec::new(), table: self.ctx.types };
        released.loan(loan) != Fate::Keep
    }

    /// An arena pointer must not be assigned to a variable outside the arena.
    pub(super) fn check_arena_escape(&self, slot: usize, val: &Val, span: Span) -> Result<(), CompileError> {
        let depth = self.declared.get(&slot).copied().unwrap_or(0);
        let escapes = val.loans.iter().any(|l| match l.root {
            Root::Slot(arena) => {
                self.arenas.contains(&arena)
                    && self.declared.get(&arena).is_some_and(|at| *at > depth)
            }
            Root::Param(_) | Root::Holder => false,
        });
        if escapes {
            return Err(self.arena_variable_error(slot, span));
        }
        Ok(())
    }
}
