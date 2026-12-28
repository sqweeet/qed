//! Rules about borrowed values: when they end and where they may be kept.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;

use super::super::state::Except;
use super::super::types::add_types;
use super::super::types::TyId;
use super::super::value::{Cause, Dead, Held, Loan, Reach, Root, Val};
use super::Analyzer;

impl Analyzer<'_> {
    /// Rejects a local that was moved or freed, or whose owner is gone.
    pub(super) fn check_usable(&mut self, slot: usize, span: Span) -> Result<(), CompileError> {
        let val = self.state.slot(slot);
        let overwritten = val.dead.as_ref().is_some_and(|d| d.cause == Cause::Overwritten);
        if overwritten && !self.is_temp(slot) && self.slots.types[slot] == Type::Str {
            self.wanted.copied.insert(slot);
        }
        if let Some(gone) = val.gone {
            return Err(self.gone_error(slot, gone, span));
        }
        match &val.dead {
            Some(dead) => Err(self.dead_error(&format!("'{}'", self.slots.names[slot]), dead, span)),
            None => Ok(()),
        }
    }

    pub(super) fn check_alive(&self, val: &Val, span: Span) -> Result<(), CompileError> {
        match &val.dead {
            Some(dead) => Err(self.dead_error("this value", dead, span)),
            None => Ok(()),
        }
    }

    /// Rejects an object that still holds a borrow whose owner is gone, before
    /// code that may follow it gets the object.
    pub(super) fn check_contents(&self, val: &Val, span: Span) -> Result<(), CompileError> {
        let own = val.held.iter();
        if let Some(dead) = own.filter_map(|h| h.dead.as_ref()).next() {
            return Err(self.dead_error("a value stored in this object", dead, span));
        }
        for loan in val.tied() {
            let holder = self.state.root(loan.root);
            if let Some(dead) = holder.held.iter().filter_map(|h| h.dead.as_ref()).next() {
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
        if types.is_empty() {
            return;
        }
        for loan in &target.loans {
            if loan.reach == Reach::Via {
                if let Root::Param(index) = loan.root {
                    add_types(&mut self.summary.params[index].releases_via, types);
                }
            } else {
                let field = if loan.reach == Reach::Whole { field } else { loan.field };
                self.release_inside(loan.root, field, types, cause, span, except);
            }
        }
    }

    pub(super) fn release_inside(
        &mut self,
        root: Root,
        field: Option<usize>,
        types: &[TyId],
        cause: Cause,
        span: Span,
        except: Except,
    ) {
        if let Root::Param(index) = root {
            add_types(&mut self.summary.params[index].releases, types);
        }
        let table = self.ctx.types;
        let dead = Rc::new(Dead { owner: self.root_name(root), cause, span });
        let hit = |ty: TyId| types.binary_search(&ty).is_ok();
        let ends = |l: &Loan| {
            l.root == root
                && (field.is_none() || l.field.is_none() || l.field == field)
                && match l.reach {
                    Reach::Inside => hit(l.ty),
                    Reach::Cells => hit(l.ty) || table.element(l.ty).is_some_and(hit),
                    Reach::Whole | Reach::Via => false,
                }
        };
        self.end_loans(&ends, &dead, except);
    }

    /// Records that `value` is stored without ownership in the object that
    /// `object` points to. Rejects borrows the object may outlive.
    pub(super) fn hold_in(
        &mut self,
        object: &Val,
        offset: Option<usize>,
        ty: &Type,
        value: &Val,
        span: Span,
    ) -> Result<(), CompileError> {
        self.check_alive(value, span)?;
        let exact = object.loans.len() == 1 && object.loans[0].reach == Reach::Whole;
        if let (true, Some(at)) = (exact, offset) {
            // A direct store replaces what the field held before.
            let root = object.loans[0].root;
            if self.state.root(root).held.iter().any(|h| h.offset == Some(at)) {
                self.state.root_mut(root).held.retain(|h| h.offset != Some(at));
            }
        }
        let offset = offset.filter(|_| exact);
        let mut entries: Vec<Held> =
            value.tied().map(|loan| self.held(offset, ty, *loan)).collect();
        entries.extend(value.held.iter().map(|h| Held { offset: None, ..h.clone() }));
        for entry in entries {
            self.hold_entry(object, entry, span)?;
        }
        // What a caller knows about pointers in its own objects.
        for loan in value.loans.iter().filter(|l| l.reach == Reach::Via) {
            for target in object.loans.iter().filter(|t| t.root != loan.root) {
                if let (Root::Param(into), Root::Param(_)) = (target.root, loan.root) {
                    let store = (into, self.held(None, ty, *loan));
                    if !self.summary.stores.contains(&store) {
                        self.summary.stores.push(store);
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn hold_entry(&mut self, object: &Val, entry: Held, span: Span) -> Result<(), CompileError> {
        let Some(loan) = entry.loan else {
            for target in object.tied().map(|l| l.root).collect::<Vec<_>>() {
                self.state.root_mut(target).hold(entry.clone());
            }
            return Ok(());
        };
        if self.is_arena(loan.root) {
            return self.hold_arena_value(object, entry, loan, span);
        }
        if object.tied().next().is_none() {
            // An object of unknown origin: it may live longer than any local.
            match loan.root {
                Root::Slot(_) => return Err(self.outlives_error(&loan, span)),
                Root::Param(index) => self.summary.params[index].escapes = true,
            }
        }
        for target in object.loans.clone() {
            if target.root == loan.root {
                add_types(&mut self.state.root_mut(target.root).loops, &[entry.ty]);
                if let Root::Param(into) = target.root {
                    let store = (into, Held { offset: None, ..entry.clone() });
                    if !self.summary.stores.contains(&store) {
                        self.summary.stores.push(store);
                    }
                }
                continue;
            }
            match (target.root, loan.root) {
                (Root::Param(_), Root::Slot(_)) => return Err(self.outlives_error(&loan, span)),
                (Root::Param(into), Root::Param(_)) => {
                    let store = (into, Held { offset: None, ..entry.clone() });
                    if !self.summary.stores.contains(&store) {
                        self.summary.stores.push(store);
                    }
                }
                (Root::Slot(_), _) => {}
            }
            if target.reach != Reach::Via {
                self.state.root_mut(target.root).hold(entry.clone());
            }
        }
        Ok(())
    }

    /// The object gets a part whose plain fields of these types lead back
    /// into it.
    pub(super) fn add_loops(&mut self, object: &Val, types: &[TyId]) {
        if types.is_empty() {
            return;
        }
        for loan in object.tied() {
            add_types(&mut self.state.root_mut(loan.root).loops, types);
        }
    }

    /// Arena memory may be stored only in objects that die no later.
    fn hold_arena_value(
        &mut self,
        object: &Val,
        entry: Held,
        loan: Loan,
        span: Span,
    ) -> Result<(), CompileError> {
        let depth = |root: Root| match root {
            Root::Slot(slot) => self.declared.get(&slot).copied().unwrap_or(0),
            Root::Param(_) => 0,
        };
        let inner = |l: &Loan| depth(l.root) >= depth(loan.root) && !matches!(l.root, Root::Param(_));
        if object.loans.is_empty() || !object.loans.iter().all(inner) {
            return Err(self.arena_store_error(span));
        }
        for target in object.tied().map(|l| l.root).collect::<Vec<_>>() {
            self.state.root_mut(target).hold(entry.clone());
        }
        Ok(())
    }

    /// An arena pointer must not be assigned to a variable outside the arena.
    pub(super) fn check_arena_escape(&self, slot: usize, val: &Val, span: Span) -> Result<(), CompileError> {
        let depth = self.declared.get(&slot).copied().unwrap_or(0);
        let escapes = val.loans.iter().any(|l| match l.root {
            Root::Slot(arena) => {
                self.arenas.contains(&arena)
                    && self.declared.get(&arena).is_some_and(|at| *at > depth)
            }
            Root::Param(_) => false,
        });
        if escapes {
            return Err(self.arena_variable_error(slot, span));
        }
        Ok(())
    }
}
