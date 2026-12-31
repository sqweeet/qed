//! What a call does to the caller: checks that its arguments fit together,
//! and applies the summary of the callee.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::is_closure;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::spot::Fresh;
use super::super::state::{add_drop, Except};
use super::super::summary::{param_of, Exit, Summary};
use super::super::types::{ANY, UNKNOWN};
use super::super::value::{Cause, Held, Loan, Owns, Reach, Root, Val, BEYOND};
use super::super::walk::direct_local;
use super::mapping::{Args, Mapped};
use super::Analyzer;

impl Analyzer<'_> {
    /// Applies what the callee may do and describes its result.
    pub(super) fn call_effects(
        &mut self,
        summary: Option<&Summary>,
        sources: &[&TExpr],
        vals: Vec<Val>,
        callee: &str,
        whole: &TExpr,
    ) -> Result<Val, CompileError> {
        let span = whole.span;
        let tracked = self.ctx.types.tracks(&whole.ty);
        let Some(summary) = summary else {
            self.state.empty.clear();
            self.forget_nulls(whole);
            let owned: Vec<Rc<Val>> = vals.iter().cloned().map(Rc::new).collect();
            self.pass_pieces(None, &owned, span);
            self.call_unknown(sources, &vals);
            // An `extern` function: nothing is known about its result.
            let id = self.fresh_id();
            return Ok(if tracked { Val { id, ..Val::raw() } } else { Val::none() });
        };
        let args = Args { sources, vals: vals.into_iter().map(Rc::new).collect() };
        self.check_args(summary, &args, callee)?;

        // Everything is translated first: the releases change what is known.
        let known = self.call_origins(summary, &args);
        let (result, copies) = match tracked {
            true => self.call_result(summary, &args, &whole.ty, span),
            false => (Val::none(), Vec::new()),
        };
        let mut result = Val { known: known && summary.result.known, pieces: self.given_pieces(summary, &args), ..result };
        let mut stores = self.stores_of_call(summary, &args);
        let moved = self.parts_moved(summary, &args, span);
        let mut releases = Vec::new();
        let mut behind = Vec::new();
        for (index, source) in sources.iter().enumerate() {
            for release in summary.releases_of(index) {
                // The way back may lead to the argument itself: it is not spared.
                let except = match release.via {
                    true => Except::default(),
                    false => Except { slot: direct_local(source), id: args.vals[index].id },
                };
                let released = summary.released_types(&release);
                for (at, types) in self.released_places(&release, &released, &args) {
                    self.note_releaser(&at, &release, &released, &args);
                    releases.push((at, types, except));
                    if release.via && at.reach.is_tied() && !behind.contains(&(index, at.root)) {
                        behind.push((index, at.root));
                    }
                }
            }
        }
        let chains = self.chains_behind(summary, &args);
        let replaced = || summary.exit.iter().flat_map(|e| e.replaced.iter().copied());
        for Fresh { param, offset, .. } in replaced().filter(|f| f.part.is_none()) {
            if let Some(root) = args.vals.get(param).and_then(|val| self.exact_root(val)) {
                let old = match self.went_back(summary, param, offset) {
                    true => self.state.root(root).held.clone(),
                    false => Vec::new(),
                };
                self.replace_field(root, offset);
                old.into_iter().filter(|h| h.is_own() && h.offset == Some(offset)).for_each(|h| self.state.root_mut(root).hold(h));
                if self.type_of(root).is_some_and(|ty| self.ctx.types.owns_field(ty, offset)) {
                    self.refresh_pieces(root, offset);
                }
            }
        }
        let returned = self.await_copies(&copies);
        let stored: Vec<Held> = stores.iter().flat_map(|(_, mapped)| mapped.copied.clone()).collect();
        self.await_copies(&stored);
        for (at, types, except) in releases {
            self.release_by_call(at, &types, Cause::Changed, span, except);
            self.released_part(at, &types, span);
        }
        self.call_losses(summary, &args, &behind, span);
        for fresh in replaced() {
            args.vals.get(fresh.param).into_iter().for_each(|val| self.refresh_arg(fresh, val, sources[fresh.param]));
        }
        self.pass_pieces(Some(summary), &args.vals, span);
        self.call_fields(summary, &args, whole);
        self.end_chains_behind(chains, &args, span);
        self.forget_nulls(whole);
        // The copies end with everything that the call releases above.
        for (_, mapped) in stores.iter_mut().rev() {
            mapped.copied = self.copies_from(self.pending.len() - mapped.copied.len());
        }
        result = self.with_copies(result, copies, returned);
        for (object, mapped) in stores {
            for entry in mapped.all() {
                self.hold_seen(&object, entry, &|target, own| target.outside(own), span)?;
            }
        }
        // Borrows inside a value that has a new owner live on there.
        self.place_args(summary, &args, span)?;
        self.place_moved(moved, span)?;
        self.state.vague |= summary.exit.is_none();
        Ok(result)
    }

    fn check_args(&mut self, summary: &Summary, args: &Args, callee: &str) -> Result<(), CompileError> {
        for (index, effect) in summary.params.iter().enumerate().take(args.vals.len()) {
            let (source, val) = (args.sources[index], args.vals[index].clone());
            let via = effect.changes_via.iter().map(|ty| (None, *ty)).collect();
            self.end_iterations(&val, &effect.changes, false, source.span);
            self.end_iterations(&val, &via, true, source.span);
            if effect.fills {
                self.lend_strings(source, &val, callee)?;
            }
            if effect.links {
                self.check_links(source, &val, callee)?;
            }
            if val.tied().any(|l| self.is_arena(l.root)) && !effect.releases.is_empty() {
                return Err(self.arena_release_error(source, callee));
            }
            for loan in val.tied().filter(|_| effect.escapes) {
                match loan.root {
                    Root::Param(param) => self.summary.params[param].escapes = true,
                    _ => return Err(self.outlives_error(loan, source.span)),
                }
            }
        }
        for read in &summary.reads {
            let Some(source) = param_of(read).and_then(|i| args.sources.get(i)) else { continue };
            let mut found = Val::none();
            self.map_loan(read, args, None, &mut found);
            if let Some(dead) = &found.dead {
                self.lend_at(dead.span);
                let what = match is_closure(&source.ty) {
                    true => "a variable that this closure uses".to_string(),
                    false => format!("a value stored in {}", self.quoted_place(source)),
                };
                return Err(self.dead_error(&what, dead, source.span));
            }
            let mut unknown = Val::none();
            for loan in found.loans.into_iter().filter(|l| !l.reach.is_tied()) {
                if !self.only_same_object(read, &loan, args) {
                    self.read_unknown(loan, None, &mut unknown);
                }
            }
            self.note_use(&unknown);
        }
        for take in &summary.takes {
            let Some(source) = param_of(take).and_then(|i| args.sources.get(i)) else { continue };
            let mut found = Val::none();
            self.map_loan(take, args, None, &mut found);
            if let Some(owner) = found.tied().next() {
                return Err(self.reached_take_error(source, owner, callee));
            }
            self.note_raw_take(&found);
        }
        self.check_clashes(summary, args, callee)
    }

    /// The callee stores strings it does not own through this pointer.
    fn lend_strings(&mut self, source: &TExpr, target: &Val, callee: &str) -> Result<(), CompileError> {
        if target.loans.iter().any(|l| self.ctx.types.is_owning_slice(l.ty)) {
            return Err(self.fill_error(source, callee));
        }
        for loan in &target.loans {
            if let Root::Param(index) = loan.root {
                self.summary.params[index].fills = true;
            }
        }
        Ok(())
    }

    /// Borrows that the callee leaves behind, with the objects that hold them.
    fn stores_of_call(&self, summary: &Summary, args: &Args) -> Vec<(Rc<Val>, Mapped)> {
        let mut out = Vec::new();
        for (into, entry) in summary.exit.iter().flat_map(|e| &e.kept) {
            let Some(object) = args.vals.get(*into).filter(|v| !v.is_owned()) else { continue };
            // A pointer from behind a plain field of the argument may lead to
            // another local, which knows its own borrows. One that stays inside
            // the same part of its root is not a borrow of the root.
            if let Some(loan) = entry.loan.filter(|l| entry.is_own() && !l.reach.is_tied()) {
                let mut found = Val::none();
                self.map_loan(&Loan { root: Root::Param(*into), ..loan }, args, None, &mut found);
                let inner = self.within_arg(*into, entry.offset, loan, args).map(|(root, _)| root);
                let tied = found.tied().filter(|l| Some(l.root) != inner).map(|l| Held { loan: Some(*l), within: None, ..entry.clone() });
                out.push((object.clone(), Mapped { known: tied.collect(), copied: self.copied_behind(&found) }));
            }
            // An unknown pointer matters only where the field counts as known.
            let unknown = entry.is_own() && entry.loan.is_some_and(|l| l.reach == Reach::Via);
            if unknown && !matches!(self.exact_root(object), Some(Root::Param(_))) {
                continue;
            }
            let parts = entry.loan.filter(|l| entry.is_own() && !l.reach.is_tied());
            if let Some((_, parts)) = parts.and_then(|l| self.within_arg(*into, entry.offset, l, args)) {
                let known = parts.into_iter().map(|w| Held { within: Some(w), ..entry.clone() }).collect();
                out.push((object.clone(), Mapped { known, copied: Vec::new() }));
                continue;
            }
            out.push((object.clone(), self.map_held(entry, args)));
        }
        for (into, entry) in &summary.stores {
            let mut object = Val::none();
            self.map_loan(into, args, None, &mut object);
            let object = Rc::new(object);
            let own = param_of(into).zip(entry.loan.filter(|l| l.root == into.root));
            let within = own.and_then(|(index, loan)| self.within_arg(index, Some(BEYOND), loan, args));
            let inside = |entry: Held| match &within {
                Some((root, parts)) if entry.loan.is_some_and(|l| l.root == *root) => {
                    parts.iter().map(|w| Held { within: Some(*w), ..entry.clone() }).collect()
                }
                _ => vec![entry],
            };
            let Mapped { known, copied } = self.map_held(entry, args);
            let all = |entries: Vec<Held>| entries.into_iter().flat_map(inside).map(|e| self.leave_captures(e)).collect();
            out.push((object, Mapped { known: all(known), copied: all(copied) }));
        }
        out
    }

    /// Inside a closure, what it captured looks like a part of the closure. A
    /// function that knows the captured object can change it on its own, so the
    /// borrow ends like any other borrow of that object.
    fn leave_captures(&self, entry: Held) -> Held {
        let is_known = entry.loan.is_some_and(|l| l.reach.is_tied());
        let within = entry.within.filter(|w| !is_known || !is_closure(&self.ctx.types.name(w.ty)));
        Held { within, ..entry }
    }

    /// The result with the borrows of the objects that it brings along, as the
    /// releases of the callee left them.
    fn with_copies(&mut self, mut result: Val, copies: Vec<Held>, first: usize) -> Val {
        let after = self.copies_from(first);
        if copies != after {
            let carriers = result.carriers.take();
            result.held.retain(|entry| !copies.contains(entry));
            after.into_iter().for_each(|entry| result.hold(entry));
            result.carriers = carriers;
        }
        result
    }

    /// The second part are borrows of objects that the callee copied a pointer
    /// to.
    fn call_result(&mut self, summary: &Summary, args: &Args, ty: &Type, span: Span) -> (Val, Vec<Held>) {
        let types = self.ctx.types;
        let result = &summary.result;
        let mut found = Val::none();
        // What an object owns is alive whenever it is read. Only a pointer from
        // a plain field may lead to something that was released before.
        let mut unknown = Val::none();
        for loan in &result.loans {
            let out = if summary.reads.contains(loan) { &mut unknown } else { &mut found };
            self.map_loan(loan, args, None, out);
        }
        let mut out = Val {
            owns: result.owns,
            text: result.text,
            raw: result.raw || found.raw || unknown.raw,
            literal: result.literal || found.literal || unknown.literal,
            lent: result.lent,
            ..Val::none()
        };
        found.loans.into_iter().for_each(|loan| out.add_loan(loan));
        for loan in unknown.loans {
            self.read_unknown(loan, None, &mut out);
        }
        let mut copies = Vec::new();
        for held in &result.held {
            let mapped = self.map_held(held, args);
            copies.extend(mapped.copied.iter().cloned());
            mapped.all().for_each(|entry| out.hold(entry));
        }
        out.carriers = result.carriers.clone();
        if out.owns == Owns::Yes {
            self.parts_from_args(summary, args, ty, span).into_iter().for_each(|entry| out.hold(entry));
            if !types.can_borrow(ty) {
                // It came out of an object that borrows something in another part.
                out.held.clear();
            }
            if !types.has_drop(ty) {
                // It owns nothing, so what it borrows are its own pointers.
                out.owns = Owns::No;
                out.raw = true;
                for entry in std::mem::take(&mut out.held) {
                    match entry.loan.filter(|l| l.root != Root::Holder) {
                        Some(loan) => out.add_loan(loan),
                        None if entry.dead.is_some() => out.dead = entry.dead,
                        None => out.hold(entry),
                    }
                }
            }
        }
        out = self.copied(out, ty);
        out.id = match result.loans.as_slice() {
            [Loan { root: Root::Param(index), reach: Reach::Whole, ty: id, .. }]
                if !out.raw && !out.literal && !types.is_owner_id(*id) =>
            {
                args.vals.get(*index).map_or(0, |v| v.id)
            }
            _ => 0,
        };
        if out.id == 0 {
            out.id = self.fresh_id();
        }
        copies.retain(|entry| out.held.contains(entry));
        (out, copies)
    }
}

impl Analyzer<'_> {
    /// Records what the caller finds in its objects after a `return` here.
    pub(super) fn note_exit(&mut self) {
        if self.state.vague {
            return;
        }
        for index in 0..self.func.params.len() {
            self.owner_lost(self.func.params[index].1, self.now);
        }
        let mut exit = Exit { replaced: self.state.replaced.clone(), kept: Vec::new() };
        for index in 0..self.func.params.len() {
            self.summary.params[index].hides |= !self.state.root(Root::Param(index)).known;
            for entry in self.state.root(Root::Param(index)).held.clone() {
                self.note_kept(index, entry, &mut exit);
            }
        }
        self.summary.leave(&exit);
        for ((param, field, _), fresh) in &self.state.dropped_via {
            add_drop(&mut self.summary.params[*param].drops_via, *field, fresh);
        }
        for ((param, field), fresh) in &self.state.cut_via {
            add_drop(&mut self.summary.params[*param].cuts_via, *field, fresh);
        }
        for ((param, field), fresh) in &self.state.dropped {
            add_drop(&mut self.summary.params[*param].drops, *field, fresh);
        }
        for ((param, field), fresh) in &self.state.cut {
            add_drop(&mut self.summary.params[*param].cuts, *field, fresh);
        }
    }

    fn note_kept(&mut self, index: usize, entry: Held, exit: &mut Exit) {
        if let Some(loan) = &entry.loan {
            // The caller decides whether it is dead.
            self.note_loan_use(loan, false);
        }
        if entry.offset == Some(BEYOND) {
            if entry.dead.is_some() {
                let store = (Loan::new(Root::Param(index), Reach::Via, ANY, None), Held { offset: None, ..entry }.without_ids());
                if !self.summary.stores.contains(&store) {
                    self.summary.stores.push(store);
                }
                return;
            }
            // `hold_at` has recorded a store through a plain pointer already.
            // This may be a borrow of an object that has moved here.
            let same = |l: &Loan| Loan { root: if l.root == Root::Holder { Root::Param(index) } else { l.root }, doubt: 0, ..*l };
            let loan = entry.loan.as_ref().map(same);
            let known = |(into, held): &(Loan, Held)| into.root == Root::Param(index) && held.loan == loan;
            if self.summary.stores.iter().any(known) {
                return;
            }
        }
        if let Some(loan) = entry.loan.filter(|l| l.ty == UNKNOWN) {
            if entry.offset != Some(BEYOND) {
                let ty = self.ctx.types.id(&self.func.params[index].2);
                self.note_move(Loan::new(Root::Param(index), Reach::Whole, ty, None), entry.offset, &loan);
            }
            return;
        }
        let loan = entry.loan.map(|l| Loan { doubt: 0, ..l });
        exit.kept.push((index, Held { loan, ..entry }.without_ids()));
    }
}
