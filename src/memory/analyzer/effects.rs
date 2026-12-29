//! What a call does to the caller: checks that its arguments fit together,
//! and applies the summary of the callee.

use std::rc::Rc;

use crate::diagnostics::CompileError;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::state::{add_drop, Ending, Except, Fate};
use super::super::summary::{param_of, Exit, Summary};
use super::super::types::{ANY, UNKNOWN};
use super::super::value::{Cause, Held, Loan, Owns, Reach, Release, Root, Val, BEYOND};
use super::super::walk::direct_local;
use super::borrow::Released;
use super::mapping::Args;
use super::place::Trusted;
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
            // An `extern` function: nothing is known about its result.
            let id = self.fresh_id();
            return Ok(if tracked { Val { id, ..Val::raw() } } else { Val::none() });
        };
        let args = Args { sources, vals: vals.into_iter().map(Rc::new).collect() };
        self.check_args(summary, &args, callee)?;

        // Everything is translated first: the releases change what is known.
        let result = if tracked { self.call_result(summary, &args, &whole.ty) } else { Val::none() };
        let stores = self.stores_of_call(summary, &args);
        let mut releases = Vec::new();
        for (index, source) in sources.iter().enumerate() {
            for release in summary.releases_of(index) {
                // The way back may lead to the argument itself: it is not spared.
                let except = match release.via {
                    true => Except::default(),
                    false => Except { slot: direct_local(source), id: args.vals[index].id },
                };
                for (at, types) in self.released_places(&release, summary, &args) {
                    releases.push((at, types, except));
                }
            }
        }
        for (index, offset) in summary.exit.iter().flat_map(|e| e.replaced.iter().copied()) {
            if let Some(root) = args.vals.get(index).and_then(|val| self.exact_root(val)) {
                self.replace_field(root, offset);
            }
        }
        for (at, types, except) in releases {
            self.release_at(at, &types, Cause::Changed, span, except);
        }
        self.call_fields(summary, &args.vals, span);
        for (object, entry) in stores {
            self.hold_seen(&object, entry, &|target, own| target.outside(own), span)?;
        }
        // Borrows inside a consumed argument live on wherever it went.
        for val in args.vals.iter().filter(|v| v.is_owned()) {
            for object in args.vals.iter().filter(|o| o.tied().next().is_some()) {
                self.hold_part(object, None, &val.held, span)?;
            }
        }
        self.state.vague |= summary.exit.is_none();
        Ok(result)
    }

    fn check_args(&mut self, summary: &Summary, args: &Args, callee: &str) -> Result<(), CompileError> {
        for (index, effect) in summary.params.iter().enumerate().take(args.vals.len()) {
            let (source, val) = (args.sources[index], args.vals[index].clone());
            self.end_iterations(&val, &effect.changes, source.span);
            if effect.fills {
                self.lend_strings(source, &val, callee)?;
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
                let what = format!("a value stored in {}", self.quoted_place(source));
                return Err(self.dead_error(&what, dead, source.span));
            }
            let mut unknown = Val::none();
            for loan in found.loans.into_iter().filter(|l| !l.reach.is_tied()) {
                self.read_unknown(loan, &mut unknown);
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

    /// The callee uses some memory after it released other memory. That is an
    /// error if the arguments make both the same.
    fn check_clashes(&mut self, summary: &Summary, args: &Args, callee: &str) -> Result<(), CompileError> {
        for clash in &summary.clashes {
            let Some(index) = param_of(&clash.used).filter(|i| *i < args.vals.len()) else { continue };
            let Some(owner) = args.vals.get(clash.by.param) else { continue };
            let same_pointer = args.vals[index].id != 0 && args.vals[index].id == owner.id;
            if clash.used.reach == Reach::Whole && same_pointer && !clash.by.via {
                // An object is never a part of itself, but a plain pointer in
                // it may lead back to its owner.
                continue;
            }
            for (at, types) in self.released_places(&clash.by, summary, args) {
                let doubt = match at.root {
                    Root::Param(param) => {
                        self.doubt_of(Release { param, via: !at.reach.is_tied(), field: at.field })
                    }
                    _ => 0,
                };
                let nodes = self.trusted_nodes(&at);
                let mut used = Val::none();
                let any_node = types.iter().any(|ty| self.ctx.types.is_link(*ty));
                let trusted = Trusted { root: at.root, nodes, any_node };
                self.map_loan(&clash.used, args, Some(&trusted), &mut used);
                let released =
                    Released { at, types: &types, doubt, nodes: Vec::new(), table: self.ctx.types };
                let fates: Vec<Fate> = used.loans.iter().map(|l| released.loan(l)).collect();
                for (loan, fate) in used.loans.iter().zip(fates) {
                    match fate {
                        Fate::Keep => {}
                        Fate::End => {
                            let alone = clash.by.param == index;
                            return Err(self.argument_conflict_error(args.sources[index], at.root, callee, alone));
                        }
                        Fate::Doubt(doubt) => self.note_loan_use(&Loan { doubt, ..*loan }),
                    }
                }
            }
        }
        Ok(())
    }

    /// The callee stores strings it does not own through this pointer.
    fn lend_strings(&mut self, source: &TExpr, target: &Val, callee: &str) -> Result<(), CompileError> {
        if target.loans.iter().any(|l| self.ctx.types.is_str_slice(l.ty)) {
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
    fn stores_of_call(&self, summary: &Summary, args: &Args) -> Vec<(Rc<Val>, Held)> {
        let mut out = Vec::new();
        for (into, entry) in summary.exit.iter().flat_map(|e| &e.kept) {
            let Some(object) = args.vals.get(*into).filter(|v| !v.is_owned()) else { continue };
            // An unknown pointer matters only where the field counts as known.
            let unknown = entry.is_own() && entry.loan.is_some_and(|l| l.reach == Reach::Via);
            if unknown && !matches!(self.exact_root(object), Some(Root::Param(_))) {
                continue;
            }
            out.extend(self.map_held(entry, args).into_iter().map(|e| (object.clone(), e)));
        }
        for (into, entry) in &summary.stores {
            let mut object = Val::none();
            self.map_loan(into, args, None, &mut object);
            let object = Rc::new(object);
            out.extend(self.map_held(entry, args).into_iter().map(|e| (object.clone(), e)));
        }
        out
    }

    fn call_result(&mut self, summary: &Summary, args: &Args, ty: &Type) -> Val {
        let types = self.ctx.types;
        let result = &summary.result;
        let mut found = Val::none();
        for loan in &result.loans {
            self.map_loan(loan, args, None, &mut found);
        }
        let mut out = Val {
            owns: result.owns,
            text: result.text,
            raw: result.raw || found.raw,
            literal: result.literal || found.literal,
            lent: result.lent,
            ..Val::none()
        };
        for loan in found.loans {
            self.read_unknown(loan, &mut out);
        }
        for held in &result.held {
            self.map_held(held, args).into_iter().for_each(|entry| out.hold(entry));
        }
        if out.owns == Owns::Yes {
            self.parts_from_args(summary, args, ty).into_iter().for_each(|entry| out.hold(entry));
            if !types.has_drop(ty) {
                out.owns = Owns::No;
                out.raw = true;
            }
        }
        out.id = match result.loans.as_slice() {
            [Loan { root: Root::Param(index), reach: Reach::Whole, .. }] if !out.raw && !out.literal => {
                args.vals.get(*index).map_or(0, |v| v.id)
            }
            _ => 0,
        };
        if out.id == 0 {
            out.id = self.fresh_id();
        }
        out
    }

    /// A new object may contain consumed arguments, or parts that the callee
    /// took out of the others, as `pop` does.
    fn parts_from_args(&self, summary: &Summary, args: &Args, ty: &Type) -> Vec<Held> {
        let mut out = Vec::new();
        if *ty == Type::Str {
            return out;
        }
        for entry in args.vals.iter().filter(|v| v.is_owned()).flat_map(|v| &v.held) {
            let inside = |l: Loan| if l.root == Root::Holder { Loan { reach: Reach::Inside, field: None, ..l } } else { l };
            out.push(Held { offset: None, loan: entry.loan.map(inside), ..entry.clone() });
        }
        let parts = self.ctx.types.released_with(ty);
        let text = self.ctx.types.id(&Type::Str);
        for (index, val) in args.vals.iter().enumerate() {
            let Some(effect) = summary.params.get(index) else { continue };
            let taken = effect.releases.iter().filter(|(_, t)| *t != text && parts.binary_search(t).is_ok());
            for (field, ty) in taken {
                for object in val.tied() {
                    out.extend(self.held_by_part(&object.part(*field, *ty)));
                }
            }
        }
        out
    }
}

impl Analyzer<'_> {
    /// Records what the caller finds in its objects after a `return` here.
    pub(super) fn note_exit(&mut self) {
        if self.state.vague {
            return;
        }
        let mut exit = Exit { replaced: self.state.replaced.clone(), kept: Vec::new() };
        for index in 0..self.func.params.len() {
            for entry in self.state.root(Root::Param(index)).held.clone() {
                self.note_kept(index, entry, &mut exit);
            }
        }
        self.summary.leave(&exit);
        for ((param, field), fresh) in &self.state.dropped {
            add_drop(&mut self.summary.params[*param].drops, *field, fresh);
        }
    }

    fn note_kept(&mut self, index: usize, entry: Held, exit: &mut Exit) {
        if let Some(loan) = &entry.loan {
            // The caller decides whether it is dead.
            self.note_loan_use(loan);
        }
        if entry.offset == Some(BEYOND) {
            if entry.dead.is_some() {
                let store = (Loan::new(Root::Param(index), Reach::Via, ANY, None), Held { offset: None, ..entry });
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
        if entry.loan.is_some_and(|l| l.ty == UNKNOWN) {
            return;
        }
        let loan = entry.loan.map(|l| Loan { doubt: 0, ..l });
        exit.kept.push((index, Held { loan, ..entry }));
    }
}
