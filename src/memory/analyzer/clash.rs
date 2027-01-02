//! A callee uses some memory after it released other memory. That is an error
//! if the arguments make both the same.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::diagnostics::CompileError;
use crate::sema::ir::TExpr;

use super::super::release::{Clash, Later, Release};
use super::super::state::{Ending, Fate};
use super::super::summary::{param_of, Summary};
use super::super::types::{TyId, UNKNOWN};
use super::super::value::{Loan, Reach, Root, Val};
use super::super::walk::{direct_field, direct_local};
use super::borrow::Released;
use super::mapping::Args;
use super::place::Trusted;
use super::Analyzer;

/// The calls that made the releases of one number in `Analyzer::doubts`.
#[derive(Debug, Default)]
pub(super) struct Releasers {
    /// The object that was passed, with what the callee released in it.
    calls: BTreeSet<(Loan, Release, Vec<TyId>)>,
    /// Some release came from elsewhere, or the object is not known.
    unknown: bool,
}

impl Analyzer<'_> {
    pub(super) fn check_clashes(&mut self, summary: &Summary, args: &Args, callee: &str) -> Result<(), CompileError> {
        for clash in &summary.clashes {
            let (Some(index), by) = (param_of(&clash.used), clash.by.param) else { continue };
            if index.max(by) >= args.vals.len() {
                continue;
            }
            let types = summary.released_types(&clash.by);
            if let Some(owner) = self.clash(clash, &types, args) {
                let object = args.vals[index].single_loan().filter(|_| index == by && !args.vals[index].is_owned());
                let ty = self.ctx.types.id(&args.sources[index].ty);
                if !object.is_some_and(|object| self.ask_caller(Loan { ty, ..object }, clash, &types)) {
                    return Err(self.clash_error(args.sources[index], owner, callee, by == index));
                }
            }
        }
        for Later { object, clash, types } in &summary.later {
            let Some(source) = param_of(object).and_then(|index| args.sources.get(index)) else { continue };
            let place = TExpr { ty: self.ctx.types.name(object.ty), ..TExpr::clone(source) };
            let mut found = Val::none();
            self.map_loan(object, args, None, &mut found);
            for object in found.loans {
                if self.is_nowhere(&object) {
                    continue;
                }
                let mut val = Val { id: self.fresh_id(), ..Val::none() };
                val.add_loan(object);
                let object_alone = Args { sources: &[&place], vals: vec![Rc::new(val)] };
                if let Some(owner) = self.clash(clash, types, &object_alone) {
                    if !self.ask_caller(object, clash, types) {
                        return Err(self.clash_error(source, owner, callee, true));
                    }
                }
            }
        }
        Ok(())
    }

    /// An object that moved into a plain field has no owner, so nobody knows
    /// where its pointers lead. The next attempt lends it instead.
    fn clash_error(&mut self, source: &TExpr, owner: Root, callee: &str, alone: bool) -> CompileError {
        self.plain_moves.clone().into_iter().for_each(|at| self.lend_at(at));
        self.argument_conflict_error(source, owner, callee, alone)
    }

    /// The owner of memory that both sides of the clash may mean.
    fn clash(&mut self, clash: &Clash, types: &[TyId], args: &Args) -> Option<Root> {
        let index = param_of(&clash.used)?;
        let owner = &args.vals[clash.by.param];
        let same_pointer = args.vals[index].id != 0 && args.vals[index].id == owner.id;
        let is_copy = self.ctx.types.is_owner_id(clash.used.ty);
        if clash.used.reach == Reach::Whole && same_pointer && !clash.by.via && !is_copy {
            // An object is never a part of itself, but a plain pointer in
            // it may lead back to its owner.
            return None;
        }
        for (at, types) in self.released_places(&clash.by, types, args) {
            let doubt = match at.root {
                Root::Param(param) => self.doubt_of(Release { param, via: !at.reach.is_tied(), field: at.field, chain: clash.by.chain }),
                _ => 0,
            };
            let mut nodes = self.trusted_nodes(&at);
            nodes.extend(self.nodes_of(&clash.by, args.sources[clash.by.param]));
            if clash.by.chain {
                nodes.clear();
            }
            if clash.nodes {
                nodes.push(clash.used.ty);
            }
            let mut used = Val::none();
            let any_node = types.iter().any(|ty| self.ctx.types.is_link(*ty));
            let trusted = Trusted { root: at.root, nodes: nodes.clone(), any_node };
            self.map_loan(&clash.used, args, Some(&trusted), &mut used);
            if is_copy {
                used = self.copied(used, &self.ctx.types.name(clash.used.ty));
            }
            let released = Released { at, types: &types, doubt, nodes: Vec::new(), table: self.ctx.types };
            let fates: Vec<Fate> = used.loans.iter().map(|l| released.loan(l)).collect();
            for (loan, fate) in used.loans.iter().zip(fates) {
                match fate {
                    Fate::Keep => {}
                    _ if self.is_nowhere(loan) => {}
                    Fate::End | Fate::EndIn(_) => return Some(at.root),
                    Fate::Doubt(doubt) => self.note_loan_use(&Loan { doubt, ..*loan }, nodes.contains(&loan.ty)),
                }
            }
        }
        None
    }

    /// The one object of the caller that this argument surely is: what a plain
    /// field of a parameter has led to all the time.
    pub(super) fn same_object(&self, source: &TExpr, val: &Val) -> Option<Loan> {
        let loan = val.single_loan().filter(|_| !val.is_owned())?;
        let is_exact = matches!(loan.root, Root::Param(_)) && loan.reach == Reach::Via && loan.field.is_some();
        let ty = self.ctx.types.id(&source.ty);
        // `w.items[i]` and `w.part.a` have the field of `items` and `part`, but
        // that field leads to several objects.
        let field = self.type_of(loan.root).and_then(|root| self.ctx.types.pointee(root)).and_then(|layout| {
            layout.fields.iter().find(|(_, _, at)| Some(*at) == loan.field).map(|(_, field, _)| self.ctx.types.id(field))
        });
        // `w.next.peer` has the field `next` too, whatever types these have. So
        // only a field that is read straight from the parameter counts.
        let named = || self.field_names.get(&direct_local(source)?).copied();
        let is_direct = direct_field(source).or_else(named).is_some_and(|(slot, offset)| {
            loan.field == Some(offset) && self.exact_root(&self.state.slot(slot)) == Some(loan.root)
        });
        let is_exact = is_exact && is_direct && field == Some(ty);
        (is_exact && self.is_as_before()).then_some(Loan { ty, doubt: 0, ..loan })
    }

    /// A release that `release_at` is about to number comes from this call.
    pub(super) fn note_releaser(&mut self, at: &Loan, release: &Release, types: &[TyId], args: &Args) {
        let Root::Param(param) = at.root else { return };
        let doubt = self.doubt_of(Release { param, via: !at.reach.is_tied(), field: at.field, chain: false });
        let object = self.same_object(args.sources[release.param], &args.vals[release.param]);
        let known = self.releasers.entry(doubt).or_default();
        match object {
            Some(object) => {
                known.calls.insert((object, *release, types.to_vec()));
            }
            None => known.unknown = true,
        }
    }

    pub(super) fn note_other_releaser(&mut self, doubt: u16) {
        self.releasers.entry(doubt).or_default().unknown = true;
    }

    /// The callee reads the plain pointer `read` of an argument, which is
    /// `loan` here. True if only earlier calls with the same object may have
    /// ended it: the caller looks into that object then.
    pub(super) fn only_same_object(&mut self, read: &Loan, loan: &Loan, args: &Args) -> bool {
        let Some(object) = param_of(read).and_then(|index| self.same_object(args.sources[index], &args.vals[index])) else { return false };
        let mut calls: Vec<(Loan, Release, Vec<TyId>)> = Vec::new();
        for doubt in self.state.released.iter().filter(|doubt| self.may_end(**doubt, loan)) {
            let Some(known) = self.releasers.get(doubt).filter(|r| !r.unknown) else { return false };
            if known.calls.iter().any(|(other, ..)| *other != object) {
                return false;
            }
            calls.extend(known.calls.iter().cloned());
        }
        for (_, by, types) in &calls {
            let clash = Clash { used: Loan { doubt: 0, ..*read }, by: *by, nodes: false };
            self.ask_caller(object, &clash, types);
        }
        !calls.is_empty()
    }

    /// Both sides are inside one object that a parameter leads to, where this
    /// function sees no difference. False if its caller sees none either.
    fn ask_caller(&mut self, object: Loan, clash: &Clash, types: &[TyId]) -> bool {
        let is_known = matches!(object.root, Root::Param(_)) && object.reach != Reach::Whole;
        if !is_known || !self.is_as_before() {
            return false;
        }
        let used = Loan { root: Root::Param(0), ..clash.used };
        let clash = Clash { used, by: Release { param: 0, ..clash.by }, ..*clash };
        self.summary.later.insert(Later { object: Loan { doubt: 0, ..object }, clash, types: types.to_vec() });
        true
    }

    /// The caller answers for the moment of its call. So no plain field that
    /// it knows may have a new value since then.
    fn is_as_before(&self) -> bool {
        let is_new = |loan: Option<Loan>| loan.is_none_or(|l| l.ty != UNKNOWN);
        let same = |index| {
            let state = self.state.root(Root::Param(index));
            state.known && !state.held.iter().any(|h| is_new(h.loan))
        };
        !self.state.vague
            && self.state.replaced.is_empty()
            && self.summary.stores.is_empty()
            && self.summary.moves.is_empty()
            && (0..self.func.params.len()).all(same)
    }

    /// The object of an argument may be a part of something. Then its own type
    /// tells which nodes it leads to, see `Types::trusted_nodes`.
    fn nodes_of(&self, release: &Release, source: &TExpr) -> Vec<TyId> {
        self.ctx.types.trusted_nodes(&source.ty, release.field.filter(|_| !release.via))
    }
}
