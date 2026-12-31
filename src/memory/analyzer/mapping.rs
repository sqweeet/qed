//! Loans of a callee, translated into loans of the caller.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::sema::ir::TExpr;

use super::super::release::Release;
use super::super::summary::param_of;
use super::super::types::{add_types, TyId, ANY};
use super::super::value::{Held, Loan, Reach, Root, Val};
use super::place::{Place, Trusted};
use super::Analyzer;

/// The arguments of a call as the caller sees them.
pub(super) struct Args<'c> {
    pub sources: &'c [&'c TExpr],
    pub vals: Vec<Rc<Val>>,
}

impl Analyzer<'_> {
    /// `trusted` leaves out pointers between the nodes of one linked structure,
    /// see `Types::trusted_nodes`.
    pub(super) fn map_loan(&self, loan: &Loan, args: &Args, trusted: Option<&Trusted>, out: &mut Val) {
        let Some((index, arg)) = param_of(loan).and_then(|i| Some((i, args.vals.get(i)?))) else { return };
        out.raw |= arg.raw || arg.is_owned();
        match loan.reach {
            Reach::Whole => {
                arg.loans.iter().for_each(|l| out.add_loan(*l));
                out.literal |= arg.literal;
            }
            Reach::Inside | Reach::Cells => {
                for object in &arg.loans {
                    let part = object.part(loan.field, loan.ty);
                    let reach = if part.reach == Reach::Inside { loan.reach } else { part.reach };
                    out.add_loan(Loan { reach, ..part });
                }
            }
            Reach::Via => {
                let ty = &args.sources[index].ty;
                if self.ctx.types.is_aggregate(ty) {
                    // The pointers of a value struct are its own loans. An enum also borrows
                    // from the variable that owns its payload, but not its plain pointers.
                    let types = self.ctx.types;
                    let whole = types.is_data_enum(ty).then(|| types.id(ty));
                    let fits = |l: &&Loan| {
                        !l.reach.is_tied() || Some(l.ty) != whole && self.related(l.ty, loan.ty)
                    };
                    arg.loans.iter().filter(fits).for_each(|l| out.add_loan(*l));
                }
                if arg.is_owned() {
                    let place = Place { offset: loan.field, at: self.plain_field(self.ctx.types.id(ty), loan.field) };
                    self.load_entries(&arg.held, Root::Holder, place, loan.ty, trusted, out);
                    out.loans.retain(|l| l.root != Root::Holder);
                }
                for object in &arg.loans {
                    // The callee sees a plain pointer, but the elements of this
                    // buffer belong to the container.
                    let element = self.ctx.types.element(object.ty);
                    if object.reach == Reach::Cells && element.is_some_and(|ty| self.related(ty, loan.ty)) {
                        out.add_loan(Loan { reach: Reach::Inside, ..object.part(None, loan.ty) });
                    }
                    self.load_held(object, loan.field, loan.ty, trusted, out);
                    self.unknown_pointer(object, loan.field, loan.ty).into_iter().for_each(|l| out.add_loan(l));
                }
            }
            Reach::Beyond => {
                let mut first = Val::none();
                self.map_loan(&Loan { reach: Reach::Via, ty: ANY, ..*loan }, args, trusted, &mut first);
                self.reach_through(first.loans, loan.ty, trusted, out);
            }
        }
    }

    /// Everything of type `ty` that the objects at `first` lead to.
    fn reach_through(&self, first: Vec<Loan>, ty: TyId, trusted: Option<&Trusted>, out: &mut Val) {
        let types = self.ctx.types;
        let mut queue = first;
        let mut seen = BTreeSet::new();
        while let Some(at) = queue.pop() {
            if !seen.insert(at) {
                continue;
            }
            if at.reach.is_tied() {
                if self.related(at.ty, ty) {
                    out.add_loan(at);
                }
                if types.hides_pointers(at.ty) || types.contains(at.ty, ty) {
                    out.add_loan(at.part(None, ty));
                }
                if matches!(at.root, Root::Param(_)) {
                    out.add_loan(Loan::new(at.root, Reach::Via, ty, None));
                    out.add_loan(Loan::new(at.root, Reach::Beyond, ty, None));
                }
                let plain = Loan::new(at.root, Reach::Via, ty, None);
                if matches!(at.root, Root::Slot(_)) && !self.is_arena(at.root) && !self.is_nowhere(&plain) {
                    // An object without an owner is behind it.
                    out.add_loan(plain);
                }
            } else {
                out.add_loan(Loan::new(at.root, Reach::Beyond, ty, at.field));
            }
            let mut next = Val::none();
            self.load_held(&at, None, ANY, trusted, &mut next);
            queue.extend(next.loans);
            let mut same = Val::none();
            self.load_held(&at, None, ty, trusted, &mut same);
            if out.dead.is_none() {
                out.dead = same.dead;
            }
        }
    }

    /// Translates a borrow kept by the callee.
    pub(super) fn map_held(&self, held: &Held, args: &Args) -> Vec<Held> {
        let Some(loan) = held.loan.filter(|_| !held.is_own()) else { return vec![held.clone()] };
        let mut mapped = Val::none();
        self.map_loan(&loan, args, None, &mut mapped);
        let mut out: Vec<Held> = mapped.lasting().map(|l| Held { loan: Some(*l), ..held.clone() }).collect();
        out.extend(self.copied_behind(&mapped));
        out
    }

    /// Where the memory of a release was, seen from the caller, and its types.
    pub(super) fn released_places(
        &self,
        release: &Release,
        released: &[TyId],
        args: &Args,
    ) -> Vec<(Loan, Vec<TyId>)> {
        let mut out: Vec<(Loan, Vec<TyId>)> = Vec::new();
        for &ty in released {
            let mut found = Val::none();
            self.map_loan(&release.place(ty), args, None, &mut found);
            for loan in found.loans {
                // The callee released what an object owns, not the object.
                let reach = match loan.reach {
                    Reach::Whole | Reach::Via => continue,
                    Reach::Inside | Reach::Cells => Reach::Inside,
                    Reach::Beyond => Reach::Beyond,
                };
                let at = Loan::new(loan.root, reach, ANY, loan.field);
                match out.iter_mut().find(|(known, _)| *known == at) {
                    Some((_, types)) => add_types(types, &[ty]),
                    None => out.push((at, vec![ty])),
                }
            }
        }
        out
    }
}
