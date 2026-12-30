//! Applies the summary of a callee to the state of its caller.
use crate::prover::effects::Effects;
use crate::prover::hash::HashMap;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::symbolic::objects::Identity;
use crate::prover::symbolic::{FnVerifier, SymState, SymVal};
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::{Change, Known, Place, Returned, Scenario, Summary};

impl<'a> FnVerifier<'a> {
    /// The scenario in which the same parameters coincide as in this call. If
    /// two arguments only may be the same object, there is none.
    pub(in crate::prover::symbolic) fn select_scenario(
        &self,
        summary: &'a Summary,
        state: &SymState,
        vals: &[SymVal],
    ) -> Option<&'a Scenario> {
        let mut labels: Vec<usize> = Vec::with_capacity(summary.params.len());
        for (i, &param) in summary.params.iter().enumerate() {
            let mut label = labels.iter().max().map_or(0, |max| max + 1);
            match vals[param] {
                SymVal::Obj(obj) => {
                    for j in 0..i {
                        let SymVal::Obj(other) = vals[summary.params[j]] else { continue };
                        if obj == other {
                            label = labels[j];
                        } else if self.may_overlap(state, obj, other) {
                            return None;
                        }
                    }
                }
                // The callee cannot use it.
                SymVal::Null => {}
                _ => return None,
            }
            labels.push(label);
        }
        summary.scenarios.iter().find(|s| s.partition == labels)
    }

    /// Returns the result if the summary says what it is.
    pub(in crate::prover::symbolic) fn apply_scenario(
        &mut self,
        scenario: &Scenario,
        state: &mut SymState,
        vals: &[SymVal],
        args: &[TExpr],
        ret_ty: &Type,
        effects: &Effects,
    ) -> Option<SymVal> {
        // Everything is read before anything is written.
        let mut inputs = HashMap::default();
        for (&var, place) in &scenario.inputs {
            if let Some(val) = self.read_place(state, vals, place) {
                let measure = match &val {
                    SymVal::Lin(e) | SymVal::Slice(e) => Some(e.clone()),
                    SymVal::Str(_) => Some(self.text_len(state, &val)),
                    _ => None,
                };
                measure.into_iter().for_each(|e| drop(inputs.insert(var, e)));
            }
        }
        let mut after = Vec::new();
        let mut lost = scenario.deep;
        for (place, change) in &scenario.changes {
            let Some((&offset, path)) = place.path.split_last() else { continue };
            let owner = Place { param: place.param, path: path.to_vec() };
            let Some(SymVal::Obj(obj)) = self.read_place(state, vals, &owner) else {
                lost |= *change != Change::Same;
                continue;
            };
            match change {
                Change::Same => {
                    let val = state.fields.get(&(obj, offset)).cloned();
                    after.extend(val.map(|val| (obj, offset, false, Some(val))));
                }
                Change::Set(known) => {
                    let val = known.as_ref().and_then(|known| substitute(known, &inputs));
                    after.push((obj, offset, true, val));
                }
            }
        }

        if lost {
            self.call_effects(state, vals, args, effects);
        } else if effects.text {
            state.text.clear();
        }
        for (obj, offset, written, _) in &after {
            if *written {
                self.lose_field(state, *obj, *offset);
            }
        }
        for (obj, offset, _, val) in after {
            // Every value describes the state after the call, so the order of
            // aliases does not matter.
            val.into_iter().for_each(|val| self.learn_field(state, obj, offset, val));
        }
        for &param in &scenario.exposed {
            self.expose(state, &vals[param]);
        }

        match &scenario.returned {
            Returned::Argument(param) => Some(vals[*param].clone()),
            Returned::New { fields, exposed } => {
                let target = if let Type::Pointer(inner) = ret_ty { inner } else { ret_ty };
                let obj = self.new_object(self.world.struct_id(target)?, Identity::New);
                for (offset, known) in fields {
                    if let Some(val) = substitute(known, &inputs) {
                        self.learn_field(state, obj, *offset, val);
                    }
                }
                if *exposed {
                    state.exposed.insert(obj);
                }
                Some(SymVal::Obj(obj))
            }
            Returned::Unknown => None,
        }
    }

    /// A field has this value now. The callee may have had a reason for it that
    /// its summary does not tell, so say again that some fields are natural.
    fn learn_field(&mut self, state: &mut SymState, obj: usize, offset: usize, val: SymVal) {
        if let (SymVal::Lin(e), true) = (&val, self.world.is_natural(self.objects[obj].ty, offset)) {
            let natural = Form::le(&LinExpr::constant(0), e);
            // A fact that says nothing new only gets in the way.
            if !self.solver.holds_by_range(&natural) {
                state.assume(natural);
            }
        }
        state.fields.insert((obj, offset), val);
    }

    fn read_place(&mut self, state: &mut SymState, vals: &[SymVal], place: &Place) -> Option<SymVal> {
        let mut val = vals[place.param].clone();
        for &offset in &place.path {
            let SymVal::Obj(obj) = val else { return None };
            let ty = self.world.field_type(self.objects[obj].ty, offset)?.clone();
            val = self.load_field(state, obj, offset, &ty);
        }
        Some(val)
    }
}

fn substitute(known: &Known, inputs: &HashMap<usize, LinExpr>) -> Option<SymVal> {
    let apply = |e: &LinExpr| {
        e.terms.iter().try_fold(LinExpr::constant(e.constant), |sum, (var, factor)| {
            sum.add_scaled(inputs.get(var)?, *factor)
        })
    };
    Some(match known {
        Known::Lin(e) => SymVal::Lin(apply(e)?),
        Known::Len(e) => SymVal::Slice(apply(e)?),
        Known::Null => SymVal::Null,
    })
}
