//! Joins the states at the end of two branches.
use crate::prover::hash::HashMap;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::solver::{path_clauses, Cond, Origin, MAX_CLAUSES};
use crate::syntax::ast::Type;

use super::objects::Identity;
use super::values::MAX_BYTES;
use super::{FnVerifier, MachineInt, SymState, SymVal};

/// More changed values than this make every later query expensive.
const MAX_MERGED: usize = 8;

/// What the values that differ are equal to in each of the two branches.
#[derive(Default)]
struct Merged(Vec<Form>, Vec<Form>);

impl FnVerifier<'_> {
    /// `form` is the condition of the first branch.
    pub(super) fn join(&mut self, state: &mut SymState, form: &Form, then: SymState, other: SymState) {
        match (then.terminated, other.terminated) {
            (true, true) => return state.terminated = true,
            (true, false) => return *state = other,
            (false, true) => return *state = then,
            (false, false) => {}
        }
        let common = state.path.len();
        let mut out = SymState {
            env: HashMap::default(),
            path: std::mem::take(&mut state.path),
            opaque: then.opaque || other.opaque,
            skipped: then.skipped || other.skipped,
            terminated: false,
            fields: agree(&then.fields, &other.fields, SymVal::same),
            exposed: then.exposed.union(&other.exposed).copied().collect(),
            text: agree(&then.text, &other.text, LinExpr::eq),
            room: agree(&then.room, &other.room, LinExpr::eq),
            defined: std::mem::take(&mut state.defined),
            deep: then.deep || other.deep,
        };

        let mut merged = Merged::default();
        // A local that was not there before the branch is out of scope now.
        let mut slots: Vec<usize> = state.env.keys().copied().collect();
        slots.sort_unstable();
        let func = self.func;
        for slot in slots {
            if let (Some(a), Some(b)) = (then.env.get(&slot), other.env.get(&slot)) {
                let (name, ty) = (&func.slot_names[slot], &func.slot_types[slot]);
                let val = self.join_values(&mut out, name, ty, (a, &then), (b, &other), &mut merged);
                out.env.insert(slot, val);
            }
        }
        let mut changed: Vec<(usize, usize)> = then.fields.keys().copied().collect();
        changed.retain(|key| !out.fields.contains_key(key));
        changed.sort_unstable();
        for key in changed {
            let (Some(a), Some(b)) = (then.fields.get(&key), other.fields.get(&key)) else { continue };
            let measured = matches!(
                (a, b),
                (SymVal::Lin(_), SymVal::Lin(_)) | (SymVal::Slice(_), SymVal::Slice(_))
            );
            let ty = self.world.field_type(self.objects[key.0].ty, key.1);
            if let (true, Some(ty)) = (measured && merged.0.len() < MAX_MERGED, ty) {
                let val = self.join_values(&mut out, "__merged", ty, (a, &then), (b, &other), &mut merged);
                out.fields.insert(key, val);
            }
        }
        join_paths(&mut out, form, &then.path[common..], &other.path[common..], merged);
        *state = out;
    }

    fn join_values(
        &mut self,
        out: &mut SymState,
        name: &str,
        ty: &Type,
        (a, then): (&SymVal, &SymState),
        (b, other): (&SymVal, &SymState),
        merged: &mut Merged,
    ) -> SymVal {
        if a.same(b) {
            return a.clone();
        }
        let mut either = |me: &mut Self, a: &LinExpr, b: &LinExpr, name: &str, range| {
            let new = me.symbol(name.into(), range, Origin::Free);
            merged.0.push(Form::eq(&new, a));
            merged.1.push(Form::eq(&new, b));
            new
        };
        match (a, b) {
            // Facts about a pointer are used only where it is dereferenced.
            (SymVal::Null, SymVal::Obj(_)) => b.clone(),
            (SymVal::Obj(_), SymVal::Null) => a.clone(),
            (SymVal::Obj(x), SymVal::Obj(y)) if self.objects[*x].ty == self.objects[*y].ty => {
                SymVal::Obj(self.join_objects(out, (*x, then), (*y, other)))
            }
            (SymVal::Lin(x), SymVal::Lin(y)) => {
                let range = if *ty == Type::U8 { MachineInt::U8 } else { MachineInt::I64 }.bounds();
                SymVal::Lin(either(self, x, y, name, range))
            }
            (SymVal::Slice(x), SymVal::Slice(y)) => {
                let Type::Slice(elem) = ty else { return SymVal::Opaque };
                let range = (0, MAX_BYTES / self.elem_bytes(elem));
                SymVal::Slice(either(self, x, y, &format!("{name}.len"), range))
            }
            (SymVal::Str(x), SymVal::Str(y)) => {
                let id = self.new_string(None);
                if let (Some(x), Some(y)) = (self.known_len(then, *x), self.known_len(other, *y)) {
                    let len = either(self, &x, &y, &format!("{name}.len"), (0, MAX_BYTES - 1));
                    out.text.insert(id, len.clone());
                    out.room.insert(id, len);
                }
                SymVal::Str(id)
            }
            _ => self.havoc_value(name, ty, Origin::Lost),
        }
    }

    /// One of two objects. A field known to be the same in both stays known.
    fn join_objects(
        &mut self,
        out: &mut SymState,
        (a, then): (usize, &SymState),
        (b, other): (usize, &SymState),
    ) -> usize {
        let mut targets = self.targets(a);
        targets.extend(self.targets(b));
        targets.sort_unstable();
        targets.dedup();
        let new = self.new_object(self.objects[a].ty, Identity::OneOf(targets));
        for (_, _, offset) in &self.world.structs[self.objects[a].ty].fields {
            if let (Some(x), Some(y)) = (then.fields.get(&(a, *offset)), other.fields.get(&(b, *offset))) {
                if x.same(y) {
                    out.fields.insert((new, *offset), x.clone());
                }
            }
        }
        new
    }

    fn known_len(&self, state: &SymState, id: usize) -> Option<LinExpr> {
        let literal = self.strings[id].map(|len| LinExpr::constant(len as i128));
        literal.or_else(|| state.text.get(&id).cloned())
    }

    /// Any value: the assignments that lead here were not followed.
    pub(super) fn havoc_value(&mut self, name: &str, ty: &Type, origin: Origin) -> SymVal {
        if let Type::Pointer(inner) = ty {
            if let Some(id) = self.world.struct_id(inner) {
                return SymVal::Obj(self.new_object(id, Identity::Unknown { held: true }));
            }
        }
        self.fresh(name.into(), ty, origin)
    }
}

fn agree<K: Copy + Eq + std::hash::Hash, V: Clone>(
    a: &HashMap<K, V>,
    b: &HashMap<K, V>,
    same: impl Fn(&V, &V) -> bool,
) -> HashMap<K, V> {
    a.iter()
        .filter(|(key, x)| b.get(key).is_some_and(|y| same(x, y)))
        .map(|(key, x)| (*key, x.clone()))
        .collect()
}

/// Each branch includes its own guard. Its nested joins and the facts of its
/// early returns stay together with the values the branch assigned.
fn join_paths(state: &mut SymState, form: &Form, then: &[Cond], other: &[Cond], merged: Merged) {
    let then_guard = usize::from(!matches!(form, Form::True | Form::Opaque));
    let other_guard = usize::from(!matches!(form, Form::False | Form::Opaque));
    if merged.0.is_empty() && then.len() <= then_guard && other.len() <= other_guard {
        return;
    }
    let paths = path_clauses(&state.path);
    let alternatives = path_clauses(then).saturating_add(path_clauses(other));
    if merged.0.len() > MAX_MERGED || paths.saturating_mul(alternatives) > MAX_CLAUSES {
        // Loss of precision must not produce a spurious model.
        state.opaque = true;
        return;
    }
    let all = |eqs: Vec<Form>, path: &[Cond]| {
        let path = path.iter().map(|c| c.form().clone());
        eqs.into_iter().chain(path).reduce(Form::and).unwrap_or(Form::True)
    };
    state.assume(Form::or(all(merged.0, then), all(merged.1, other)));
}
