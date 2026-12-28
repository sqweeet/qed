//! Runs a function once per scenario and compares its exits with its entry.
use crate::prover::effects::World;
use crate::prover::hash::{HashMap, HashSet};
use crate::prover::linear::LinExpr;
use crate::prover::report::VerificationReport;
use crate::prover::solver::{Origin, Solver};
use crate::prover::symbolic::objects::Identity;
use crate::prover::symbolic::{FnVerifier, SymState, SymVal};
use crate::prover::VerifyMode;
use crate::sema::ir::TFunction;

use super::{Change, Known, Place, Returned, Scenario, Summaries};

type Exits = [(SymState, Option<SymVal>)];

/// A field of an object that exists at the entry.
struct Entry {
    place: Place,
    obj: usize,
    offset: usize,
    val: Option<SymVal>,
}

pub(super) fn scenario(
    func: &TFunction,
    world: &World,
    known: &Summaries,
    partition: &[usize],
    params: &[usize],
    solver: &mut Solver,
    read: &mut HashSet<String>,
) -> Option<Scenario> {
    let mut report = VerificationReport::new();
    let mut verifier = FnVerifier::new(func, world, known, VerifyMode::Hybrid, solver, &mut report);
    verifier.exits = Some(Vec::new());
    let mut state = SymState::default();

    // Parameters of one block share one object.
    let mut objects = vec![None; func.params.len()];
    for (i, (name, slot, ty)) in func.params.iter().enumerate() {
        let twin = params.iter().position(|&p| p == i).and_then(|pos| {
            (0..pos).find(|&j| partition[j] == partition[pos]).map(|j| params[j])
        });
        let val = match twin {
            Some(twin) => SymVal::Obj(objects[twin]?),
            None => {
                let identity = if params.contains(&i) { Identity::Param } else { Identity::New };
                verifier.parameter(&mut state, name, ty, identity, 0, Origin::Free)
            }
        };
        if let (true, SymVal::Obj(obj)) = (params.contains(&i), &val) {
            objects[i] = Some(*obj);
        }
        state.env.insert(*slot, val);
    }

    let mut inputs = HashMap::default();
    let mut entries = Vec::new();
    let mut seen = HashSet::default();
    for (param, (_, slot, _)) in func.params.iter().enumerate() {
        let place = Place { param, path: Vec::new() };
        match state.env.get(slot).cloned() {
            Some(SymVal::Obj(obj)) => {
                verifier.entries(&state, obj, &place, &mut seen, &mut inputs, &mut entries);
            }
            Some(val) => note_input(&state, &val, &place, &mut inputs),
            None => {}
        }
    }

    verifier.assume_contracts(&mut state, &func.requires);
    let verified = verifier.verify_block(&func.body, &mut state);
    read.extend(verifier.read_summaries.iter().map(|key| key.to_string()));
    verified.ok()?;
    let mut exits = verifier.exits.take()?;
    if !state.terminated {
        exits.push((state, None));
    }
    if exits.is_empty() {
        return None;
    }

    let effects = world.call_effects(&func.key);
    let changes = entries
        .into_iter()
        .map(|entry| {
            let field = world.field_index(verifier.objects[entry.obj].ty, entry.offset);
            let written = field.is_none_or(|i| effects.fields.contains(i));
            let change = if written { entry_change(&entry, &exits, &inputs) } else { Change::Same };
            (entry.place, change)
        })
        .collect();
    let is_exposed = |obj: usize| exits.iter().any(|(ex, _)| ex.exposed.contains(&obj));
    Some(Scenario {
        partition: partition.to_vec(),
        changes,
        deep: exits.iter().any(|(ex, _)| ex.deep),
        returned: verifier.returned(&objects, &exits, &inputs),
        exposed: params.iter().copied().filter(|&p| objects[p].is_some_and(is_exposed)).collect(),
        inputs,
    })
}

fn note_input(state: &SymState, val: &SymVal, place: &Place, inputs: &mut HashMap<usize, Place>) {
    let measure = match val {
        SymVal::Lin(e) | SymVal::Slice(e) => Some(e),
        SymVal::Str(id) => state.text.get(id),
        _ => None,
    };
    if let Some(LinExpr { constant: 0, terms }) = measure {
        if let [(var, 1)] = terms[..] {
            inputs.entry(var).or_insert_with(|| place.clone());
        }
    }
}

fn entry_change(entry: &Entry, exits: &Exits, inputs: &HashMap<usize, Place>) -> Change {
    let at = |ex: &SymState| ex.fields.get(&(entry.obj, entry.offset)).cloned();
    if let Some(first) = &entry.val {
        if exits.iter().all(|(ex, _)| at(ex).is_some_and(|val| val.same(first))) {
            return Change::Same;
        }
    }
    Change::Set(common(exits.iter().map(|(ex, _)| at(ex)), inputs))
}

/// The value all exits agree on, if a caller can express it.
fn common(
    mut vals: impl Iterator<Item = Option<SymVal>>,
    inputs: &HashMap<usize, Place>,
) -> Option<Known> {
    let known = |val: Option<SymVal>| {
        let (known, expr) = match val? {
            SymVal::Lin(e) => (Known::Lin(e.clone()), e),
            SymVal::Slice(e) => (Known::Len(e.clone()), e),
            SymVal::Null => return Some(Known::Null),
            _ => return None,
        };
        expr.terms.iter().all(|(var, _)| inputs.contains_key(var)).then_some(known)
    };
    let first = known(vals.next()?)?;
    vals.all(|val| known(val).as_ref() == Some(&first)).then_some(first)
}

impl FnVerifier<'_> {
    /// Lists the fields of an object and of everything known behind it.
    fn entries(
        &mut self,
        state: &SymState,
        obj: usize,
        place: &Place,
        seen: &mut HashSet<usize>,
        inputs: &mut HashMap<usize, Place>,
        out: &mut Vec<Entry>,
    ) {
        if !self.entry_objects.contains(&self.root(obj)) || !seen.insert(obj) {
            return;
        }
        for (_, ty, offset) in self.world.structs[self.objects[obj].ty].fields.clone() {
            let mut place = place.clone();
            place.path.push(offset);
            if let Some(inner) = self.world.struct_id(&ty) {
                let inner = self.inline_object(obj, offset, inner);
                self.entries(state, inner, &place, seen, inputs, out);
                continue;
            }
            let val = state.fields.get(&(obj, offset)).cloned();
            match &val {
                Some(SymVal::Obj(next)) => self.entries(state, *next, &place, seen, inputs, out),
                Some(val) => note_input(state, val, &place, inputs),
                None => {}
            }
            out.push(Entry { place, obj, offset, val });
        }
    }

    fn returned(
        &self,
        params: &[Option<usize>],
        exits: &Exits,
        inputs: &HashMap<usize, Place>,
    ) -> Returned {
        // A pointer with known fields may still be null, so an exit that
        // returns null takes nothing away.
        let mut results = Vec::new();
        for (ex, val) in exits {
            match val {
                Some(SymVal::Obj(obj)) => results.push((ex, *obj)),
                Some(SymVal::Null) => {}
                _ => return Returned::Unknown,
            }
        }
        let Some(&(_, first)) = results.first() else { return Returned::Unknown };
        if let Some(param) = params.iter().position(|&p| p == Some(first)) {
            let same = results.iter().all(|&(_, obj)| obj == first);
            return if same { Returned::Argument(param) } else { Returned::Unknown };
        }
        if !results.iter().all(|&(_, obj)| self.is_allocated(obj)) {
            return Returned::Unknown;
        }
        let layout = &self.world.structs[self.objects[first].ty].fields;
        let fields = layout.iter().filter_map(|&(_, _, offset)| {
            let vals = results.iter().map(|(ex, obj)| ex.fields.get(&(*obj, offset)).cloned());
            Some((offset, common(vals, inputs)?))
        });
        let exposed = |(ex, obj): &(&SymState, usize)| {
            self.targets(*obj).iter().any(|&o| ex.exposed.contains(&self.root(o)))
        };
        Returned::New { fields: fields.collect(), exposed: results.iter().any(exposed) }
    }
}
