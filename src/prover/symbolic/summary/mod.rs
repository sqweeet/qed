//! What a call does to the objects its arguments lead to. A summary describes
//! the state at the exits of a function in terms of the state at its entry.
mod apply;
mod extract;

use crate::prover::effects::{is_struct_ptr, World};
use crate::prover::hash::{HashMap, HashSet};
use crate::prover::linear::LinExpr;
use crate::prover::solver::Solver;
use crate::sema::ir::TFunction;

/// Every way in which the arguments can coincide gets its own scenario, and
/// their number explodes with the number of struct pointers.
const MAX_ALIAS_PARAMS: usize = 5;

pub(in crate::prover) type Summaries = HashMap<String, Summary>;

/// A field reached from an argument: pointer or inline fields to follow, then
/// the field itself. An empty place is the argument.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Place {
    param: usize,
    path: Vec<usize>,
}

/// A value in terms of the unknowns listed in `Scenario::inputs`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Known {
    Lin(LinExpr),
    Len(LinExpr),
    Null,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Change {
    Same,
    /// `None` if the exits disagree or the value cannot be expressed.
    Set(Option<Known>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Returned {
    Argument(usize),
    /// A new object with these fields.
    New { fields: Vec<(usize, Known)>, exposed: bool },
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::prover) struct Summary {
    /// The parameters that point to structs.
    params: Vec<usize>,
    scenarios: Vec<Scenario>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::prover) struct Scenario {
    /// Which of the parameters are the same object, as a restricted growth
    /// string. Parameters in different blocks are different objects.
    partition: Vec<usize>,
    /// The meaning of the unknowns at the entry.
    inputs: HashMap<usize, Place>,
    /// Every field known at the entry, sorted.
    changes: Vec<(Place, Change)>,
    /// Something that none of these places lead to may have changed as well.
    deep: bool,
    returned: Returned,
    /// Parameters whose address was stored somewhere.
    exposed: Vec<usize>,
}

/// Repeats the analysis until no summary changes. It starts without any, which
/// is the pessimistic answer, so every intermediate result is sound.
pub(in crate::prover) fn compute_summaries(
    functions: &[TFunction],
    world: &World,
    solver: &mut Solver,
) -> Summaries {
    let interesting: Vec<&TFunction> = functions
        .iter()
        .filter(|f| {
            world.struct_id(&f.return_type).is_some()
                || is_struct_ptr(&f.return_type)
                || f.params.iter().any(|(_, _, ty)| is_struct_ptr(ty))
        })
        .collect();
    let max_iters = functions.len().saturating_mul(2).clamp(16, 256);
    let mut current = Summaries::default();
    // A function is analysed again only when a summary it read has changed, so
    // the result equals a full recomputation.
    let mut reads: HashMap<&str, HashSet<String>> = HashMap::default();
    let mut changed: HashSet<String> = HashSet::default();
    for _ in 0..max_iters {
        let mut updates = Vec::new();
        for func in &interesting {
            if reads.get(func.key.as_str()).is_some_and(|read| read.is_disjoint(&changed)) {
                continue;
            }
            let (summary, read) = summarize(func, world, &current, solver);
            reads.insert(&func.key, read);
            if current.get(&func.key) != Some(&summary) {
                updates.push((func.key.clone(), summary));
            }
        }
        if updates.is_empty() {
            break;
        }
        changed = updates.iter().map(|(key, _)| key.clone()).collect();
        current.extend(updates);
    }
    current
}

fn summarize(
    func: &TFunction,
    world: &World,
    known: &Summaries,
    solver: &mut Solver,
) -> (Summary, HashSet<String>) {
    let params: Vec<usize> =
        (0..func.params.len()).filter(|&i| is_struct_ptr(&func.params[i].2)).collect();
    let mut read = HashSet::default();
    let mut scenarios = Vec::new();
    if params.len() <= MAX_ALIAS_PARAMS {
        for partition in partitions(params.len()) {
            // Pointers of unrelated types are never the same object.
            let same_type = |i: usize| {
                let first = partition.iter().position(|&block| block == partition[i]);
                first.is_none_or(|first| func.params[params[first]].2 == func.params[params[i]].2)
            };
            if (0..params.len()).all(same_type) {
                scenarios.extend(extract::scenario(func, world, known, &partition, &params, solver, &mut read));
            }
        }
    }
    (Summary { params, scenarios }, read)
}

/// All partitions of `n` items as restricted growth strings.
fn partitions(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|prefix: Vec<usize>| {
                let blocks = prefix.iter().max().map_or(0, |max| max + 1);
                (0..=blocks).map(move |block| [prefix.as_slice(), &[block]].concat())
            })
            .collect();
    }
    out
}
