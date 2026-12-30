//! Decides implications between linear facts over machine integers.
mod conj;
mod eliminate;
mod path;
mod symbols;

use std::collections::BTreeMap;

use super::hash::HashMap;
use super::linear::{count_clauses, Form, LinExpr};
use conj::Verdict;
use path::{form_vars, split, Owners};

pub use path::Cond;
pub use symbols::{Origin, Symbol};

/// The most alternatives one query may expand to.
pub const MAX_CLAUSES: usize = 64;

/// The work one attempt at a function may cost, counted in rows. Beyond it
/// nothing is decided any more, so what is left gets a check at run time. The
/// count does not depend on the machine, so neither does a verdict.
const WORK: usize = 10_000_000;

#[derive(Debug)]
pub enum ProveOutcome {
    Proven,
    Disproven(Counterexample),
    Unknown,
}

#[derive(Debug)]
pub struct Counterexample {
    pub values: BTreeMap<usize, i128>,
    /// The model picks a value for a field of a borrowed object that the goal
    /// depends on.
    pub uses_fields: bool,
    /// It picks a value that a loop has at some turn, see `Origin::Loop`.
    pub uses_loops: bool,
    /// Every value is one of an input, so nothing else has to happen first.
    pub inputs_only: bool,
}

/// Holds the unknowns of the current function and everything decided about
/// them. Verdicts are cached by the identity of the assumptions and by the
/// content of each independent group of rows: paths grow by a fact per query,
/// so nearly every group was already decided by the previous one.
pub struct Solver {
    symbols: Vec<Symbol>,
    owners: Owners,
    groups: HashMap<Vec<Cond>, Verdict>,
    rows: HashMap<Vec<LinExpr>, Verdict>,
    /// What is left of `WORK`.
    left: usize,
}

impl Default for Solver {
    fn default() -> Self {
        Self {
            symbols: Vec::new(),
            owners: Owners::default(),
            groups: HashMap::default(),
            rows: HashMap::default(),
            left: WORK,
        }
    }
}

impl Solver {
    /// Forgets the unknowns of the previous function. Decided rows stay: they
    /// include the ranges they were decided with.
    pub fn start_function(&mut self) {
        self.symbols.clear();
        self.groups.clear();
        self.left = WORK;
        if self.rows.len() > 1 << 16 {
            self.rows.clear();
        }
    }

    pub fn add_symbol(&mut self, symbol: Symbol) -> usize {
        self.symbols.push(symbol);
        self.symbols.len() - 1
    }

    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }

    pub fn symbol(&self, id: usize) -> &Symbol {
        &self.symbols[id]
    }

    /// How much work is left for this attempt at the function.
    pub fn left(&self) -> usize {
        self.left
    }

    pub fn proven(&mut self, path: &[Cond], goal: &Form) -> bool {
        matches!(self.prove(path, true, goal), ProveOutcome::Proven)
    }

    /// `opaque` says that an assumption of the path could not be expressed, so
    /// a model of the others is not a counterexample.
    pub fn prove(&mut self, path: &[Cond], opaque: bool, goal: &Form) -> ProveOutcome {
        if self.holds_by_range(goal) {
            return ProveOutcome::Proven;
        }
        if goal.has_opaque() {
            return ProveOutcome::Unknown;
        }
        self.left = self.left.saturating_sub(path.len());
        let goal_vars = form_vars(goal);
        let negated = goal.negate();
        let (related, rest) = split(&mut self.owners, path, &goal_vars);
        let mut forms = vec![&negated];
        forms.extend(related.iter().map(|c| c.form()));

        let (clauses, complete) = conj::affordable(&forms);
        if !complete {
            // Negating a range turns its two bounds into alternatives. If
            // multiplying those by the incoming paths would exceed the budget,
            // prove each required bound separately under the same assumptions.
            if let Form::And(a, b) = goal {
                return match self.prove(path, opaque, a) {
                    ProveOutcome::Proven => self.prove(path, opaque, b),
                    ProveOutcome::Unknown => match self.prove(path, opaque, b) {
                        ProveOutcome::Proven => ProveOutcome::Unknown,
                        other => other,
                    },
                    disproven => disproven,
                };
            }
        }
        let verdict = self.decide(&clauses);
        if matches!(verdict, Verdict::Unsat) {
            return ProveOutcome::Proven;
        }

        // Contradictory assumptions elsewhere make the path itself impossible.
        let mut values = BTreeMap::new();
        let mut reliable = complete && !opaque;
        for group in &rest {
            match self.decide_group(group) {
                Verdict::Unsat => return ProveOutcome::Proven,
                Verdict::Sat(model) => values.extend(model),
                Verdict::Unknown => reliable = false,
            }
        }
        let Verdict::Sat(model) = verdict else { return ProveOutcome::Unknown };
        let lost = |v: &usize| self.symbols[*v].origin == Origin::Lost;
        if !reliable || goal_vars.iter().any(lost) || path.iter().any(|c| c.vars().iter().any(lost)) {
            return ProveOutcome::Unknown;
        }
        let uses = |origin| model.keys().any(|&v| self.symbols[v].origin == origin);
        let (uses_fields, uses_loops) = (uses(Origin::Field), uses(Origin::Loop));
        values.extend(model);
        let given = |v: &usize| matches!(self.symbols[*v].origin, Origin::Free | Origin::Field);
        let inputs_only = values.keys().all(given);
        ProveOutcome::Disproven(Counterexample { values, uses_fields, uses_loops, inputs_only })
    }

    pub fn is_unsat(&mut self, path: &[Cond]) -> bool {
        self.left = self.left.saturating_sub(path.len());
        let (_, groups) = split(&mut self.owners, path, &[]);
        groups.iter().any(|g| matches!(self.decide_group(g), Verdict::Unsat))
    }

    /// Settles a goal by the ranges of its unknowns alone. Most checks for
    /// machine overflow end here.
    pub fn holds_by_range(&self, goal: &Form) -> bool {
        match goal {
            Form::True => true,
            Form::Le(row) => self.upper_bound(&row.expr).is_some_and(|max| max <= 0),
            Form::And(a, b) => self.holds_by_range(a) && self.holds_by_range(b),
            Form::Or(a, b) => self.holds_by_range(a) || self.holds_by_range(b),
            Form::False | Form::Opaque => false,
        }
    }

    fn upper_bound(&self, expr: &LinExpr) -> Option<i128> {
        let mut max = expr.constant;
        for &(v, k) in &expr.terms {
            let (lo, hi) = self.symbols[v].range;
            max = max.checked_add(k.checked_mul(if k > 0 { hi } else { lo })?)?;
        }
        Some(max)
    }

    fn decide_group(&mut self, group: &[&Cond]) -> Verdict {
        let key: Vec<Cond> = group.iter().map(|&c| c.clone()).collect();
        if let Some(known) = self.groups.get(&key) {
            return known.clone();
        }
        let forms: Vec<&Form> = group.iter().map(|c| c.form()).collect();
        let (forms, complete) = conj::affordable(&forms);
        let verdict = match self.decide(&forms) {
            Verdict::Sat(_) if !complete => Verdict::Unknown,
            verdict => verdict,
        };
        self.groups.insert(key, verdict.clone());
        verdict
    }
}

/// The number of alternatives a path expands to, saturating.
pub fn path_clauses(path: &[Cond]) -> usize {
    path.iter().map(|c| count_clauses(c.form())).fold(1, usize::saturating_mul)
}
