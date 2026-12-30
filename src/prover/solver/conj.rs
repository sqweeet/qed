//! Expands formulas into alternatives and decides each one group by group.
use std::collections::BTreeMap;

use crate::prover::linear::{count_clauses, Form, LinExpr};

use super::eliminate::check_rows;
use super::{Solver, MAX_CLAUSES};

#[derive(Debug, Clone)]
pub(super) enum Verdict {
    Unsat,
    Sat(BTreeMap<usize, i128>),
    Unknown,
}

static CONTRADICTION: Form = Form::False;

/// Drops formulas until the rest expands to at most `MAX_CLAUSES` clauses. The
/// first one, the negated goal, stays unless it is too large alone. The flag
/// says that nothing was dropped; otherwise only a contradiction means anything.
pub(super) fn affordable<'a>(forms: &[&'a Form]) -> (Vec<&'a Form>, bool) {
    let counts: Vec<usize> = forms.iter().map(|f| count_clauses(f)).collect();
    if counts.contains(&0) {
        // `x > 0 && false` has no alternative left. The product below would be
        // zero as well, and the others would be expanded without any limit.
        return (vec![&CONTRADICTION], true);
    }
    if counts.iter().fold(1usize, |n, &c| n.saturating_mul(c)) <= MAX_CLAUSES {
        return (forms.to_vec(), true);
    }
    // Plain facts cost nothing. Of the alternatives, the latest joins say the
    // most about the current values.
    let mut keep: Vec<bool> = counts.iter().map(|&c| c == 1).collect();
    let mut total = 1usize;
    if counts[0] <= MAX_CLAUSES {
        total = counts[0];
        keep[0] = true;
    }
    for i in (1..forms.len()).rev().filter(|&i| counts[i] > 1) {
        if total.saturating_mul(counts[i]) > MAX_CLAUSES {
            break;
        }
        total *= counts[i];
        keep[i] = true;
    }
    (forms.iter().zip(keep).filter(|(_, k)| *k).map(|(f, _)| *f).collect(), false)
}

type Clause<'a> = Vec<&'a LinExpr>;

/// Adds a formula to every alternative found so far.
fn conjoin<'a>(form: &'a Form, mut clauses: Vec<Clause<'a>>, opaque: &mut bool) -> Vec<Clause<'a>> {
    match form {
        Form::True => clauses,
        Form::False => Vec::new(),
        Form::Opaque => {
            *opaque = true;
            clauses
        }
        Form::Le(row) => {
            for clause in &mut clauses {
                clause.push(&row.expr);
            }
            clauses
        }
        Form::And(a, b) => {
            let clauses = conjoin(a, clauses, opaque);
            conjoin(b, clauses, opaque)
        }
        Form::Or(a, b) => {
            let mut left = conjoin(a, clauses.clone(), opaque);
            left.extend(conjoin(b, clauses, opaque));
            left
        }
    }
}

/// Divides a row by the common factor of its coefficients. The variables are
/// integers, so the constant rounds towards the stricter side.
fn tighten(row: &LinExpr) -> LinExpr {
    let gcd = |mut a: u128, mut b: u128| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let common = row.terms.iter().fold(0, |g, &(_, k)| gcd(g, k.unsigned_abs()));
    let Ok(common) = i128::try_from(common) else { return row.clone() };
    if common <= 1 {
        return row.clone();
    }
    LinExpr {
        constant: row.constant.div_euclid(common) + i128::from(row.constant.rem_euclid(common) != 0),
        terms: row.terms.iter().map(|&(v, k)| (v, k / common)).collect(),
    }
}

impl Solver {
    pub(super) fn decide(&mut self, forms: &[&Form]) -> Verdict {
        self.left = self.left.saturating_sub(forms.len());
        if self.left == 0 {
            return Verdict::Unknown;
        }
        let mut opaque = false;
        let mut clauses = vec![Vec::new()];
        for form in forms {
            clauses = conjoin(form, clauses, &mut opaque);
        }
        let mut unknown = false;
        let mut model = None;
        for clause in &clauses {
            self.left = self.left.saturating_sub(clause.len());
            match self.decide_clause(clause) {
                Verdict::Unsat => {}
                Verdict::Sat(m) => model = model.or(Some(m)),
                Verdict::Unknown => unknown = true,
            }
        }
        match model {
            Some(m) if !opaque => Verdict::Sat(m),
            None if !unknown => Verdict::Unsat,
            _ => Verdict::Unknown,
        }
    }

    /// Rows that share no variable cannot contradict each other, so an
    /// alternative is decided one connected group at a time.
    fn decide_clause(&mut self, clause: &[&LinExpr]) -> Verdict {
        if clause.iter().any(|row| row.terms.is_empty() && row.constant > 0) {
            return Verdict::Unsat;
        }
        let vars: Vec<Vec<usize>> =
            clause.iter().map(|row| row.terms.iter().map(|&(v, _)| v).collect()).collect();
        let mut sets = self.owners.connect(clause.len(), vars.iter().map(Vec::as_slice));
        let mut groups: BTreeMap<usize, (Vec<LinExpr>, Vec<usize>)> = BTreeMap::new();
        for (i, row) in clause.iter().enumerate() {
            if !row.terms.is_empty() {
                let (rows, used) = groups.entry(sets.root(i)).or_default();
                rows.push(tighten(row));
                used.extend(&vars[i]);
            }
        }
        let mut groups: Vec<_> = groups.into_values().collect();
        groups.sort_by_key(|(rows, _)| rows.len());

        let mut model = BTreeMap::new();
        let mut unknown = false;
        for (mut rows, mut used) in groups {
            used.sort_unstable();
            used.dedup();
            for v in used {
                let (lo, hi) = self.symbols[v].range;
                rows.push(LinExpr { constant: lo, terms: vec![(v, -1)] });
                rows.push(LinExpr { constant: -hi, terms: vec![(v, 1)] });
            }
            rows.sort_unstable();
            rows.dedup();
            let verdict = match self.rows.get(&rows) {
                Some(known) => known.clone(),
                None => {
                    let verdict = check_rows(&rows, 0, &mut self.left);
                    // Another function has work left to decide them.
                    if self.left > 0 {
                        self.rows.insert(rows, verdict.clone());
                    }
                    verdict
                }
            };
            match verdict {
                Verdict::Unsat => return Verdict::Unsat,
                Verdict::Sat(m) => model.extend(m),
                Verdict::Unknown => unknown = true,
            }
        }
        if unknown { Verdict::Unknown } else { Verdict::Sat(model) }
    }
}
