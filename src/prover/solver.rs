use std::collections::{BTreeMap, HashMap, HashSet};

use super::linear::{to_dnf, Form, LinExpr, LinIneq, Rat};

pub(super) const MAX_CLAUSES: usize = 64;

#[derive(Debug)]
pub enum ProveOutcome {
    Proven,
    Disproven(BTreeMap<usize, i64>),
    Unknown,
}

pub fn prove_implication(
    assumptions: &[Form],
    has_opaque_assumption: bool,
    goal: &Form,
) -> ProveOutcome {
    if matches!(goal, Form::True) {
        return ProveOutcome::Proven;
    }
    if goal.has_opaque() {
        return ProveOutcome::Unknown;
    }

    let mut conj = goal.negate();
    for a in assumptions {
        conj = Form::And(Box::new(a.clone()), Box::new(conj));
    }

    let Some((clauses, dropped_opaque)) = to_dnf(&conj, MAX_CLAUSES) else {
        // Negating a range turns its two bounds into alternatives. If
        // multiplying those by the incoming paths would exceed the budget,
        // prove each required bound separately under the same assumptions.
        if let Form::And(a, b) = goal {
            let left = prove_implication(assumptions, has_opaque_assumption, a);
            if let ProveOutcome::Disproven(_) = left {
                return left;
            }
            let right = prove_implication(assumptions, has_opaque_assumption, b);
            return match (left, right) {
                (ProveOutcome::Proven, ProveOutcome::Proven) => ProveOutcome::Proven,
                (_, disproof @ ProveOutcome::Disproven(_)) => disproof,
                _ => ProveOutcome::Unknown,
            };
        }
        return ProveOutcome::Unknown;
    };

    let any_opaque = has_opaque_assumption || dropped_opaque;
    let mut saw_unknown = false;
    let mut first_model: Option<BTreeMap<usize, i64>> = None;

    for clause in clauses {
        match check_conj_sat(&clause, 0) {
            SatResult::Unsat => {}
            SatResult::Sat(m) => {
                if first_model.is_none() {
                    first_model = Some(m);
                }
            }
            SatResult::Unknown => saw_unknown = true,
        }
    }

    if let Some(model) = first_model {
        if any_opaque {
            ProveOutcome::Unknown
        } else {
            ProveOutcome::Disproven(model)
        }
    } else if saw_unknown {
        ProveOutcome::Unknown
    } else {
        ProveOutcome::Proven
    }
}

pub fn is_path_unsat(assumptions: &[Form]) -> bool {
    if assumptions.is_empty() {
        return false;
    }
    let mut conj = Form::True;
    for a in assumptions {
        conj = Form::And(Box::new(conj), Box::new(a.clone()));
    }
    let Some((clauses, _)) = to_dnf(&conj, MAX_CLAUSES) else {
        return false;
    };
    clauses
        .iter()
        .all(|clause| matches!(check_conj_sat(clause, 0), SatResult::Unsat))
}

#[derive(Debug, Clone)]
struct RatIneq {
    c: Rat,
    terms: BTreeMap<usize, Rat>,
}

impl RatIneq {
    fn from_lin(l: &LinIneq) -> Self {
        let mut terms = BTreeMap::new();
        for (&v, &k) in &l.expr.terms {
            if k != 0 {
                terms.insert(v, Rat::from_int(k));
            }
        }
        Self {
            c: Rat::from_int(l.expr.constant),
            terms,
        }
    }

    /// Add or remove this row's signs from the per-variable counts.
    fn tally(&self, signs: &mut HashMap<usize, (usize, usize)>, add: bool) {
        for (&v, coef) in &self.terms {
            let (p, n) = signs.entry(v).or_default();
            let count = if coef.is_pos() {
                p
            } else if coef.is_neg() {
                n
            } else {
                continue;
            };
            *count = if add { *count + 1 } else { *count - 1 };
        }
    }

    fn scale_pos(&self, f: Rat) -> Option<Self> {
        let c = self.c.mul(f)?;
        let mut terms = BTreeMap::new();
        for (&v, &k) in &self.terms {
            let nk = k.mul(f)?;
            if !nk.is_zero() {
                terms.insert(v, nk);
            }
        }
        Some(Self { c, terms })
    }

    fn add(&self, o: &Self) -> Option<Self> {
        let c = self.c.add(o.c)?;
        let mut terms = self.terms.clone();
        for (&v, &k) in &o.terms {
            let nk = match terms.get(&v).copied() {
                Some(prev) => prev.add(k)?,
                None => k,
            };
            if nk.is_zero() {
                terms.remove(&v);
            } else {
                terms.insert(v, nk);
            }
        }
        Some(Self { c, terms })
    }
}

#[derive(Debug)]
enum SatResult {
    Unsat,
    Sat(BTreeMap<usize, i64>),
    Unknown,
}

/// Fourier-Motzkin elimination + exact integer back-substitution & branch-and-bound.
fn check_conj_sat(ineqs: &[LinIneq], depth: usize) -> SatResult {
    if depth > 6 {
        return SatResult::Unknown;
    }

    let mut rats = Vec::with_capacity(ineqs.len());
    for iq in ineqs {
        if iq.expr.terms.is_empty() {
            if iq.expr.constant > 0 {
                return SatResult::Unsat;
            }
            continue;
        }
        rats.push(RatIneq::from_lin(iq));
    }

    let mut vars_set = HashSet::new();
    for r in &rats {
        for &v in r.terms.keys() {
            vars_set.insert(v);
        }
    }
    let mut remaining_vars: Vec<usize> = vars_set.into_iter().collect();
    remaining_vars.sort();

    let mut elim_stack: Vec<(usize, Vec<RatIneq>, Vec<RatIneq>)> = Vec::new();
    let mut current = rats;

    // Positive and negative occurrences of each variable, kept up to date as
    // rows come and go. Recounting them dominated verification of large
    // functions.
    let mut signs: HashMap<usize, (usize, usize)> = HashMap::new();
    for r in &current {
        r.tally(&mut signs, true);
    }

    while !remaining_vars.is_empty() {
        let mut best_idx = 0;
        let mut best_cost = usize::MAX;
        for (i, v) in remaining_vars.iter().enumerate() {
            let (p, n) = signs.get(v).copied().unwrap_or_default();
            let cost = p.saturating_mul(n);
            if cost < best_cost {
                best_cost = cost;
                best_idx = i;
            }
            if cost == 0 {
                break;
            }
        }

        let v = remaining_vars.remove(best_idx);
        let (mut pos, mut neg, mut zero) = (Vec::new(), Vec::new(), Vec::new());

        for r in current {
            match r.terms.get(&v).copied() {
                Some(coef) if coef.is_pos() => pos.push(r),
                Some(coef) if coef.is_neg() => neg.push(r),
                _ => zero.push(r),
            }
        }

        if zero.len() + pos.len().saturating_mul(neg.len()) > 450 {
            return SatResult::Unknown;
        }

        for r in pos.iter().chain(&neg) {
            r.tally(&mut signs, false);
        }

        let mut next = zero;
        for p in &pos {
            let Some(inv_ap) = Rat::from_int(1).div(p.terms[&v]) else {
                return SatResult::Unknown;
            };
            let Some(p_norm) = p.scale_pos(inv_ap) else {
                return SatResult::Unknown;
            };
            for n in &neg {
                let Some(neg_an) = n.terms[&v].neg() else {
                    return SatResult::Unknown;
                };
                let Some(inv_an) = Rat::from_int(1).div(neg_an) else {
                    return SatResult::Unknown;
                };
                let Some(n_norm) = n.scale_pos(inv_an) else {
                    return SatResult::Unknown;
                };
                let Some(comb) = p_norm.add(&n_norm) else {
                    return SatResult::Unknown;
                };
                if comb.terms.is_empty() {
                    if comb.c.is_pos() {
                        return SatResult::Unsat;
                    }
                } else {
                    comb.tally(&mut signs, true);
                    next.push(comb);
                }
            }
        }

        elim_stack.push((v, pos, neg));
        current = next;
    }

    // Back-substitution to build an integer witness
    let mut model: BTreeMap<usize, i64> = BTreeMap::new();
    for (v, pos, neg) in elim_stack.into_iter().rev() {
        let Some(min_hi) = compute_bound(&pos, v, &model, false) else {
            return SatResult::Unknown;
        };
        let Some(max_lo) = compute_bound(&neg, v, &model, true) else {
            return SatResult::Unknown;
        };

        let lo_int = max_lo.map(|r| r.ceil_i128());
        let hi_int = min_hi.map(|r| r.floor_i128());

        match (lo_int, hi_int) {
            (Some(lo), Some(hi)) if lo > hi => {
                let mut left = ineqs.to_vec();
                if let Some(e) = LinExpr::var(v).sub(&LinExpr::constant(hi)) {
                    left.push(LinIneq { expr: e });
                }
                match check_conj_sat(&left, depth + 1) {
                    SatResult::Sat(m) => return SatResult::Sat(m),
                    SatResult::Unknown => return SatResult::Unknown,
                    SatResult::Unsat => {}
                }
                let mut right = ineqs.to_vec();
                if let Some(e) = LinExpr::constant(lo).sub(&LinExpr::var(v)) {
                    right.push(LinIneq { expr: e });
                }
                return check_conj_sat(&right, depth + 1);
            }
            (lo, hi) => {
                model.insert(v, pick_clean_int(lo, hi));
            }
        }
    }

    // Double-check witness against all original integer inequalities
    for iq in ineqs {
        match iq.expr.eval(&model) {
            Some(val) if val <= 0 => {}
            _ => return SatResult::Unknown,
        }
    }

    SatResult::Sat(model)
}

fn compute_bound(
    list: &[RatIneq],
    v: usize,
    model: &BTreeMap<usize, i64>,
    is_lower: bool,
) -> Option<Option<Rat>> {
    let mut best: Option<Rat> = None;
    for r in list {
        let mut rest = r.c;
        for (&ov, &coef) in &r.terms {
            if ov != v {
                let val = *model.get(&ov).unwrap_or(&0) as i128;
                rest = rest.add(coef.mul(Rat::from_int(val))?)?;
            }
        }
        let bound = rest.neg()?.div(r.terms[&v])?;
        best = match best {
            None => Some(bound),
            Some(cur) => {
                let ord = bound.cmp_rat(cur)?;
                let take_new = if is_lower {
                    ord == std::cmp::Ordering::Greater
                } else {
                    ord == std::cmp::Ordering::Less
                };
                Some(if take_new { bound } else { cur })
            }
        };
    }
    Some(best)
}

fn pick_clean_int(lo: Option<i128>, hi: Option<i128>) -> i64 {
    let fits = |x: i128| lo.map_or(true, |l| x >= l) && hi.map_or(true, |h| x <= h);
    for cand in [0i128, 1, -1, 2, -2, 10] {
        if fits(cand) {
            return cand as i64;
        }
    }
    let val = match (lo, hi) {
        (Some(l), Some(h)) => {
            if l > 0 { l } else if h < 0 { h } else { 0 }
        }
        (Some(l), None) => l,
        (None, Some(h)) => h,
        (None, None) => 0,
    };
    val.clamp(i64::MIN as i128, i64::MAX as i128) as i64
}
