//! Fourier-Motzkin elimination over exact rationals, with integer
//! back-substitution and branch-and-bound.
use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::prover::hash::HashMap;
use crate::prover::linear::{LinExpr, Rat};

use super::conj::Verdict;

/// More rows than this in one elimination step give up on the group.
const MAX_ROWS: usize = 450;
const MAX_SPLITS: usize = 6;
/// Fewer rows are not worth a search for weaker ones among them.
const FEW_ROWS: usize = 24;

/// `c + sum(terms) <= 0`, terms sorted by variable.
#[derive(Debug, Clone)]
struct Row {
    c: Rat,
    terms: Vec<(usize, Rat)>,
}

impl Row {
    fn new(row: &LinExpr) -> Self {
        Self {
            c: Rat::from_int(row.constant),
            terms: row.terms.iter().map(|&(v, k)| (v, Rat::from_int(k))).collect(),
        }
    }

    fn coef(&self, var: usize) -> Option<Rat> {
        let i = self.terms.binary_search_by_key(&var, |t| t.0).ok()?;
        Some(self.terms[i].1)
    }

    /// Add or remove this row's signs from the per-variable counts.
    fn tally(&self, signs: &mut HashMap<usize, (usize, usize)>, add: bool) {
        for &(v, coef) in &self.terms {
            let (pos, neg) = signs.entry(v).or_default();
            let count = if coef.is_pos() { pos } else { neg };
            *count = if add { *count + 1 } else { *count - 1 };
        }
    }

    fn scale(&self, f: Rat) -> Option<Self> {
        let terms = self.terms.iter().map(|&(v, k)| Some((v, k.mul(f)?))).collect::<Option<_>>()?;
        Some(Self { c: self.c.mul(f)?, terms })
    }

    fn add(&self, o: &Self) -> Option<Self> {
        let mut terms = Vec::with_capacity(self.terms.len() + o.terms.len());
        let (mut a, mut b) = (self.terms.iter().peekable(), o.terms.iter().peekable());
        loop {
            let order = match (a.peek(), b.peek()) {
                (Some(x), Some(y)) => x.0.cmp(&y.0),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => break,
            };
            match order {
                Ordering::Less => terms.extend(a.next()),
                Ordering::Greater => terms.extend(b.next()),
                Ordering::Equal => {
                    let (&(v, x), &(_, y)) = (a.next()?, b.next()?);
                    let sum = x.add(y)?;
                    if !sum.is_zero() {
                        terms.push((v, sum));
                    }
                }
            }
        }
        Some(Self { c: self.c.add(o.c)?, terms })
    }
}

/// Of the rows that bound the same sum only the closest bound says something.
fn keep_strongest(rows: &mut Vec<Row>, signs: &mut HashMap<usize, (usize, usize)>) {
    let mut best: HashMap<Vec<(usize, Rat)>, Rat> = HashMap::default();
    for row in rows.iter_mut() {
        // The same direction for each multiple of the sum.
        let Some(unit) = row.terms.first().and_then(|(_, k)| if k.is_neg() { k.neg() } else { Some(*k) }) else { continue };
        if let Some(scaled) = Rat::from_int(1).div(unit).and_then(|f| row.scale(f)) {
            *row = scaled;
        }
        let bound = best.entry(row.terms.clone()).or_insert(row.c);
        if bound.cmp_rat(row.c) == Some(Ordering::Less) {
            *bound = row.c;
        }
    }
    rows.retain(|row| {
        // The first row with this bound stays. An unknown order keeps both.
        let keep = match best.get(&row.terms) {
            Some(bound) if *bound == row.c => best.remove(&row.terms).is_some(),
            Some(bound) => bound.cmp_rat(row.c).is_none(),
            None => false,
        };
        if !keep {
            row.tally(signs, false);
        }
        keep
    });
}

pub(super) fn check_rows(rows: &[LinExpr], depth: usize, left: &mut usize) -> Verdict {
    if depth > MAX_SPLITS {
        return Verdict::Unknown;
    }
    solve(rows, depth, left).unwrap_or(Verdict::Unknown)
}

/// `None` when a coefficient overflows or the elimination grows too large.
fn solve(rows: &[LinExpr], depth: usize, left: &mut usize) -> Option<Verdict> {
    let mut current = Vec::with_capacity(rows.len());
    for row in rows {
        if !row.terms.is_empty() {
            current.push(Row::new(row));
        } else if row.constant > 0 {
            return Some(Verdict::Unsat);
        }
    }
    let mut vars: Vec<usize> = current.iter().flat_map(|r| r.terms.iter().map(|t| t.0)).collect();
    vars.sort_unstable();
    vars.dedup();

    // Positive and negative occurrences of each variable, kept up to date as
    // rows come and go. Recounting them dominated verification of large
    // functions.
    let mut signs: HashMap<usize, (usize, usize)> = HashMap::default();
    for row in &current {
        row.tally(&mut signs, true);
    }

    let mut eliminated: Vec<(usize, Vec<Row>, Vec<Row>)> = Vec::with_capacity(vars.len());
    while !vars.is_empty() {
        let cost = |v: &usize| signs.get(v).map_or(0, |(p, n)| p * n);
        let best = (0..vars.len()).min_by_key(|&i| cost(&vars[i]))?;
        let v = vars.remove(best);
        let (mut pos, mut neg, mut next) = (Vec::new(), Vec::new(), Vec::new());
        for row in current {
            match row.coef(v) {
                Some(k) if k.is_pos() => pos.push(row),
                Some(_) => neg.push(row),
                None => next.push(row),
            }
        }
        let rows = next.len() + pos.len() * neg.len();
        *left = left.saturating_sub(rows + pos.len() + neg.len());
        if rows > MAX_ROWS || *left == 0 {
            return None;
        }
        for row in pos.iter().chain(&neg) {
            row.tally(&mut signs, false);
        }
        let one = Rat::from_int(1);
        let below: Vec<Row> =
            neg.iter().map(|n| n.scale(one.div(n.coef(v)?.neg()?)?)).collect::<Option<_>>()?;
        for p in &pos {
            let p = p.scale(one.div(p.coef(v)?)?)?;
            for n in &below {
                let sum = p.add(n)?;
                if !sum.terms.is_empty() {
                    sum.tally(&mut signs, true);
                    next.push(sum);
                } else if sum.c.is_pos() {
                    return Some(Verdict::Unsat);
                }
            }
        }
        if next.len() > FEW_ROWS {
            keep_strongest(&mut next, &mut signs);
        }
        eliminated.push((v, pos, neg));
        current = next;
    }

    // Back-substitution to build an integer witness.
    let mut model: BTreeMap<usize, i64> = BTreeMap::new();
    for (v, pos, neg) in eliminated.into_iter().rev() {
        let hi = bound(&pos, v, &model, Ordering::Less)?.map(Rat::floor_i128);
        let lo = bound(&neg, v, &model, Ordering::Greater)?.map(Rat::ceil_i128);
        if let (Some(lo), Some(hi)) = (lo, hi) {
            if lo > hi {
                // No integer between two rational bounds: try both sides.
                let below = LinExpr { constant: hi.checked_neg()?, terms: vec![(v, 1)] };
                let above = LinExpr { constant: lo, terms: vec![(v, -1)] };
                return Some(match check_rows(&with_row(rows, below), depth + 1, left) {
                    Verdict::Unsat => check_rows(&with_row(rows, above), depth + 1, left),
                    decided => decided,
                });
            }
        }
        model.insert(v, pick_clean_int(lo, hi));
    }

    // Double-check the witness against all original integer inequalities.
    let holds = |row: &LinExpr| row.eval(&model).is_some_and(|value| value <= 0);
    Some(if rows.iter().all(holds) { Verdict::Sat(model) } else { Verdict::Unknown })
}

fn with_row(rows: &[LinExpr], extra: LinExpr) -> Vec<LinExpr> {
    let mut rows = rows.to_vec();
    rows.push(extra);
    rows
}

/// The tightest bound the rows put on `var`, `keep` telling which one wins.
fn bound(
    rows: &[Row],
    var: usize,
    model: &BTreeMap<usize, i64>,
    keep: Ordering,
) -> Option<Option<Rat>> {
    let mut best: Option<Rat> = None;
    for row in rows {
        let mut rest = row.c;
        for &(other, coef) in &row.terms {
            if other != var {
                let value = *model.get(&other).unwrap_or(&0);
                rest = rest.add(coef.mul(Rat::from_int(value.into()))?)?;
            }
        }
        let limit = rest.neg()?.div(row.coef(var)?)?;
        best = match best {
            Some(known) if limit.cmp_rat(known)? != keep => Some(known),
            _ => Some(limit),
        };
    }
    Some(best)
}

fn pick_clean_int(lo: Option<i128>, hi: Option<i128>) -> i64 {
    let fits = |x: i128| lo.is_none_or(|l| x >= l) && hi.is_none_or(|h| x <= h);
    for cand in [0i128, 1, -1, 2, -2, 10] {
        if fits(cand) {
            return cand as i64;
        }
    }
    let nearest = match (lo, hi) {
        (Some(l), _) if l > 0 => l,
        (_, Some(h)) if h < 0 => h,
        _ => 0,
    };
    nearest.clamp(i64::MIN.into(), i64::MAX.into()) as i64
}
