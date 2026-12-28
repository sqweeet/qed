use std::collections::BTreeMap;

/// Exact rational number (`den > 0`, reduced by gcd).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rat {
    pub num: i128,
    pub den: i128,
}

impl Rat {
    pub fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn new(num: i128, den: i128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        let (n, d) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        if n == 0 {
            return Some(Self { num: 0, den: 1 });
        }
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Some(Self {
            num: n / g,
            den: d / g,
        })
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_pos(self) -> bool {
        self.num > 0
    }

    pub fn is_neg(self) -> bool {
        self.num < 0
    }

    pub fn add(self, o: Self) -> Option<Self> {
        let num = self
            .num
            .checked_mul(o.den)?
            .checked_add(o.num.checked_mul(self.den)?)?;
        let den = self.den.checked_mul(o.den)?;
        Self::new(num, den)
    }

    pub fn mul(self, o: Self) -> Option<Self> {
        Self::new(self.num.checked_mul(o.num)?, self.den.checked_mul(o.den)?)
    }

    pub fn div(self, o: Self) -> Option<Self> {
        if o.num == 0 {
            return None;
        }
        Self::new(self.num.checked_mul(o.den)?, self.den.checked_mul(o.num)?)
    }

    pub fn neg(self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_neg()?,
            den: self.den,
        })
    }

    pub fn cmp_rat(self, o: Self) -> Option<std::cmp::Ordering> {
        let lhs = self.num.checked_mul(o.den)?;
        let rhs = o.num.checked_mul(self.den)?;
        Some(lhs.cmp(&rhs))
    }

    pub fn floor_i128(self) -> i128 {
        // The denominator is positive. If there is a remainder the
        // quotient is strictly inside the i128 range, so the adjustment
        // always fits, even when the numerator is MIN or MAX.
        self.num / self.den - i128::from(self.num % self.den < 0)
    }

    pub fn ceil_i128(self) -> i128 {
        self.num / self.den + i128::from(self.num % self.den > 0)
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Linear integer expression: `constant + sum(coeff * var)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinExpr {
    pub constant: i128,
    pub terms: BTreeMap<usize, i128>,
}

impl LinExpr {
    pub fn constant(c: i128) -> Self {
        Self {
            constant: c,
            terms: BTreeMap::new(),
        }
    }

    pub fn var(v: usize) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(v, 1);
        Self { constant: 0, terms }
    }

    pub fn add(&self, o: &Self) -> Option<Self> {
        let constant = self.constant.checked_add(o.constant)?;
        let mut terms = self.terms.clone();
        for (&v, &c) in &o.terms {
            let new_c = terms.get(&v).copied().unwrap_or(0).checked_add(c)?;
            if new_c == 0 {
                terms.remove(&v);
            } else {
                terms.insert(v, new_c);
            }
        }
        Some(Self { constant, terms })
    }

    pub fn sub(&self, o: &Self) -> Option<Self> {
        let neg = o.scale(-1)?;
        self.add(&neg)
    }

    pub fn scale(&self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::constant(0));
        }
        let constant = self.constant.checked_mul(factor)?;
        let mut terms = BTreeMap::new();
        for (&v, &c) in &self.terms {
            let nc = c.checked_mul(factor)?;
            if nc != 0 {
                terms.insert(v, nc);
            }
        }
        Some(Self { constant, terms })
    }

    pub fn as_const(&self) -> Option<i128> {
        if self.terms.is_empty() {
            Some(self.constant)
        } else {
            None
        }
    }

    pub fn eval(&self, model: &BTreeMap<usize, i64>) -> Option<i128> {
        let mut sum = self.constant;
        for (&v, &c) in &self.terms {
            let val = *model.get(&v).unwrap_or(&0) as i128;
            sum = sum.checked_add(c.checked_mul(val)?)?;
        }
        Some(sum)
    }
}

/// Represents `expr <= 0`.
#[derive(Debug, Clone)]
pub struct LinIneq {
    pub expr: LinExpr,
}

#[derive(Debug, Clone)]
pub enum Form {
    True,
    False,
    Le(LinIneq),
    And(Box<Form>, Box<Form>),
    Or(Box<Form>, Box<Form>),
    Opaque,
}

impl Form {
    pub fn negate(&self) -> Form {
        match self {
            Form::True => Form::False,
            Form::False => Form::True,
            Form::Le(ineq) => ineq
                .expr
                .scale(-1)
                .and_then(|e| e.add(&LinExpr::constant(1)))
                .map(|expr| Form::Le(LinIneq { expr }))
                .unwrap_or(Form::Opaque),
            Form::And(a, b) => Form::Or(Box::new(a.negate()), Box::new(b.negate())),
            Form::Or(a, b) => Form::And(Box::new(a.negate()), Box::new(b.negate())),
            Form::Opaque => Form::Opaque,
        }
    }

    pub fn has_opaque(&self) -> bool {
        match self {
            Form::Opaque => true,
            Form::And(a, b) | Form::Or(a, b) => a.has_opaque() || b.has_opaque(),
            _ => false,
        }
    }
}

pub fn lin_neq_zero(e: &LinExpr) -> Form {
    let neg = e.scale(-1);
    match (
        e.add(&LinExpr::constant(1)),
        neg.and_then(|n| n.add(&LinExpr::constant(1))),
    ) {
        (Some(d1), Some(d2)) => Form::Or(
            Box::new(Form::Le(LinIneq { expr: d1 })),
            Box::new(Form::Le(LinIneq { expr: d2 })),
        ),
        _ => Form::Opaque,
    }
}

pub fn lin_eq_zero(e: &LinExpr) -> Form {
    match e.scale(-1) {
        Some(neg) => Form::And(
            Box::new(Form::Le(LinIneq { expr: e.clone() })),
            Box::new(Form::Le(LinIneq { expr: neg })),
        ),
        None => Form::Opaque,
    }
}

/// The number of clauses `to_dnf` would produce, or `None` past the limit.
/// Counting first avoids expanding most of a formula only to give up on it.
fn count_clauses(form: &Form, max_clauses: usize) -> Option<usize> {
    match form {
        Form::True | Form::Opaque | Form::Le(_) => Some(1),
        Form::False => Some(0),
        Form::And(a, b) => {
            let n = count_clauses(a, max_clauses)?
                .saturating_mul(count_clauses(b, max_clauses)?);
            (n <= max_clauses).then_some(n)
        }
        Form::Or(a, b) => {
            let n = count_clauses(a, max_clauses)? + count_clauses(b, max_clauses)?;
            (n <= max_clauses).then_some(n)
        }
    }
}

/// Convert a formula into DNF: list of conjunctions of `LinIneq`.
/// Returns `(clauses, dropped_opaque)`.
pub fn to_dnf(form: &Form, max_clauses: usize) -> Option<(Vec<Vec<LinIneq>>, bool)> {
    count_clauses(form, max_clauses)?;
    expand_dnf(form, max_clauses)
}

fn expand_dnf(form: &Form, max_clauses: usize) -> Option<(Vec<Vec<LinIneq>>, bool)> {
    match form {
        Form::True => Some((vec![vec![]], false)),
        Form::False => Some((vec![], false)),
        Form::Opaque => Some((vec![vec![]], true)),
        Form::Le(ineq) => Some((vec![vec![ineq.clone()]], false)),
        Form::And(a, b) => {
            let (ca, oa) = expand_dnf(a, max_clauses)?;
            let (cb, ob) = expand_dnf(b, max_clauses)?;
            if ca.is_empty() || cb.is_empty() {
                return Some((vec![], oa || ob));
            }
            if ca.len().saturating_mul(cb.len()) > max_clauses {
                return None;
            }
            let mut out = Vec::with_capacity(ca.len() * cb.len());
            // Path conditions are long chains of single clauses. Reusing the
            // left side keeps those linear instead of copying every prefix.
            let (last, rest) = cb.split_last().expect("checked above");
            for mut x in ca {
                for y in rest {
                    let mut combined = x.clone();
                    combined.extend(y.iter().cloned());
                    out.push(combined);
                }
                x.extend(last.iter().cloned());
                out.push(x);
            }
            Some((out, oa || ob))
        }
        Form::Or(a, b) => {
            let (mut ca, oa) = expand_dnf(a, max_clauses)?;
            let (cb, ob) = expand_dnf(b, max_clauses)?;
            if ca.len() + cb.len() > max_clauses {
                return None;
            }
            ca.extend(cb);
            Some((ca, oa || ob))
        }
    }
}
