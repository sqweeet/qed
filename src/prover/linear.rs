use std::collections::BTreeMap;

/// Exact rational number (`den > 0`, reduced by gcd).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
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
        if self.den == 1 && o.den == 1 {
            return Some(Self { num: self.num.checked_add(o.num)?, den: 1 });
        }
        let num = self
            .num
            .checked_mul(o.den)?
            .checked_add(o.num.checked_mul(self.den)?)?;
        let den = self.den.checked_mul(o.den)?;
        Self::new(num, den)
    }

    pub fn mul(self, o: Self) -> Option<Self> {
        if self.den == 1 && o.den == 1 {
            return Some(Self { num: self.num.checked_mul(o.num)?, den: 1 });
        }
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

/// Linear integer expression: `constant + sum(coeff * var)`. The terms are
/// sorted by variable and never have a zero coefficient.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LinExpr {
    pub constant: i128,
    pub terms: Vec<(usize, i128)>,
}

impl LinExpr {
    pub fn constant(c: i128) -> Self {
        Self { constant: c, terms: Vec::new() }
    }

    pub fn var(v: usize) -> Self {
        Self { constant: 0, terms: vec![(v, 1)] }
    }

    pub fn add(&self, o: &Self) -> Option<Self> {
        self.add_scaled(o, 1)
    }

    pub fn sub(&self, o: &Self) -> Option<Self> {
        self.add_scaled(o, -1)
    }

    /// `self + o * factor`
    pub fn add_scaled(&self, o: &Self, factor: i128) -> Option<Self> {
        let constant = self.constant.checked_add(o.constant.checked_mul(factor)?)?;
        let mut terms = Vec::with_capacity(self.terms.len() + o.terms.len());
        let mut mine = self.terms.iter().copied().peekable();
        for &(v, c) in &o.terms {
            while let Some(t) = mine.next_if(|t| t.0 < v) {
                terms.push(t);
            }
            let mut c = c.checked_mul(factor)?;
            if let Some(t) = mine.next_if(|t| t.0 == v) {
                c = c.checked_add(t.1)?;
            }
            if c != 0 {
                terms.push((v, c));
            }
        }
        terms.extend(mine);
        Some(Self { constant, terms })
    }

    pub fn scale(&self, factor: i128) -> Option<Self> {
        Self::constant(0).add_scaled(self, factor)
    }

    pub fn offset(&self, by: i128) -> Option<Self> {
        Some(Self { constant: self.constant.checked_add(by)?, terms: self.terms.clone() })
    }

    pub fn as_const(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.constant)
    }

    pub fn eval(&self, model: &BTreeMap<usize, i64>) -> Option<i128> {
        self.terms.iter().try_fold(self.constant, |sum, &(v, c)| {
            let value = *model.get(&v).unwrap_or(&0);
            sum.checked_add(c.checked_mul(value.into())?)
        })
    }
}

/// Represents `expr <= 0`.
#[derive(Debug, Clone, PartialEq)]
pub struct LinIneq {
    pub expr: LinExpr,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Form {
    True,
    False,
    Le(LinIneq),
    And(Box<Form>, Box<Form>),
    Or(Box<Form>, Box<Form>),
    Opaque,
}

impl Form {
    pub fn and(a: Form, b: Form) -> Form {
        Form::And(Box::new(a), Box::new(b))
    }

    pub fn or(a: Form, b: Form) -> Form {
        Form::Or(Box::new(a), Box::new(b))
    }

    /// `a <= b`
    pub fn le(a: &LinExpr, b: &LinExpr) -> Form {
        a.sub(b).map_or(Form::Opaque, |expr| Form::Le(LinIneq { expr }))
    }

    /// `a < b`
    pub fn lt(a: &LinExpr, b: &LinExpr) -> Form {
        a.sub(b).and_then(|d| d.offset(1)).map_or(Form::Opaque, |expr| Form::Le(LinIneq { expr }))
    }

    /// `a == b`
    pub fn eq(a: &LinExpr, b: &LinExpr) -> Form {
        Form::and(Form::le(a, b), Form::le(b, a))
    }

    /// `a != b`
    pub fn ne(a: &LinExpr, b: &LinExpr) -> Form {
        Form::or(Form::lt(a, b), Form::lt(b, a))
    }

    pub fn non_negative(e: &LinExpr) -> Form {
        Form::le(&LinExpr::constant(0), e)
    }

    pub fn negate(&self) -> Form {
        match self {
            Form::True => Form::False,
            Form::False => Form::True,
            Form::Le(row) => Form::lt(&LinExpr::constant(0), &row.expr),
            Form::And(a, b) => Form::or(a.negate(), b.negate()),
            Form::Or(a, b) => Form::and(a.negate(), b.negate()),
            Form::Opaque => Form::Opaque,
        }
    }

    /// The formula, or `Opaque` if it has grown too large. Comparing two boolean
    /// values repeats both of them, so a chain of such comparisons doubles in
    /// size with every step.
    pub fn bounded(self) -> Form {
        fn fits(form: &Form, left: &mut usize) -> bool {
            *left > 0 && {
                *left -= 1;
                match form {
                    Form::And(a, b) | Form::Or(a, b) => fits(a, left) && fits(b, left),
                    _ => true,
                }
            }
        }
        if fits(&self, &mut 2048) { self } else { Form::Opaque }
    }

    pub fn has_opaque(&self) -> bool {
        match self {
            Form::Opaque => true,
            Form::And(a, b) | Form::Or(a, b) => a.has_opaque() || b.has_opaque(),
            _ => false,
        }
    }
}

/// The number of alternatives a formula expands to, saturating.
pub fn count_clauses(form: &Form) -> usize {
    match form {
        Form::False => 0,
        Form::True | Form::Opaque | Form::Le(_) => 1,
        Form::And(a, b) => count_clauses(a).saturating_mul(count_clauses(b)),
        Form::Or(a, b) => count_clauses(a).saturating_add(count_clauses(b)),
    }
}
