//! Machine integer arithmetic and comparisons.
use crate::prover::linear::{Form, LinExpr};
use crate::prover::solver::Origin;
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::difference::compare_difference;
use super::{FnVerifier, MachineInt, SymState, SymVal};

pub(super) const I64_MAX: i128 = i64::MAX as i128;

/// A result without a linear form. Equal keys denote the same value, so the
/// program can compute it twice and still compare or index with it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Term {
    pub op: BinOp,
    pub width: MachineInt,
    /// Both operands are known to be non-negative and the divisor positive.
    pub natural: bool,
    pub args: (LinExpr, LinExpr),
}

impl FnVerifier<'_> {
    pub(super) fn in_range(&mut self, e: &LinExpr, state: &SymState, width: MachineInt) -> bool {
        let (min, max) = width.bounds();
        self.proven(state, &Form::le(e, &LinExpr::constant(max)))
            && self.proven(state, &Form::le(&LinExpr::constant(min), e))
    }

    pub(super) fn term(&mut self, term: Term, range: (i128, i128), origin: Origin) -> LinExpr {
        if let Some(known) = self.terms.get(&term) {
            return known.clone();
        }
        let sym = self.symbol("__qed_term".into(), range, origin);
        self.terms.insert(term, sym.clone());
        sym
    }

    pub(super) fn wrapped(&mut self, op: BinOp, width: MachineInt, a: LinExpr, b: LinExpr) -> SymVal {
        let commutes = matches!(
            op,
            BinOp::Add | BinOp::Mul | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
        );
        let args = if commutes && a > b { (b, a) } else { (a, b) };
        let range = match (op, args.0.as_const(), args.1.as_const()) {
            (BinOp::BitAnd, Some(mask), _) | (BinOp::BitAnd, _, Some(mask)) if mask >= 0 => (0, mask),
            (BinOp::Mod, _, Some(k)) if k != 0 => (1 - k.abs(), k.abs() - 1),
            _ => width.bounds(),
        };
        SymVal::Lin(self.term(Term { op, width, natural: false, args }, range, Origin::Lost))
    }

    /// The value as a linear expression, naming it if it has no such form.
    pub(super) fn settle(&mut self, val: &SymVal) -> Option<LinExpr> {
        match val {
            SymVal::Lin(e) => Some(e.clone()),
            SymVal::Diff(d, width) => {
                match self.wrapped(BinOp::Sub, *width, d.clone(), LinExpr::constant(0)) {
                    SymVal::Lin(e) => Some(e),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn unary(&mut self, op: UnaryOp, ty: &Type, val: SymVal, state: &mut SymState) -> SymVal {
        match op {
            UnaryOp::Not => SymVal::Bool(val.form().negate()),
            UnaryOp::Neg if ty.is_integer() => {
                let zero = SymVal::Lin(LinExpr::constant(0));
                let Some(e) = self.settle(&val) else { return SymVal::Opaque };
                match self.int_arith(ty, BinOp::Sub, zero, SymVal::Lin(e), state) {
                    diff @ SymVal::Diff(..) => self.settle(&diff).map_or(SymVal::Opaque, SymVal::Lin),
                    val => val,
                }
            }
            // ~x == MAX + MIN - x for every width, and never overflows.
            UnaryOp::BitNot => {
                let (min, max) = MachineInt::of(ty).bounds();
                let flipped = |e: LinExpr| LinExpr::constant(min + max).sub(&e);
                self.settle(&val).and_then(flipped).map_or(SymVal::Opaque, SymVal::Lin)
            }
            UnaryOp::Neg => SymVal::Opaque,
        }
    }

    pub(super) fn binary(
        &mut self,
        op: BinOp,
        ty: &Type,
        lv: SymVal,
        rv: SymVal,
        state: &mut SymState,
    ) -> SymVal {
        match op {
            BinOp::And => SymVal::Bool(Form::and(lv.form(), rv.form())),
            BinOp::Or => SymVal::Bool(Form::or(lv.form(), rv.form())),
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte => {
                self.compare(op, lv, rv)
            }
            _ if !ty.is_integer() => SymVal::Opaque,
            BinOp::Add | BinOp::Sub | BinOp::Mul => self.int_arith(ty, op, lv, rv, state),
            // These come up only after the proofs.
            BinOp::UDiv | BinOp::UMod | BinOp::UShr | BinOp::ULt | BinOp::ULte | BinOp::UGt | BinOp::UGte => SymVal::Opaque,
            BinOp::Div | BinOp::Mod | BinOp::Shr => self.quotient(ty, op, &lv, &rv, state),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl => {
                match (self.settle(&lv), self.settle(&rv)) {
                    (Some(a), Some(b)) => self.bits(ty, op, a, b, state),
                    _ => SymVal::Opaque,
                }
            }
        }
    }

    /// Constants are folded, and a shift by a constant is a multiplication.
    fn bits(&mut self, ty: &Type, op: BinOp, a: LinExpr, b: LinExpr, state: &mut SymState) -> SymVal {
        let folded = match (op, a.as_const(), b.as_const()) {
            (BinOp::Shl, _, Some(by @ 0..=63)) => {
                let factor = SymVal::Lin(LinExpr::constant(1 << by));
                return self.int_arith(ty, BinOp::Mul, SymVal::Lin(a), factor, state);
            }
            (BinOp::BitAnd, Some(x), Some(y)) => x & y,
            (BinOp::BitOr, Some(x), Some(y)) => x | y,
            (BinOp::BitXor, Some(x), Some(y)) => x ^ y,
            (BinOp::BitAnd, None, None) => return self.masked(MachineInt::of(ty), a, b, state),
            _ => return self.wrapped(op, MachineInt::of(ty), a, b),
        };
        SymVal::Lin(LinExpr::constant(folded))
    }

    fn int_arith(
        &mut self,
        ty: &Type,
        op: BinOp,
        lv: SymVal,
        rv: SymVal,
        state: &mut SymState,
    ) -> SymVal {
        let width = MachineInt::of(ty);
        let (Some(a), Some(b)) = (self.settle(&lv), self.settle(&rv)) else {
            return SymVal::Opaque;
        };
        let exact = match (op, a.as_const(), b.as_const()) {
            (BinOp::Mul, Some(x), Some(y)) => {
                return SymVal::Lin(LinExpr::constant(width.wrap(x.wrapping_mul(y))));
            }
            (BinOp::Mul, Some(k), _) => b.scale(k),
            (BinOp::Mul, _, Some(k)) => a.scale(k),
            (BinOp::Mul, ..) => return self.product(width, a, b, state),
            (BinOp::Add, ..) => a.add(&b),
            _ => a.sub(&b),
        };
        if let Some(e) = exact {
            if let Some(c) = e.as_const() {
                return SymVal::Lin(LinExpr::constant(width.wrap(c)));
            }
            if self.in_range(&e, state, width) {
                return SymVal::Lin(e);
            }
            if op == BinOp::Sub {
                return SymVal::Diff(e, width);
            }
        }
        self.wrapped(op, width, a, b)
    }

    /// Division, remainder and right shift. On non-negative operands they have
    /// linear bounds, exact ones when the divisor is a constant.
    fn quotient(
        &mut self,
        ty: &Type,
        op: BinOp,
        lv: &SymVal,
        rv: &SymVal,
        state: &mut SymState,
    ) -> SymVal {
        let width = MachineInt::of(ty);
        let (Some(a), Some(mut b)) = (self.settle(lv), self.settle(rv)) else {
            return SymVal::Opaque;
        };
        let shift = op == BinOp::Shr;
        let last = if width == MachineInt::U64 { 63 } else { 62 };
        if let (true, Some(by)) = (shift, b.as_const().filter(|by| (0..=last).contains(by))) {
            b = LinExpr::constant(1 << by);
        } else if shift {
            return self.wrapped(op, width, a, b);
        }
        let op = if shift { BinOp::Div } else { op };
        if let (Some(x), Some(y)) = (a.as_const(), b.as_const()) {
            if y != 0 && (x >= 0 || !shift) {
                let value = if op == BinOp::Div { x / y } else { x % y };
                return SymVal::Lin(LinExpr::constant(width.wrap(value)));
            }
        }
        let zero = LinExpr::constant(0);
        let is_positive = self.proven(state, &Form::lt(&zero, &b));
        if !is_positive || !self.proven(state, &Form::le(&zero, &a)) {
            let op = if shift { BinOp::Shr } else { op };
            let result = self.wrapped(op, width, a, b.clone());
            if let (BinOp::Mod, true, None, SymVal::Lin(rest)) = (op, is_positive, b.as_const(), &result) {
                if state.defined.insert(rest.terms[0].0) {
                    // The remainder has the sign of the dividend.
                    state.assume(Form::lt(rest, &b));
                    state.assume(rest.add(&b).map_or(Form::Opaque, |sum| Form::lt(&zero, &sum)));
                }
            }
            return result;
        }

        if let Some(k) = b.as_const() {
            let args = (a.clone(), b);
            // k*q <= a <= k*q + k-1 determines q.
            let term = Term { op: BinOp::Div, width, natural: true, args };
            let q = self.term(term, (0, width.bounds().1.max(I64_MAX)), Origin::Free);
            let Some(kq) = q.scale(k) else { return SymVal::Opaque };
            if state.defined.insert(q.terms[0].0) {
                state.assume(Form::le(&kq, &a));
                state.assume(kq.offset(k - 1).map_or(Form::Opaque, |top| Form::le(&a, &top)));
            }
            return match op {
                BinOp::Mod => a.sub(&kq).map_or(SymVal::Opaque, SymVal::Lin),
                _ => SymVal::Lin(q),
            };
        }
        if width == MachineInt::U64 && !self.proven(state, &Form::le(&a, &LinExpr::constant(I64_MAX))) {
            return self.wrapped(op, width, a, b);
        }
        self.divide(state, op, a, b)
    }

    /// `a & b` is not negative and not above an operand that is not negative.
    fn masked(&mut self, width: MachineInt, a: LinExpr, b: LinExpr, state: &mut SymState) -> SymVal {
        let result = self.wrapped(BinOp::BitAnd, width, a.clone(), b.clone());
        let zero = LinExpr::constant(0);
        if let SymVal::Lin(bits) = &result {
            for mask in [a, b] {
                if self.proven(state, &Form::le(&zero, &mask)) {
                    state.assume(Form::le(&zero, bits));
                    state.assume(Form::le(bits, &mask));
                }
            }
        }
        result
    }

    pub(super) fn compare(&mut self, op: BinOp, lv: SymVal, rv: SymVal) -> SymVal {
        SymVal::Bool(match (&lv, &rv) {
            (SymVal::Diff(d, width), SymVal::Lin(b)) => {
                compare_difference(op, d, *width, b, false)
            }
            (SymVal::Lin(a), SymVal::Diff(d, width)) => {
                compare_difference(op, d, *width, a, true)
            }
            (SymVal::Diff(..), SymVal::Diff(..)) => match (self.settle(&lv), self.settle(&rv)) {
                (Some(a), Some(b)) => linear_comparison(op, &a, &b),
                _ => Form::Opaque,
            },
            (SymVal::Lin(a), SymVal::Lin(b)) => linear_comparison(op, a, b),
            (SymVal::Bool(a), SymVal::Bool(b)) if !a.has_opaque() && !b.has_opaque() => {
                let same = Form::or(
                    Form::and(a.clone(), b.clone()),
                    Form::and(a.negate(), b.negate()),
                );
                match op {
                    BinOp::Eq => same.bounded(),
                    BinOp::Neq => same.negate().bounded(),
                    _ => Form::Opaque,
                }
            }
            (SymVal::Null, SymVal::Null) => known(op, true),
            (SymVal::Null, SymVal::NonNull | SymVal::Raw { .. })
            | (SymVal::NonNull | SymVal::Raw { .. }, SymVal::Null) => known(op, false),
            _ => Form::Opaque,
        })
    }
}

fn known(op: BinOp, equal: bool) -> Form {
    match op {
        BinOp::Eq if equal => Form::True,
        BinOp::Neq if !equal => Form::True,
        BinOp::Eq | BinOp::Neq => Form::False,
        _ => Form::Opaque,
    }
}

pub(super) fn linear_comparison(op: BinOp, a: &LinExpr, b: &LinExpr) -> Form {
    match op {
        BinOp::Lt => Form::lt(a, b),
        BinOp::Lte => Form::le(a, b),
        BinOp::Gt => Form::lt(b, a),
        BinOp::Gte => Form::le(b, a),
        BinOp::Eq => Form::eq(a, b),
        BinOp::Neq => Form::ne(a, b),
        _ => Form::Opaque,
    }
}
