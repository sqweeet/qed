//! Products and quotients of two unknowns. The solver is linear, so a product
//! is one more unknown, with facts next to it: how it compares to its factors
//! and to the products that share a factor with it. That covers the index
//! `y * w + x` of a grid with `w * h` cells. Each fact is a theorem about
//! natural numbers whose premises were proven on this path, so it goes to the
//! path and not to the unknown, which other paths share.
use crate::prover::linear::{Form, LinExpr};
use crate::prover::solver::Origin;
use crate::syntax::ast::BinOp;

use super::arith::{Term, I64_MAX};
use super::{FnVerifier, MachineInt, SymState, SymVal};

/// The product of two numbers up to this one fits.
const ROOT: i128 = 3_037_000_499;
/// Bounds to try for a factor.
const POWERS: [u32; 6] = [4, 8, 12, 16, 20, 26];
/// A product is compared with this many others.
const PEERS: usize = 6;

/// `product == other * shared`.
struct Peer {
    product: LinExpr,
    other: LinExpr,
}

impl FnVerifier<'_> {
    fn at_most(&mut self, state: &SymState, a: &LinExpr, b: &LinExpr) -> bool {
        self.proven(state, &Form::le(a, b))
    }

    /// Adds a fact unless it is known.
    fn learn(&mut self, state: &mut SymState, a: &LinExpr, b: &LinExpr) {
        if !self.at_most(state, a, b) {
            state.assume(Form::le(a, b));
        }
    }

    pub(super) fn product(&mut self, width: MachineInt, a: LinExpr, b: LinExpr, state: &mut SymState) -> SymVal {
        let (a, b) = if a > b { (b, a) } else { (a, b) };
        // What follows is about products up to the largest `int`.
        if !matches!(width, MachineInt::I64 | MachineInt::U64) {
            return self.wrapped(BinOp::Mul, width, a, b);
        }
        let zero = LinExpr::constant(0);
        let root = LinExpr::constant(ROOT);
        if !self.at_most(state, &zero, &a) || !self.at_most(state, &zero, &b) {
            let least = LinExpr::constant(-ROOT);
            if a == b && self.at_most(state, &least, &a) && self.at_most(state, &a, &root) {
                return SymVal::Lin(self.natural(a, b));
            }
            return self.wrapped(BinOp::Mul, width, a, b);
        }
        let known = self.known_product(state, &a, &b).is_some();
        let fits = known || self.at_most(state, &a, &root) && self.at_most(state, &b, &root);
        if !fits && !self.below_a_peer(state, &a, &b) && !self.below_a_peer(state, &b, &a) {
            return self.wrapped(BinOp::Mul, width, a, b);
        }
        SymVal::Lin(self.define(state, a, b))
    }

    /// The remainder and quotient of a natural number by a positive one. The
    /// dividend fits in an `int`.
    pub(super) fn divide(&mut self, state: &mut SymState, op: BinOp, a: LinExpr, b: LinExpr) -> SymVal {
        let term = Term { op: BinOp::Div, width: MachineInt::I64, natural: true, args: (a.clone(), b.clone()) };
        let quotient = self.term(term, (0, I64_MAX), Origin::Lost);
        let is_new = state.defined.insert(quotient.terms[0].0);
        // quotient * b <= a, so this product fits.
        let whole = self.define(state, quotient.clone(), b.clone());
        if is_new {
            state.assume(Form::le(&quotient, &a));
            state.assume(Form::le(&whole, &a));
            state.assume(whole.add(&b).map_or(Form::Opaque, |next| Form::lt(&a, &next)));
        }
        match op {
            BinOp::Mod => a.sub(&whole).map_or(SymVal::Opaque, SymVal::Lin),
            _ => SymVal::Lin(quotient),
        }
    }

    fn natural(&mut self, a: LinExpr, b: LinExpr) -> LinExpr {
        let args = if a > b { (b, a) } else { (a, b) };
        self.term(Term { op: BinOp::Mul, width: MachineInt::I64, natural: true, args }, (0, I64_MAX), Origin::Lost)
    }

    /// The product of these natural numbers if this path has computed it.
    fn known_product(&self, state: &SymState, a: &LinExpr, b: &LinExpr) -> Option<&LinExpr> {
        let args = if a > b { (b.clone(), a.clone()) } else { (a.clone(), b.clone()) };
        let term = Term { op: BinOp::Mul, width: MachineInt::I64, natural: true, args };
        self.terms.get(&term).filter(|product| state.defined.contains(&product.terms[0].0))
    }

    /// The latest products on this path with the factor `shared`.
    fn peers(&self, state: &SymState, shared: &LinExpr) -> Vec<Peer> {
        let mut found: Vec<Peer> = Vec::new();
        for (term, product) in &self.terms {
            if term.op != BinOp::Mul || !term.natural || !state.defined.contains(&product.terms[0].0) {
                continue;
            }
            let (a, b) = &term.args;
            let other = if a == shared { b } else if b == shared { a } else { continue };
            found.push(Peer { product: product.clone(), other: other.clone() });
        }
        found.sort_unstable_by_key(|peer| std::cmp::Reverse(peer.product.terms[0].0));
        found.truncate(PEERS);
        found
    }

    fn below_a_peer(&mut self, state: &SymState, a: &LinExpr, shared: &LinExpr) -> bool {
        self.peers(state, shared).iter().any(|peer| self.at_most(state, a, &peer.other))
    }

    /// Names `a * b`, of which the caller knows that it fits, and says what
    /// follows. The path may know more than the last time.
    fn define(&mut self, state: &mut SymState, a: LinExpr, b: LinExpr) -> LinExpr {
        let product = self.natural(a.clone(), b.clone());
        let id = product.terms[0].0;
        let is_new = !state.defined.contains(&id);
        let one = LinExpr::constant(1);
        for (x, shared) in [(&a, &b), (&b, &a)] {
            if is_new {
                if self.at_most(state, &one, shared) {
                    self.learn(state, x, &product);
                }
                let bound = POWERS.iter().find(|&&n| self.at_most(state, x, &LinExpr::constant(1 << n)));
                if let Some(limit) = bound.and_then(|&n| shared.scale(1 << n)) {
                    self.learn(state, &product, &limit);
                }
            }
            for Peer { product: other, other: y } in self.peers(state, shared) {
                if other == product {
                    continue;
                }
                match x.sub(&y).and_then(|gap| gap.as_const()) {
                    Some(gap) => {
                        if let Some(shifted) = shared.scale(gap).and_then(|e| e.add(&other)) {
                            self.learn(state, &product, &shifted);
                            self.learn(state, &shifted, &product);
                        }
                    }
                    None => {
                        self.compare_products(state, (x, &product), (&y, &other), shared);
                        self.compare_products(state, (&y, &other), (x, &product), shared);
                    }
                }
            }
            if a == b {
                break;
            }
        }
        state.defined.insert(id);
        product
    }

    /// `x < y` leaves room for one more `shared` between the products.
    fn compare_products(
        &mut self,
        state: &mut SymState,
        (x, less): (&LinExpr, &LinExpr),
        (y, more): (&LinExpr, &LinExpr),
        shared: &LinExpr,
    ) {
        if self.proven(state, &Form::lt(x, y)) {
            if let Some(next) = less.add(shared) {
                self.learn(state, &next, more);
            }
        } else if self.at_most(state, x, y) {
            self.learn(state, less, more);
        }
    }
}
