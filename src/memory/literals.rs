//! Array literals that a call only reads, such as `["in", "like"].contains(s)`.
//! They need no memory of their own at run time: the program contains them,
//! like a constant array.
use std::collections::HashMap;

use crate::sema::ir::{Static, StaticValue, TExpr, TExprKind};
use crate::syntax::ast::{Type, UnaryOp};

use super::summary::Summary;
use super::value::{Held, Loan, Root};

/// The literals of a program that became static, each content once.
#[derive(Default)]
pub(super) struct Literals {
    names: HashMap<String, String>,
    statics: Vec<Static>,
}

impl Literals {
    /// The address of the array literal, if every element is known.
    pub fn address(&mut self, array: &TExpr) -> Option<TExpr> {
        let TExprKind::ArrayLit { elem_ty, elems, .. } = &array.kind else { return None };
        if elems.is_empty() {
            return None;
        }
        let values: Vec<StaticValue> = elems.iter().map(|e| value(e, elem_ty)).collect::<Option<_>>()?;
        let content = format!("{elem_ty:?} {values:?}");
        let count = self.names.len();
        let sym = self.names.entry(content).or_insert_with(|| {
            let sym = format!("_qed_literal_{count}");
            self.statics.push(Static { sym: sym.clone(), elem: Some(elem_ty.clone()), values });
            sym
        });
        Some(TExpr { kind: TExprKind::FuncRef { target_sym: sym.clone() }, ..array.clone() })
    }

    pub fn finish(self) -> Vec<Static> {
        self.statics
    }
}

fn value(e: &TExpr, elem: &Type) -> Option<StaticValue> {
    Some(match (&e.kind, elem) {
        (TExprKind::StrLit(text), Type::Str) => StaticValue::Text(text.clone()),
        (TExprKind::BoolLit(b), Type::Bool) => StaticValue::Word(i64::from(*b)),
        (TExprKind::IntLit(n), Type::Int | Type::Enum(..)) => StaticValue::Word(*n),
        (TExprKind::IntLit(n), Type::U8 | Type::Narrow(_)) => StaticValue::Word(elem.wrap_int(*n)),
        (TExprKind::FloatLit(x), Type::Float) => StaticValue::Word(x.to_bits() as i64),
        (TExprKind::FloatLit(x), Type::F32) => StaticValue::Word(i64::from((*x as f32).to_bits())),
        (TExprKind::Unary { op: UnaryOp::Neg, expr }, _) => match (value(expr, elem)?, elem) {
            (StaticValue::Word(bits), Type::Float) => StaticValue::Word((-f64::from_bits(bits as u64)).to_bits() as i64),
            (StaticValue::Word(bits), Type::F32) => {
                StaticValue::Word(i64::from((-f32::from_bits(bits as u32)).to_bits()))
            }
            (StaticValue::Word(n), _) => StaticValue::Word(elem.wrap_int(n.wrapping_neg())),
            _ => return None,
        },
        _ => return None,
    })
}

impl Summary {
    /// Does the call do nothing with argument `index` but read its elements?
    pub fn only_reads(&self, index: usize) -> bool {
        let root = Root::Param(index);
        let of = |loan: &Loan| loan.root == root;
        let held = |entry: &Held| entry.loan.as_ref().is_some_and(of);
        self.params.get(index).is_some_and(|effect| *effect == Default::default())
            && !self.result.loans.iter().any(of)
            && !self.result.held.iter().any(held)
            && self.exit.as_ref().is_some_and(|exit| exit.kept.iter().all(|(into, entry)| *into != index && !held(entry)))
            && !self.stores.iter().any(|(into, entry)| of(into) || held(entry))
            && !self.takes.iter().any(of)
            && !self.moves.iter().any(|part| part.from == index || of(&part.into))
    }
}
