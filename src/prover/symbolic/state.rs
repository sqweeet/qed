//! What is known at one point of one path.
use crate::prover::hash::{HashMap, HashSet};
use crate::prover::linear::{Form, LinExpr};
use crate::prover::solver::Cond;

use super::difference::MachineInt;

#[derive(Debug, Clone)]
pub(super) enum SymVal {
    Lin(LinExpr),
    /// Mathematical difference before wrapping to the operand type.
    Diff(LinExpr, MachineInt),
    Bool(Form),
    /// Slice with symbolic length `len >= 0`
    Slice(LinExpr),
    /// String with a stable identity. Its length is looked up in the state.
    Str(usize),
    /// Raw pointer to the start of a buffer with at least `bytes` valid bytes,
    /// and no more than that when `exact`.
    Raw { bytes: LinExpr, exact: bool },
    /// Statically known null pointer
    Null,
    /// Statically known non-null pointer
    NonNull,
    /// Pointer to a tracked struct, or the struct itself for an inline value.
    /// The pointer may still be null: facts hold wherever it is dereferenced.
    Obj(usize),
    Opaque,
}

impl SymVal {
    pub(super) fn form(self) -> Form {
        match self {
            SymVal::Bool(form) => form,
            _ => Form::Opaque,
        }
    }

    /// Both are certainly the same value. Two unknown values never are.
    pub(super) fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (SymVal::Lin(a), SymVal::Lin(b)) | (SymVal::Slice(a), SymVal::Slice(b)) => a == b,
            (SymVal::Diff(a, wa), SymVal::Diff(b, wb)) => a == b && wa == wb,
            (SymVal::Bool(a), SymVal::Bool(b)) => a == b && !a.has_opaque(),
            (SymVal::Str(a), SymVal::Str(b)) | (SymVal::Obj(a), SymVal::Obj(b)) => a == b,
            (SymVal::Raw { bytes: a, exact: x }, SymVal::Raw { bytes: b, exact: y }) => {
                a == b && x == y
            }
            (SymVal::Null, SymVal::Null) | (SymVal::NonNull, SymVal::NonNull) => true,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct SymState {
    pub env: HashMap<usize, SymVal>,
    pub path: Vec<Cond>,
    /// Some assumption could not be expressed.
    pub opaque: bool,
    /// A loop or a call lies behind, and only its contract was followed.
    pub skipped: bool,
    pub terminated: bool,
    /// Field facts keyed by `(object, offset)`. An absent field has a value
    /// that nobody has read since it was last written.
    pub fields: HashMap<(usize, usize), SymVal>,
    /// Objects whose address is stored somewhere besides local variables.
    pub exposed: HashSet<usize>,
    /// Current lengths of strings that are not literals.
    pub text: HashMap<usize, LinExpr>,
    /// A length each string has had: its buffer is at least one byte larger.
    pub room: HashMap<usize, LinExpr>,
    /// Quotients and remainders whose definition is among the assumptions.
    pub defined: HashSet<usize>,
    /// Fields of objects the function did not receive directly may have been
    /// written, so a summary by known paths would be incomplete.
    pub deep: bool,
}

impl SymState {
    pub(super) fn assume(&mut self, form: Form) {
        self.opaque |= form.has_opaque();
        match form {
            Form::True | Form::Opaque => {}
            other => self.path.push(Cond::new(other)),
        }
    }
}
