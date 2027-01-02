//! Which fields a call may write. A link that is known to be null stays null
//! during a call of a function that writes no such field.

use std::collections::{HashMap, HashSet};

use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::walk::{each_expr, each_expr_in, each_stmt_in};

/// A field of any object of this struct.
type Place = (Type, usize);

#[derive(Debug, Clone, Default, PartialEq)]
struct Written {
    /// Foreign code, or an element that is a whole struct.
    anything: bool,
    fields: HashSet<Place>,
}

/// By the key of the function.
#[derive(Default)]
pub(super) struct Writes(HashMap<String, Written>);

impl Writes {
    /// `order` is that of `callgraph::call_order`: callees first.
    pub fn new(program: &CheckedProgram, order: &[(Vec<usize>, bool)]) -> Self {
        let mut writes = Self::default();
        let mut every = Written::default();
        for func in &program.functions {
            let own = own_writes(func);
            every.anything |= own.anything;
            every.fields.extend(own.fields);
        }
        for (group, _) in order {
            // Whatever one function of a cycle writes, the others may write too.
            let mut all = Written::default();
            for func in group.iter().map(|index| &program.functions[*index]) {
                let own = own_writes(func);
                all.anything |= own.anything;
                all.fields.extend(own.fields);
                each_expr_in(&func.body, &mut |e| writes.add_call(e, (program, group), &every, &mut all));
            }
            for index in group {
                writes.0.insert(program.functions[*index].key.clone(), all.clone());
            }
        }
        writes
    }

    fn add_call(&self, expr: &TExpr, (program, group): (&CheckedProgram, &[usize]), every: &Written, all: &mut Written) {
        match &expr.kind {
            TExprKind::Call { callee_key, .. } => match self.0.get(callee_key) {
                Some(known) => {
                    all.anything |= known.anything;
                    all.fields.extend(known.fields.iter().cloned());
                }
                None => all.anything |= !group.iter().any(|index| program.functions[*index].key == *callee_key),
            },
            TExprKind::CallIndirect { .. } if expr.taken_place().is_none() => {
                all.anything = true;
                all.fields.extend(every.fields.iter().cloned());
            }
            _ => {}
        }
    }

    /// May something that `expr` calls write this field?
    pub fn in_expr(&self, expr: &TExpr, object: &Type, offset: usize) -> bool {
        let mut found = false;
        each_expr(expr, &mut |e| found |= self.in_itself(e, object, offset));
        found
    }

    /// The same without the operands.
    pub fn in_itself(&self, expr: &TExpr, object: &Type, offset: usize) -> bool {
        match &expr.kind {
            TExprKind::Call { callee_key, .. } => self.in_call(callee_key, object, offset),
            TExprKind::CallIndirect { .. } => expr.taken_place().is_none(),
            _ => false,
        }
    }

    fn in_call(&self, callee: &str, object: &Type, offset: usize) -> bool {
        self.0.get(callee).is_none_or(|known| known.anything || known.fields.contains(&place(object, offset)))
    }
}

/// The field, whether the object is behind a pointer or not.
pub(super) fn place(object: &Type, offset: usize) -> (Type, usize) {
    match object {
        Type::Pointer(inner) => ((**inner).clone(), offset),
        other => (other.clone(), offset),
    }
}

fn own_writes(func: &TFunction) -> Written {
    let mut out = Written::default();
    each_stmt_in(&func.body, &mut |stmt| match stmt {
        TStmt::StoreField { base, offset, field_ty, .. } => {
            out.anything |= matches!(field_ty, Type::Struct(..));
            out.fields.insert(place(&base.ty, *offset));
        }
        TStmt::StoreIndex { elem_ty, .. } => out.anything |= matches!(elem_ty, Type::Struct(..)),
        _ => {}
    });
    out
}
