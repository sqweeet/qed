//! Messages.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind, TFunction};

use super::super::types::Types;
use super::value::Dead;
use super::Pass;

/// Something uses an object that is not there any more.
#[derive(Debug, Clone)]
pub(super) struct Fault {
    pub func: usize,
    pub span: Span,
    pub what: Option<String>,
    pub dead: Rc<Dead>,
    /// Somebody frees it or gives it away again.
    pub again: Option<bool>,
}

impl Pass<'_> {
    pub(super) fn report(&self, fault: &Fault) -> CompileError {
        let func = self.funcs[fault.func];
        let (dead, what) = (&fault.dead, fault.what.as_ref());
        let mut place = format!("at line {}", dead.span.line);
        if dead.func != fault.func {
            let giver = self.funcs[dead.func];
            place = match super::super::globals::is_named(&giver.name) {
                true => format!("in '{}' {place}", giver.name),
                false => format!("in a function value {place}"),
            };
            if giver.file != func.file {
                place = format!("{place} of {}", giver.file);
            }
        }
        let name = what.map_or("this pointer".to_string(), |name| format!("'{name}'"));
        let error = |code, message: String, hint: &str| {
            CompileError::with_span(code, &func.file, &func.source, fault.span, message).with_hint(hint)
        };
        if dead.null {
            return error(
                "E0406",
                format!("{name} is null here: 'free' {place} left the field empty"),
                "store a new object in the field first, or read it before the 'free'",
            );
        }
        let state = if dead.freed { "may already be freed" } else { "may already have an owner that frees it" };
        match fault.again {
            Some(true) => error(
                "E0407",
                format!("double free of {name}: the object {state} ({place})"),
                "remove one 'free', or store 'null' in every plain field that led to the object",
            ),
            Some(false) => error(
                "E0406",
                format!("cannot give {name} to an owner: the object {state} ({place})"),
                "only one owner can free an object: give each owner an object of its own",
            ),
            None if dead.freed => error(
                "E0406",
                format!("{name} leads to an object that may be freed ({place})"),
                "after the 'free', store 'null' or a new object in every plain field that led to it, \
                 or declare the one field that keeps it 'own'",
            ),
            None => error(
                "E0406",
                format!("{name} leads to an object that may have another owner by now ({place}), which frees it"),
                "read the object through its owner, or store 'null' or a new object in this field first",
            ),
        }
    }
}

/// `a.b.c`, as the program calls it.
pub(super) fn describe(types: &Types, func: &TFunction, expr: &TExpr) -> Option<String> {
    match &expr.kind {
        TExprKind::LoadLocal(slot) => Some(func.slot_names[*slot].clone()).filter(|name| !name.starts_with("__")),
        TExprKind::Cast { expr, .. } => describe(types, func, expr),
        TExprKind::FieldLoad { base, offset, .. } => {
            let layout = types.pointee(&base.ty).or_else(|| base.ty.struct_layout(types.layouts))?;
            let (field, _, _) = layout.fields.iter().find(|(_, _, at)| at == offset)?;
            Some(format!("{}.{field}", describe(types, func, base)?))
        }
        _ => expr.taken_place().and_then(|place| describe(types, func, place)),
    }
}
