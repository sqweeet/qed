//! Error messages. Each one names the variables and lines involved and gives
//! one way to fix the program.

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::is_closure;
use crate::sema::collect::is_memory;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{Type, TUPLE};
use crate::syntax::reserved::is_made_up;

use super::super::value::{Cause, Dead, Gone, Loan, Reach, Root, Val};
use super::super::walk::direct_local;
use super::take::Taker;
use super::Analyzer;

impl Analyzer<'_> {
    pub(super) fn error(&self, code: &'static str, span: Span, message: String, hint: String) -> CompileError {
        CompileError::with_span(code, &self.func.file, &self.func.source, span, message).with_hint(hint)
    }

    pub(super) fn root_name(&self, root: Root) -> String {
        match root {
            Root::Slot(slot) if self.is_hidden(slot) => {
                "a temporary value".to_string()
            }
            Root::Slot(slot) => format!("'{}'", self.slots.names[slot]),
            Root::Param(index) if is_memory(&self.func.params[index].2) => "a variable of a module".to_string(),
            Root::Param(index) => format!("'{}'", self.func.params[index].0),
            Root::Holder => "the object itself".to_string(),
        }
    }

    /// The program has no name for this slot.
    pub(super) fn is_hidden(&self, slot: usize) -> bool {
        self.is_temp(slot) || is_made_up(&self.slots.names[slot])
    }

    pub(super) fn slot_name(&self, slot: usize) -> String {
        if self.is_hidden(slot) { "this value".to_string() } else { format!("'{}'", self.slots.names[slot]) }
    }

    /// The source text of a place, as far as it can be told.
    pub(super) fn place_name(&self, expr: &TExpr) -> Option<String> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) if !self.is_hidden(*slot) => {
                Some(self.slots.names[*slot].clone())
            }
            TExprKind::Cast { expr, .. } | TExprKind::SlicePtr { slice: expr } => self.place_name(expr),
            TExprKind::FieldLoad { base, offset, .. } => {
                let layout = self.ctx.types.pointee(&base.ty)?;
                let (field, _, _) = layout.fields.iter().find(|(_, _, at)| at == offset)?;
                if is_memory(&base.ty) {
                    return Some(field.clone());
                }
                // The members of a tuple are the fields `_0`, `_1`...
                let member = field.strip_prefix('_').filter(|_| layout.display_name.contains(TUPLE));
                Some(format!("{}.{}", self.place_name(base)?, member.unwrap_or(field)))
            }
            TExprKind::IndexLoad { base, .. } => Some(format!("{}[..]", self.place_name(base)?)),
            _ => None,
        }
    }

    pub(super) fn quoted_place(&self, expr: &TExpr) -> String {
        self.place_name(expr).map_or("this value".to_string(), |name| format!("'{name}'"))
    }

    fn is_owned_field(&self, expr: &TExpr) -> bool {
        match &expr.kind {
            TExprKind::FieldLoad { base, offset, .. } => self.ctx.types.owns_field(&base.ty, *offset),
            TExprKind::Cast { expr, .. } => self.is_owned_field(expr),
            _ => false,
        }
    }

    pub(super) fn gone_error(&self, slot: usize, gone: Gone, span: Span) -> CompileError {
        let name = &self.slots.names[slot];
        let line = gone.span.line;
        let may = if gone.always { "was" } else { "may already be" };
        if gone.freed {
            return self.error(
                "E0406",
                span,
                format!("use after free of '{name}' (it {may} freed at line {line})"),
                "remove the `free(...)`: QED frees the value at the end of its scope".to_string(),
            );
        }
        let hint = if gone.always {
            format!("use '{name}' before line {line}, or pass a copy there: `{name}.clone()`")
        } else {
            format!("assign a new value to '{name}' after line {line}, or leave the block right after moving it")
        };
        self.error(
            "E0406",
            span,
            format!("use of moved value '{name}' (it {may} moved at line {line})"),
            hint,
        )
    }

    pub(super) fn dead_slot_error(&self, slot: usize, dead: &Dead, span: Span) -> CompileError {
        if !self.slots.names[slot].starts_with("__qed_for_") {
            return self.dead_error(&self.slot_name(slot), dead, span);
        }
        self.error(
            "E0410",
            if dead.span.line > 0 { dead.span } else { span },
            format!("cannot change {} while iterating over it", dead.owner),
            "collect the changes and apply them after the loop, or leave the loop right after the change".to_string(),
        )
    }

    pub(super) fn dead_error(&self, what: &str, dead: &Dead, span: Span) -> CompileError {
        let owner = &dead.owner;
        let line = dead.span.line;
        let (code, reason, hint) = match dead.cause {
            Cause::Freed => (
                "E0406",
                format!("{owner} was freed at line {line}"),
                format!("use the value before {owner} is freed, or copy it first"),
            ),
            Cause::Moved => (
                "E0406",
                format!("its owner {owner} was moved at line {line}"),
                "use the value before the move, or copy it first".to_string(),
            ),
            Cause::Replaced => (
                "E0406",
                format!("{owner} got a new value at line {line}, which freed the old one"),
                format!("use the value before assigning to {owner}, or copy it first"),
            ),
            Cause::Overwritten => (
                "E0406",
                format!("line {line} may replace this element of {owner}"),
                "copy the element first: a string with an f-string, a row with `[..]`".to_string(),
            ),
            Cause::Changed => (
                "E0406",
                format!("line {line} may release this part of {owner}"),
                "finish using the borrowed value before changing its owner, or copy it first".to_string(),
            ),
            Cause::Taken => (
                "E0406",
                format!("line {line} moves a part out of {owner}, and this value may belong to it"),
                "read what you need before the move, or load the value again after it".to_string(),
            ),
            Cause::LeftScope => (
                "E0406",
                format!("its owner {owner} went out of scope"),
                match owner.strip_prefix('\'').and_then(|name| name.strip_suffix('\'')) {
                    Some(name) => format!("declare {owner} in the outer block, or give its value away with `move {name}`"),
                    None => "store the value in a variable of the outer block first".to_string(),
                },
            ),
            Cause::ArenaEnded => (
                "E0408",
                "the `arena` block that owned it ended".to_string(),
                "allocate the value outside the `arena` block".to_string(),
            ),
        };
        let hint = if what.contains("value stored") && !matches!(dead.cause, Cause::LeftScope | Cause::ArenaEnded) {
            format!(
                "store `null` or a new value in the field after line {line}, before it is read; an `own` field \
                 keeps its own copy of a string"
            )
        } else {
            hint
        };
        self.error(code, span, format!("{what} points to freed memory: {reason}"), hint)
    }

    /// A `prev` would still be right if it always led to a node in front.
    /// Names the store that may do something else.
    pub(super) fn with_store(&self, mut error: CompileError, object: &Type, offset: usize) -> CompileError {
        let layout = self.ctx.types.pointee(object);
        let field = layout.and_then(|l| l.fields.iter().find(|(_, _, at)| *at == offset));
        if let (Some((name, ..)), Some((file, line)), Some(hint)) = (field, self.ctx.back.store(object, offset), &mut error.hint) {
            let place = if *file == self.func.file { String::new() } else { format!(" of {file}") };
            hint.push_str(&format!(
                "; '{name}' would stay valid if it always led to a node in front of its own, but the store in line \
                 {line}{place} may do something else: link the nodes first, then set '{name}'"
            ));
        }
        error
    }

    pub(super) fn operand_released_error(&self, source: &TExpr, dead: &Dead) -> CompileError {
        let place = self.quoted_place(source);
        if matches!(source.ty, Type::Slice(_)) && dead.cause == Cause::Moved && place == dead.owner {
            let name = self.place_name(source).unwrap_or_default();
            return self.error(
                "E0406",
                source.span,
                format!("{place} is given away twice in the same expression"),
                format!("a slice owns its rows, so give it a copy: `{name}[..]`"),
            );
        }
        self.error(
            "E0406",
            source.span,
            format!(
                "{place} is released at line {} before the same expression uses it: it belongs to {}",
                dead.span.line, dead.owner
            ),
            "store the other value in a variable first, then use it here".to_string(),
        )
    }

    /// `alone`: the released memory was found through the same argument.
    pub(super) fn argument_conflict_error(
        &self,
        source: &TExpr,
        owner: Root,
        callee: &str,
        alone: bool,
    ) -> CompileError {
        let place = self.quoted_place(source);
        let hint = match alone {
            // The analyzer does not know which closure of that type it calls.
            true if callee == "the closure" => "if it calls a closure in the statement that replaces the value, make that call \
                 in a statement before: `let n = r();`; otherwise do not use the value after the release"
                .to_string(),
            true if callee.contains('.') => format!("in '{callee}', do not use `self` after the release"),
            true => format!("in '{callee}', do not use the argument after the release"),
            false => "pass a copy, or make the call without this argument".to_string(),
        };
        self.error(
            "E0406",
            source.span,
            format!("'{callee}' may release {place} and use it after that: it belongs to {}", self.root_name(owner)),
            hint,
        )
    }

    pub(super) fn replaced_owner_error(&self, slot: usize, value: &TExpr, span: Span) -> CompileError {
        let name = &self.slots.names[slot];
        let hint = match self.place_name(value) {
            Some(place) if self.is_owned_field(value) => format!("write `{name} = move {place};`"),
            _ => format!("copy the value first, or walk with a second variable that only borrows '{name}'"),
        };
        self.error(
            "E0406",
            span,
            format!("the new value of '{name}' is part of the old one, which this assignment frees"),
            hint,
        )
    }

    pub(super) fn outlives_error(&self, loan: &Loan, span: Span) -> CompileError {
        let owner = self.root_name(loan.root);
        let name = owner.trim_matches('\'');
        let hint = match loan.reach {
            Reach::Whole => format!(
                "give {owner} to its owner first, and store the pointer from there: `list.push({name}); item.next = list.get(list.len - 1);`"
            ),
            _ => format!("store a copy, or give ownership away with `move {name}`"),
        };
        self.error(
            "E0406",
            span,
            format!("a value borrowed from {owner} does not live long enough to be stored here"),
            hint,
        )
    }

    pub(super) fn links_error(&self, source: &TExpr, callee: &str) -> CompileError {
        let place = self.quoted_place(source);
        self.error(
            "E0406",
            source.span,
            format!("'{callee}' stores a part of {place} behind a plain pointer of {place}, which may lead to another object"),
            format!("reset the plain pointers of {place} before the call, or take the argument in '{callee}' without `own`"),
        )
    }

    pub(super) fn return_local_error(&self, loan: &Loan, span: Span) -> CompileError {
        let owner = self.root_name(loan.root);
        let name = owner.trim_matches('\'');
        let is_enum = matches!(loan.root, Root::Slot(slot) if self.ctx.types.is_data_enum(&self.slots.types[slot]));
        let hint = match loan.reach {
            Reach::Inside if is_enum => format!("write `match move {name}`, so that the arm owns its value"),
            Reach::Whole => format!("return '{name}' itself, or `move {name}`"),
            _ => format!("return a copy, or take the part out of {owner} with `move`"),
        };
        self.error(
            "E0406",
            span,
            format!("cannot return a value borrowed from local {owner}, which is freed when the function returns"),
            hint,
        )
    }

    pub(super) fn mixed_return_error(&self, owned_at: Span, span: Span) -> CompileError {
        self.error(
            "E0406",
            span,
            format!(
                "this path returns a borrowed value, but line {} returns a new one that the caller must free",
                owned_at.line
            ),
            "return the same kind on every path: take the parameter as `own`, or return a copy".to_string(),
        )
    }

    pub(super) fn borrowed_take_error(&self, source: &TExpr, val: &Val, taker: Taker, span: Span) -> CompileError {
        let place = self.quoted_place(source);
        let loan = val.tied().next().expect("a borrowed value");
        let owner = self.root_name(loan.root);
        let target = taker.name();
        let name = self.place_name(source);
        let hint = match (name, loan.root) {
            (Some(name), _) if self.is_owned_field(source) => {
                let left = match self.ctx.types.empty_variant(&source.ty) {
                    Some(_) => "its empty variant",
                    None => "null",
                };
                format!("write `move {name}` to take the value and leave {left} there")
            }
            (Some(name), Root::Param(index)) if is_closure(&self.func.params[index].2) => {
                format!("the closure keeps '{name}' for its next call: give a copy away, `{name}.clone()`")
            }
            (Some(name), Root::Param(index)) if direct_local(source).is_some() => {
                format!("declare the parameter as `own {name}`, so the caller gives '{}' away", self.func.params[index].0)
            }
            (_, Root::Slot(slot)) if loan.reach == Reach::Whole && !self.is_temp(slot) => {
                format!("give ownership away with `move {}`", self.slots.names[slot])
            }
            _ if matches!(source.ty, Type::Slice(_)) => {
                "add `[..]` to copy the row, or write `move` before it to leave an empty one there".to_string()
            }
            _ => "take the value out of its owner first, or make a copy with `.clone()`".to_string(),
        };
        self.error("E0406", span, format!("{place} is borrowed from {owner} and cannot be given to {target}"), hint)
    }

    pub(super) fn no_empty_variant_error(&self, source: &TExpr, ty: &Type, span: Span) -> CompileError {
        let place = self.quoted_place(source);
        if self.ctx.types.is_interface(ty) {
            let message = format!("{place} cannot be moved out: a value of the interface '{ty}' is never empty, so nothing could stay there");
            return self.error("E0406", span, message, format!("store an `Option<{ty}>`, or put another object there"));
        }
        self.error(
            "E0406",
            span,
            format!("{place} cannot be moved out: every variant of '{ty}' holds memory, so nothing could stay there"),
            format!("add a variant without a payload to '{ty}'"),
        )
    }

    pub(super) fn value_take_error(&self, source: &TExpr, callee: &str) -> CompileError {
        let place = self.quoted_place(source);
        self.error(
            "E0406",
            source.span,
            format!("{place} is stored by value and cannot be given to '{callee}', which takes ownership"),
            "create the struct with `new`, or let the method borrow it with a plain `self`".to_string(),
        )
    }

    pub(super) fn partly_owned_error(&self, slot: usize, val: &Val, span: Span) -> CompileError {
        let name = self.slot_name(slot);
        let owner = val.tied().next().map_or(String::new(), |l| format!(" from {}", self.root_name(l.root)));
        self.error(
            "E0406",
            span,
            format!("{name} is owned on some paths but borrowed{owner} on others, so it cannot be given away"),
            format!("make {name} own its data on every path, for example with a copy"),
        )
    }

    pub(super) fn fill_error(&self, source: &TExpr, callee: &str) -> CompileError {
        let place = self.quoted_place(source);
        self.error(
            "E0406",
            source.span,
            format!("'{callee}' may store borrowed strings through {place}, but a `str[]` owns its strings"),
            format!("let '{callee}' take the slice itself instead of a `*str`"),
        )
    }

    pub(super) fn reached_take_error(&self, source: &TExpr, loan: &Loan, callee: &str) -> CompileError {
        let place = self.quoted_place(source);
        let owner = self.root_name(loan.root);
        self.error(
            "E0406",
            source.span,
            format!("'{callee}' frees or gives away a pointer stored in {place}, but the value belongs to {owner}"),
            format!("store a copy in {place}, or do not let '{callee}' take ownership"),
        )
    }
}
