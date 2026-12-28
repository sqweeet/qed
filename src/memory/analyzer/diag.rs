//! Error messages. Each one names the variables and lines involved and gives
//! one way to fix the program.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TExprKind};

use super::super::value::{Cause, Dead, Gone, Loan, Reach, Root, Val};
use super::super::walk::direct_local;
use super::take::Taker;
use super::Analyzer;

impl Analyzer<'_> {
    fn error(&self, code: &'static str, span: Span, message: String, hint: String) -> CompileError {
        CompileError::with_span(code, &self.func.file, &self.func.source, span, message).with_hint(hint)
    }

    pub(super) fn root_name(&self, root: Root) -> String {
        match root {
            Root::Slot(slot) if self.is_temp(slot) || self.slots.names[slot].starts_with("__") => {
                "a temporary value".to_string()
            }
            Root::Slot(slot) => format!("'{}'", self.slots.names[slot]),
            Root::Param(index) => format!("'{}'", self.func.params[index].0),
        }
    }

    /// The source text of a place, as far as it can be told.
    fn place_name(&self, expr: &TExpr) -> Option<String> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) if !self.slots.names[*slot].starts_with("__") => {
                Some(self.slots.names[*slot].clone())
            }
            TExprKind::Cast { expr, .. } | TExprKind::SlicePtr { slice: expr } => self.place_name(expr),
            TExprKind::FieldLoad { base, offset, .. } => {
                let layout = self.ctx.types.pointee(&base.ty)?;
                let (field, _, _) = layout.fields.iter().find(|(_, _, at)| at == offset)?;
                Some(format!("{}.{}", self.place_name(base)?, field))
            }
            TExprKind::IndexLoad { base, .. } => Some(format!("{}[..]", self.place_name(base)?)),
            _ => None,
        }
    }

    fn quoted_place(&self, expr: &TExpr) -> String {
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
            format!("use '{name}' before line {line}, or pass a copy there")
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

    pub(super) fn dead_error(&self, what: &str, dead: &Dead, span: Span) -> CompileError {
        let owner = &dead.owner;
        let line = dead.span.line;
        if what.starts_with("'__for_") {
            return self.error(
                "E0410",
                if line > 0 { dead.span } else { span },
                format!("cannot change {owner} while iterating over it"),
                "collect the changes and apply them after the loop, or leave the loop right after the change"
                    .to_string(),
            );
        }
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
                format!("line {line} may replace this string in {owner}"),
                "copy the string first, for example with an f-string".to_string(),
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
        self.error(code, span, format!("{what} points to freed memory: {reason}"), hint)
    }

    pub(super) fn operand_released_error(&self, source: &TExpr, dead: &Dead) -> CompileError {
        let place = self.quoted_place(source);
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

    pub(super) fn argument_conflict_error(&self, source: &TExpr, dead: &Dead, callee: &str) -> CompileError {
        let place = self.quoted_place(source);
        self.error(
            "E0406",
            source.span,
            format!("'{callee}' may release {place} while it runs: it belongs to {}", dead.owner),
            "pass a copy, or make the call without this argument".to_string(),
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
        self.error(
            "E0406",
            span,
            format!("a value borrowed from {owner} does not live long enough to be stored here"),
            format!("store a copy, or give ownership away with `move {}`", owner.trim_matches('\'')),
        )
    }

    pub(super) fn return_local_error(&self, loan: &Loan, span: Span) -> CompileError {
        let owner = self.root_name(loan.root);
        let name = owner.trim_matches('\'');
        let hint = match loan.reach {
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
        let target = match taker {
            Taker::Field => "an owned field".to_string(),
            Taker::Element => "an owned buffer".to_string(),
            Taker::Payload => "an owned value".to_string(),
            Taker::Argument(callee) => format!("'{callee}', which takes ownership"),
        };
        let name = self.place_name(source);
        let hint = match (name, loan.root) {
            (Some(name), _) if self.is_owned_field(source) => {
                format!("write `move {name}` to take the value and leave null there")
            }
            (Some(name), Root::Param(index)) if direct_local(source).is_some() => {
                format!("declare the parameter as `own {name}`, so the caller gives '{}' away", self.func.params[index].0)
            }
            (_, Root::Slot(slot)) if loan.reach == Reach::Whole && !self.is_temp(slot) => {
                format!("give ownership away with `move {}`", self.slots.names[slot])
            }
            _ => "take the value out of its owner first, or make a copy".to_string(),
        };
        self.error("E0406", span, format!("{place} is borrowed from {owner} and cannot be given to {target}"), hint)
    }

    pub(super) fn partly_owned_error(&self, slot: usize, val: &Val, span: Span) -> CompileError {
        let name = &self.slots.names[slot];
        let owner = val.tied().next().map_or(String::new(), |l| format!(" from {}", self.root_name(l.root)));
        self.error(
            "E0406",
            span,
            format!("'{name}' is owned on some paths but borrowed{owner} on others, so it cannot be given away"),
            format!("make '{name}' own its value on every path, for example with a copy"),
        )
    }

    pub(super) fn arena_store_error(&self, span: Span) -> CompileError {
        self.error(
            "E0408",
            span,
            "arena-allocated value cannot be stored in memory that outlives the `arena` block".to_string(),
            "allocate both in the same `arena`, or allocate the value outside it".to_string(),
        )
    }

    pub(super) fn arena_variable_error(&self, slot: usize, span: Span) -> CompileError {
        self.error(
            "E0408",
            span,
            format!("arena-allocated value cannot escape into outer variable '{}'", self.slots.names[slot]),
            "keep arena pointers inside the `arena` block, or allocate the value outside it".to_string(),
        )
    }

    pub(super) fn arena_return_error(&self, span: Span) -> CompileError {
        self.error(
            "E0408",
            span,
            "cannot return a value allocated inside an `arena` block".to_string(),
            "allocate the value before the `arena` block to return it".to_string(),
        )
    }

    pub(super) fn maybe_arena_error(&self, object: &TExpr) -> CompileError {
        self.error(
            "E0407",
            object.span,
            format!("cannot take a field out of {}: only some paths allocate it in an arena", self.quoted_place(object)),
            "use separate variables for the arena object and the other one".to_string(),
        )
    }

    pub(super) fn arena_take_error(&self, taker: Taker, span: Span) -> CompileError {
        let Taker::Argument(callee) = taker else { return self.arena_store_error(span) };
        self.error(
            "E0407",
            span,
            format!("cannot pass an arena-allocated value to '{callee}', which frees it"),
            "allocate the value outside the `arena` block".to_string(),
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

    pub(super) fn arena_release_error(&self, source: &TExpr, callee: &str) -> CompileError {
        let place = self.quoted_place(source);
        self.error(
            "E0407",
            source.span,
            format!("'{callee}' may free contents of {place}, which was allocated inside an `arena`"),
            "allocate the object outside the `arena` block, or change it directly inside the block".to_string(),
        )
    }

    pub(super) fn arena_free_error(&self, target: &TExpr, span: Span) -> CompileError {
        let place = self.quoted_place(target);
        self.error(
            "E0407",
            span,
            format!("cannot free {place}: it was allocated inside an `arena`"),
            "remove the `free(...)`: the arena frees everything when its block ends".to_string(),
        )
    }

    pub(super) fn free_gone_error(&self, slot: usize, gone: Gone, span: Span) -> CompileError {
        let name = &self.slots.names[slot];
        let line = gone.span.line;
        let may = if gone.always { "was" } else { "may already be" };
        if gone.freed {
            return self.error(
                "E0407",
                span,
                format!("double free of '{name}' (it {may} freed at line {line})"),
                "remove one `free(...)`: QED also frees owned values automatically".to_string(),
            );
        }
        self.error(
            "E0406",
            span,
            format!("cannot free '{name}': it {may} moved at line {line}"),
            "remove the `free(...)`: the new owner frees the value".to_string(),
        )
    }

    pub(super) fn free_dead_error(&self, slot: usize, span: Span) -> CompileError {
        let name = &self.slots.names[slot];
        self.error(
            "E0407",
            span,
            format!("double free: '{name}' points to memory that is already freed"),
            "remove this `free(...)`".to_string(),
        )
    }

    pub(super) fn free_borrowed_error(&self, target: &TExpr, val: &Val, span: Span) -> CompileError {
        let place = self.quoted_place(target);
        let Some(loan) = val.tied().next() else {
            return self.error(
                "E0407",
                span,
                format!("cannot free {place}: it may be a string literal"),
                "remove the `free(...)`".to_string(),
            );
        };
        let owner = self.root_name(loan.root);
        let hint = match loan.root {
            Root::Param(index) => {
                format!("declare the parameter as `own {}` to free it here", self.func.params[index].0)
            }
            Root::Slot(_) if loan.reach == Reach::Whole => {
                format!("free {owner} itself, or let QED free it at the end of its scope")
            }
            Root::Slot(_) => format!("let {owner} free its own contents"),
        };
        self.error("E0407", span, format!("cannot free {place}: it is borrowed from {owner}"), hint)
    }
}
