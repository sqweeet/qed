//! Error messages about arenas and `free`.

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::TExpr;

use super::super::value::{Gone, Reach, Root, Val};
use super::take::Taker;
use super::Analyzer;

impl Analyzer<'_> {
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
