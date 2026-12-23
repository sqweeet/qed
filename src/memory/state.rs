use std::collections::HashMap;

use crate::diagnostics::Span;
use crate::sema::ir::{StructLayout, TStmt};
use crate::syntax::ast::Type;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum DropKind {
    Ptr { zero_bytes: Option<usize> },
    Slice { elem_size: usize },
    Struct { key: String, size_bytes: usize },
    DataEnum { key: String, size_bytes: usize },
}

pub(super) fn type_has_drop(ty: &Type, layouts: &HashMap<String, StructLayout>) -> bool {
    match ty {
        Type::Slice(_) | Type::Str | Type::Pointer(_) => true,
        Type::Enum(key, _) => layouts
            .get(key)
            .map(|l| {
                l.is_data_enum
                    && l.enum_variants
                        .iter()
                        .any(|(_, p)| p.as_ref().map(|t| type_has_drop(t, layouts)).unwrap_or(false))
            })
            .unwrap_or(false),
        _ => false,
    }
}

impl DropKind {
    pub fn from_type(ty: &Type, layouts: &HashMap<String, StructLayout>) -> Option<Self> {
        match ty {
            Type::Slice(inner) => Some(DropKind::Slice {
                elem_size: inner.size_bytes_with(layouts),
            }),
            Type::Str => Some(DropKind::Ptr { zero_bytes: None }),
            Type::Pointer(inner) => match inner.as_ref() {
                Type::Struct(Some(m), sname) => {
                    let key = format!("{}::{}", m, sname);
                    if let Some(layout) = layouts.get(&key) {
                        Some(DropKind::Struct {
                            key,
                            size_bytes: layout.size_bytes,
                        })
                    } else {
                        Some(DropKind::Ptr { zero_bytes: None })
                    }
                }
                _ => Some(DropKind::Ptr { zero_bytes: None }),
            },
            Type::Enum(key, _) => layouts.get(key).and_then(|l| {
                if l.is_data_enum
                    && l.enum_variants.iter().any(|(_, p)| {
                        p.as_ref()
                            .map(|t| type_has_drop(t, layouts))
                            .unwrap_or(false)
                    })
                {
                    Some(DropKind::DataEnum {
                        key: key.clone(),
                        size_bytes: l.size_bytes,
                    })
                } else {
                    None
                }
            }),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SlotState {
    /// Primitives, strings, borrowed parameters, or unowned raw pointer casts
    Unowned,
    /// Unconditionally owns a heap allocation that must be dropped at scope exit
    Owned { drop: DropKind },
    /// Conditionally owns a heap allocation (e.g. freed/moved on one branch; nulled there)
    MaybeOwned { drop: DropKind },
    /// Points into memory allocated by an active `arena` at `scope_depth` (cannot escape or be freed)
    Arena { scope_depth: usize },
    /// Borrowed alias of a local `Owned` variable (cannot be manually freed!)
    BorrowedFrom { owner: usize },
    /// Element/handle borrowed from an owning container (invalidated on mutation/move)
    BorrowedElem { owner: usize },
    /// Ownership was transferred via `move`, `return`, `own` call, or struct initialization
    Moved { span: Span },
    /// Explicitly released via `free(x)`
    Freed { span: Span },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ExprOrigin {
    Unowned,
    Owned(DropKind),
    BorrowedFrom(usize),
    BorrowedElem(usize),
    Arena(usize),
}

#[derive(Debug, Clone)]
pub(super) enum ScopeCleanup {
    DropSlot(usize),
    DeferStmt(TStmt),
    DestroyArena(usize),
}

#[derive(Debug, Clone)]
pub(super) struct ScopeFrame {
    pub cleanups: Vec<ScopeCleanup>,
    pub is_loop_body: bool,
    pub arena_slot: Option<usize>,
}

impl ScopeFrame {
    pub fn new(is_loop_body: bool, arena_slot: Option<usize>) -> Self {
        Self {
            cleanups: Vec::new(),
            is_loop_body,
            arena_slot,
        }
    }
}

/// Lattice join after an `if` / `else` branch merge.
pub(super) fn merge_slot_states(a: &SlotState, b: &SlotState) -> SlotState {
    if a == b {
        return a.clone();
    }
    match (a, b) {
        (SlotState::Owned { drop }, SlotState::MaybeOwned { .. })
        | (SlotState::MaybeOwned { drop }, SlotState::Owned { .. })
        | (SlotState::Owned { drop }, SlotState::Freed { .. })
        | (SlotState::Freed { .. }, SlotState::Owned { drop })
        | (SlotState::Owned { drop }, SlotState::Moved { .. })
        | (SlotState::Moved { .. }, SlotState::Owned { drop })
        | (SlotState::Owned { drop }, SlotState::Unowned)
        | (SlotState::Unowned, SlotState::Owned { drop })
        | (SlotState::MaybeOwned { drop }, SlotState::Freed { .. })
        | (SlotState::Freed { .. }, SlotState::MaybeOwned { drop })
        | (SlotState::MaybeOwned { drop }, SlotState::Moved { .. })
        | (SlotState::Moved { .. }, SlotState::MaybeOwned { drop })
        | (SlotState::MaybeOwned { drop }, SlotState::Unowned)
        | (SlotState::Unowned, SlotState::MaybeOwned { drop }) => {
            SlotState::MaybeOwned { drop: drop.clone() }
        }
        (SlotState::Arena { scope_depth: d1 }, SlotState::Arena { scope_depth: d2 }) => {
            SlotState::Arena {
                scope_depth: (*d1).max(*d2),
            }
        }
        (SlotState::Arena { scope_depth }, _) | (_, SlotState::Arena { scope_depth }) => {
            SlotState::Arena {
                scope_depth: *scope_depth,
            }
        }
        (SlotState::Freed { span }, _) | (_, SlotState::Freed { span }) => {
            SlotState::Freed { span: *span }
        }
        (SlotState::Moved { span }, _) | (_, SlotState::Moved { span }) => {
            SlotState::Moved { span: *span }
        }
        (SlotState::BorrowedFrom { owner }, _) | (_, SlotState::BorrowedFrom { owner }) => {
            SlotState::BorrowedFrom { owner: *owner }
        }
        (SlotState::BorrowedElem { owner: o1 }, SlotState::BorrowedElem { owner: o2 }) if o1 == o2 => {
            SlotState::BorrowedElem { owner: *o1 }
        }
        (SlotState::BorrowedElem { .. }, _) | (_, SlotState::BorrowedElem { .. }) => {
            SlotState::Freed { span: Span::dummy() }
        }
        _ => SlotState::Unowned,
    }
}
