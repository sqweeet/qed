//! What the analysis knows of a value: may it lead to memory that existed
//! before the contract, and what may it run?
use std::collections::{BTreeSet, HashMap};

use crate::sema::ir::StructLayout;
use crate::syntax::ast::Type;

/// A set with an upper end. `None` is every value.
pub(super) type Any<T> = Option<BTreeSet<T>>;

/// What an untyped `ptr` points to.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Origin {
    Nothing,
    /// Bytes and numbers, which lead nowhere.
    Flat,
    Of(Type),
    Unknown,
}

/// The least value, `Val::default()`, leads nowhere: a number, `null` or fresh
/// memory. Joining only ever adds possibilities.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Val {
    /// It may lead to memory that the contract did not create.
    pub outer: bool,
    /// The functions a function value may be.
    pub functions: Any<String>,
    /// The variants a value of an enum may be.
    pub tags: Any<i64>,
    pub origin: Origin,
}

impl Default for Val {
    fn default() -> Self {
        Self { outer: false, functions: Some(BTreeSet::new()), tags: Some(BTreeSet::new()), origin: Origin::Nothing }
    }
}

impl Val {
    pub fn top() -> Self {
        Self { outer: true, functions: None, tags: None, origin: Origin::Unknown }
    }

    pub fn function(sym: &str) -> Self {
        Self { functions: Some(BTreeSet::from([sym.to_string()])), ..Self::default() }
    }

    pub fn tagged(tag: i64) -> Self {
        Self { tags: Some(BTreeSet::from([tag])), ..Self::default() }
    }

    /// True if `other` added something.
    pub fn join(&mut self, other: &Val) -> bool {
        let before = self.clone();
        self.outer |= other.outer;
        join_set(&mut self.functions, &other.functions);
        join_set(&mut self.tags, &other.tags);
        if self.origin != other.origin && other.origin != Origin::Nothing {
            self.origin = if self.origin == Origin::Nothing { other.origin.clone() } else { Origin::Unknown };
        }
        *self != before
    }
}

fn join_set<T: Ord + Clone>(to: &mut Any<T>, from: &Any<T>) {
    match (to.as_mut(), from) {
        (Some(set), Some(more)) => set.extend(more.iter().cloned()),
        _ => *to = None,
    }
}

type Layouts = HashMap<String, StructLayout>;

/// The key of the fields of a struct or an enum, stored by value or behind a
/// pointer.
pub(super) fn container(ty: &Type) -> Option<String> {
    match ty {
        Type::Pointer(inner) if !matches!(**inner, Type::Pointer(_)) => container(inner),
        Type::Struct(Some(module), name) => Some(format!("{module}::{name}")),
        Type::Enum(key, _) => Some(key.clone()),
        _ => None,
    }
}

/// Can a value of this type lead to memory or to a function?
pub(super) fn leads_somewhere(ty: &Type, layouts: &Layouts) -> bool {
    match ty {
        Type::Str | Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Fn { .. } | Type::Closure { .. } => true,
        Type::Struct(..) | Type::Enum(..) => match container(ty).and_then(|key| layouts.get(&key)) {
            Some(l) if l.is_data_enum => true,
            Some(l) => l.fields.iter().any(|(_, ty, _)| leads_somewhere(ty, layouts)),
            None => matches!(ty, Type::Struct(..)),
        },
        Type::Generic(..) => true,
        _ => false,
    }
}

/// Does a place that owns a value of this type give it away or free it? A
/// string is copied there instead, unless the place already owns it.
pub(super) fn can_be_given(ty: &Type, layouts: &Layouts) -> bool {
    match ty {
        Type::Pointer(_) | Type::Slice(_) => true,
        Type::Struct(..) | Type::Enum(..) => {
            container(ty).and_then(|key| layouts.get(&key)).is_some_and(|l| !l.is_copyable)
        }
        _ => false,
    }
}

/// What a cast from `ty` to `ptr` points to.
pub(super) fn origin_of(ty: &Type, layouts: &Layouts) -> Origin {
    match ty {
        Type::Str => Origin::Flat,
        Type::Pointer(inner) | Type::Slice(inner) if leads_somewhere(inner, layouts) => Origin::Of((**inner).clone()),
        Type::Pointer(_) | Type::Slice(_) => Origin::Flat,
        _ => Origin::Unknown,
    }
}
