//! Numbers for objects and for the places that create them. They depend only on
//! the place in the program, so the state of a loop becomes stable.

use std::collections::{BTreeSet, HashMap};

use super::value::Key;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Name {
    /// The object that a variable leads to, or a part of its value.
    Slot(usize, usize),
    /// The object that a parameter leads to when the function starts.
    Param(usize, usize),
    /// Some object of an outer call of a recursive function. This is no name for
    /// a single one.
    Outside,
    /// All objects that existed when the function started. This is no name for a
    /// single one either.
    Before,
    /// All that an argument is known not to lead to, or (true) not to be, and that
    /// a callee does not need by name.
    Rest(usize, usize, bool),
    /// What an expression, given by its address, leads to.
    Expr(usize, usize),
    /// Objects that a call created: the call, and their name in the callee.
    Inside(usize, u32),
}

/// Zero is no name.
#[derive(Default)]
pub(super) struct Names {
    ids: HashMap<(usize, Name), u32>,
    all: Vec<(usize, Name)>,
}

impl Names {
    pub fn get(&mut self, func: usize, name: Name) -> Key {
        *self.ids.entry((func, name)).or_insert_with(|| {
            self.all.push((func, name));
            self.all.len() as u32
        })
    }

    /// Did the caller bring this object?
    pub fn is_param(&self, key: Key, func: usize) -> bool {
        key != 0 && matches!(self.all[key as usize - 1], (of, Name::Param(..) | Name::Outside | Name::Before | Name::Rest(..)) if of == func)
    }

    /// The function that the name belongs to.
    pub fn func(&self, key: Key) -> usize {
        self.all[key as usize - 1].0
    }

    pub fn is_of(&self, key: Key, func: usize) -> bool {
        key != 0 && self.all[key as usize - 1].0 == func
    }
}

/// How names change when the program enters a function or leaves it.
pub(super) struct Renames<'a> {
    pub one: &'a dyn Fn(Key) -> Key,
    /// For the name of an object with a field, and that field: all that it
    /// may be.
    pub each: &'a dyn Fn(Key, usize) -> Vec<Key>,
    /// For the names of objects that something is not.
    pub all: &'a dyn Fn(&BTreeSet<Key>) -> BTreeSet<Key>,
}
