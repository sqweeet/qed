//! Plain pointers that are freed or get an owner. Nobody checks that no other
//! pointer to the object is used afterwards, so the report counts the places.

use crate::sema::ir::TExpr;

use super::super::value::{Owns, Val};
use super::super::UncheckedFree;
use super::Analyzer;

impl Analyzer<'_> {
    /// `source` has the value `val`. The functions of the standard library free
    /// only buffers that their C code has just returned to them.
    pub(super) fn note_unchecked(&mut self, val: &Val, source: &TExpr, freed: bool) {
        if val.owns == Owns::Yes || !val.may_be_foreign() || self.func.is_library {
            return;
        }
        let span = source.span;
        self.unchecked.insert(UncheckedFree {
            file: self.func.file.clone(),
            line: span.line,
            start: span.start,
            pointer: self.place_name(source),
            function: self.func.name.clone(),
            freed,
        });
    }
}
