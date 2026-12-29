//! Whether C may take the elements of a slice at their word.
//!
//! A raw pointer may view memory as any type, so what goes through one is
//! `may_alias` in C. Slices are different: no cast makes one or changes its
//! element type, and `make` gives each its own memory. Hence an element is only
//! reached as its own type or through a raw pointer, and C may assume that a
//! write to a `float[]` leaves the rows and lengths of other slices alone.
//!
//! One hole remains. A pointer to something that holds a slice can be cast to
//! a type that holds another kind of slice in the same place. A program with
//! such a cast gets no assumptions at all.
use std::collections::{HashMap, HashSet};

use crate::prover::conversions;
use crate::sema::ir::{CheckedProgram, TFunction};
use crate::syntax::ast::Type;

/// The types of slice elements in C. `long` differs from the `long long` of
/// lengths where both have eight bytes.
const TYPED: &str = "\
#if __SIZEOF_LONG__ == 8
typedef long eint;
#else
typedef i64 eint;
#endif
typedef double edouble;
typedef void *eptr;
typedef Sl *erow;
";
const UNTYPED: &str = "typedef many eint; typedef mdouble edouble; typedef mptr eptr; typedef Sl *QANY erow;\n";

/// `functions` are those that end up in the C text.
pub(super) fn element_types<'a>(
    program: &CheckedProgram, functions: impl Iterator<Item = &'a TFunction>,
) -> &'static str {
    let mut hidden = false;
    let mut slices = Slices { program, known: HashMap::new() };
    conversions(functions, &program.func_registry, &mut |from, to| {
        let same = from == to || *from == Type::Null || matches!(to, Type::Pointer(e) if **e == *from);
        hidden = hidden || !same && (slices.behind(from) || slices.behind(to));
    });
    if hidden || calls_c_with_slices(program, &mut slices) { UNTYPED } else { TYPED }
}

/// C code could do the same as such a cast.
fn calls_c_with_slices(program: &CheckedProgram, slices: &mut Slices) -> bool {
    program.func_registry.values().filter(|f| f.is_extern).any(|f| {
        slices.behind(&f.return_type)
            || f.param_types.iter().any(|ty| match ty {
                // C may read and fill numbers. Rows are pointers to it.
                Type::Slice(elem) => slices.behind(elem),
                _ => slices.behind(ty),
            })
    })
}

struct Slices<'a> {
    program: &'a CheckedProgram,
    known: HashMap<Type, bool>,
}

impl Slices<'_> {
    /// True if a value of the type is a slice or leads to one.
    fn behind(&mut self, ty: &Type) -> bool {
        if let Some(&known) = self.known.get(ty) {
            return known;
        }
        let found = self.search(ty, &mut HashSet::new());
        self.known.insert(ty.clone(), found);
        found
    }

    fn search(&self, ty: &Type, seen: &mut HashSet<String>) -> bool {
        let key = match ty {
            Type::Slice(_) => return true,
            Type::Pointer(elem) => return self.search(elem, seen),
            Type::Fn { params, ret } => return params.iter().chain([&**ret]).any(|ty| self.search(ty, seen)),
            Type::Struct(Some(module), name) => format!("{module}::{name}"),
            // Never resolved, so nothing is known about it.
            Type::Struct(None, _) => return true,
            Type::Enum(key, _) => key.clone(),
            _ => return false,
        };
        if !seen.insert(key.clone()) {
            return false;
        }
        let Some(layout) = self.program.struct_layouts.get(&key) else {
            // An enum without payloads is a number.
            return matches!(ty, Type::Struct(..));
        };
        let payloads = layout.enum_variants.iter().filter_map(|(_, ty)| ty.as_ref());
        layout.fields.iter().map(|(_, ty, _)| ty).chain(payloads).any(|ty| self.search(ty, seen))
    }
}
