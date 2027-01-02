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
use crate::sema::border::Border;
use crate::sema::ir::{CheckedProgram, TFunction};
use crate::syntax::ast::Type;
use crate::syntax::number::Narrow;

/// The types of slice elements in C. `long` differs from the `long long` of
/// lengths where both have eight bytes.
const TYPED: &str = "\
#if __SIZEOF_LONG__ == 8
typedef long eint;
#else
typedef i64 eint;
#endif
typedef double edouble;
typedef signed char ei8;
typedef short ei16;
typedef unsigned short eu16;
typedef int ei32;
typedef unsigned eu32;
typedef float ef32;
typedef void *eptr;
typedef Sl *erow;
";
const UNTYPED: &str = "\
typedef many eint; typedef mdouble edouble; typedef mptr eptr; typedef Sl *QANY erow;
typedef mi8 ei8; typedef mi16 ei16; typedef mu16 eu16; typedef mi32 ei32; typedef mu32 eu32; typedef mf32 ef32;
";

/// `functions` are those that end up in the C text.
pub(super) fn element_types<'a>(
    program: &CheckedProgram, functions: impl Iterator<Item = &'a TFunction>,
) -> &'static str {
    let mut hidden = false;
    let mut slices = Slices { program, known: HashMap::new() };
    conversions(functions, &program.func_registry, &mut |from, to, _| {
        let same = from == to || *from == Type::Null || matches!(to, Type::Pointer(e) if **e == *from);
        hidden = hidden || !same && (slices.behind(from) || slices.behind(to));
    });
    if hidden || calls_c_with_slices(program, &mut slices) { UNTYPED } else { TYPED }
}

/// C code could do the same as such a cast.
fn calls_c_with_slices(program: &CheckedProgram, slices: &mut Slices) -> bool {
    let border = Border::of_program(program, None);
    program.func_registry.iter().filter(|(_, f)| f.is_extern).any(|(key, f)| {
        slices.behind(&f.return_type)
            || f.param_types.iter().chain(border.passed(key)).any(|ty| match ty {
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

/// The name of a slice element in C, for everything but structs. Only a bool
/// and an enum without payloads take a word although they need less.
pub(super) fn element(ty: &Type) -> &'static str {
    match ty {
        Type::U8 => "u8",
        Type::Int | Type::Bool | Type::Enum(_, _) => "eint",
        Type::Float => "edouble",
        Type::F32 => "ef32",
        Type::Narrow(n) => match n {
            Narrow::I8 => "ei8",
            Narrow::U8 => "u8",
            Narrow::I16 => "ei16",
            Narrow::U16 => "eu16",
            Narrow::I32 => "ei32",
            Narrow::U32 => "eu32",
            Narrow::U64 => "eint",
        },
        Type::Slice(_) => "erow",
        Type::Str | Type::Ptr | Type::Pointer(_) | Type::Fn { .. } | Type::Null => "eptr",
        Type::Void | Type::Struct(..) | Type::Generic(..) | Type::Closure { .. } => unreachable!("no scalar: {ty}"),
    }
}

/// The name of a value in a struct or behind a raw pointer, which any type may
/// view. A field of `u8` or `bool` takes a word.
pub(super) fn memory(ty: &Type) -> &'static str {
    match ty {
        Type::U8 => "many",
        Type::Slice(_) => "mptr",
        _ => match element(ty) {
            "u8" => "u8",
            "eint" => "many",
            "edouble" => "mdouble",
            "ef32" => "mf32",
            "ei8" => "mi8",
            "ei16" => "mi16",
            "eu16" => "mu16",
            "ei32" => "mi32",
            "eu32" => "mu32",
            _ => "mptr",
        },
    }
}
