//! Which plain fields of nodes lead only to the front: `prev`, `parent`.
//!
//! When a chain loses its rest behind some node, the nodes in front stay with
//! their plain pointers. One that leads to a node in front is still right, any
//! other may lead to a freed node. The type does not tell them apart, so this
//! pass looks at every store of the program.
//!
//! A field is a back field if none of its pointers ever leads to a node behind
//! its own one. For that, two things must hold:
//!
//! - Every store puts a pointer there that surely does not lead behind the node:
//!   `n.next.prev = n`, a pointer in a new node to one that is not behind it, or
//!   a pointer to a node that nobody owns: `list.head.prev = n`.
//! - No store of an `own` link puts a node behind one that may point at it. New
//!   nodes are fine, and so is what was behind that node before:
//!   `n.next = move at.next; at.next = n;`. A node that nobody owns may get
//!   any others if its own pointers do not lead there. After a reversal nothing
//!   is known.
//!
//! If `p.prev` is `a`, the nodes from `a` to the front do not point behind `p`
//! either. So `p.prev.next = move p.next` is fine as well.
//!
//! In a tree a node may also point at a sibling or an uncle, which is not
//! behind it and may still go first. So where nodes have several links, the
//! pointers of new nodes must lead to a node in front of their place.
//!
//! Functions are followed through their arguments and results: which argument is
//! in front of which, where the nodes of an `own` argument lead, and what the
//! result points at.
//!
//! What is not proven counts as no back field. First all fields, new nodes and
//! arguments are taken as good, then the pass repeats without those that fail.

mod aims;
mod calls;
mod facts;
mod pass;
mod store;

use std::collections::{HashMap, HashSet};

use crate::sema::closures::is_environment;
use crate::sema::ir::{CheckedProgram, TExprKind, TFunction};
use crate::syntax::ast::Type;

use super::spot::Spot;
use super::types::Types;
use super::walk::each_expr_in;
use super::writes::{place, Writes};

/// The argument of a function.
type Arg = (String, usize);

/// The functions of the program and those of the library that it calls. A `Vec`
/// has more methods than most programs use, and some move elements elsewhere.
fn running<'p>(program: &'p CheckedProgram, taken: &HashSet<String>) -> Vec<&'p TFunction> {
    let is_root = |f: &TFunction| {
        let is_closure = matches!(f.params.first(), Some((_, _, Type::Pointer(env))) if matches!(&**env, Type::Struct(_, name) if is_environment(name)));
        !f.is_library || is_closure || taken.contains(&f.key) || program.callbacks.contains_key(&f.sym_name)
    };
    let mut calls: Vec<&'p TFunction> = program.functions.iter().filter(|f| is_root(f)).chain(&program.tests).collect();
    if calls.is_empty() {
        return program.functions.iter().collect();
    }
    let by_key: HashMap<&str, &TFunction> = program.functions.iter().map(|f| (f.key.as_str(), f)).collect();
    let mut seen: HashSet<&str> = HashSet::new();
    while let Some(func) = calls.pop() {
        if !seen.insert(&func.key) {
            continue;
        }
        each_expr_in(&func.body, &mut |e| {
            if let TExprKind::Call { callee_key, .. } = &e.kind {
                calls.extend(by_key.get(callee_key.as_str()));
            }
        });
    }
    program.functions.iter().filter(|f| seen.contains(f.key.as_str())).collect()
}

/// What does not hold. It only grows.
#[derive(Debug, Default, PartialEq, Clone)]
struct Failed {
    /// Plain fields that may lead to a node behind their own one.
    fields: HashSet<(Type, usize)>,
    /// The store that did it: file and line. Not known for all of them.
    stores: HashMap<(Type, usize), (String, usize)>,
    /// Nodes that a store may have put behind one that points at them.
    types: HashSet<Type>,
    /// `own` parameters that may get something else than a new node, or one with
    /// plain pointers.
    given: HashSet<Arg>,
    aimed: HashSet<(Arg, Lead)>,
    /// Functions that may return something else than a new node.
    results: HashSet<String>,
    /// Where the nodes that a function returns lead: to which arguments.
    leads: HashSet<(Arg, usize, bool)>,
    /// Functions that let something outside point at the nodes which they only
    /// look at.
    kept: HashSet<String>,
    /// `(f, i, j)`: argument `j` of a call may be no node in front of `i`.
    apart: HashSet<(String, usize, usize)>,
}

/// A plain pointer in the nodes of an argument.
#[derive(Debug, PartialEq, Eq, Hash, Clone)]
struct Lead {
    offset: usize,
    /// It is in the first node.
    top: bool,
    /// The other argument that it leads to.
    to: Option<usize>,
}

/// The fields that may lead behind their node.
#[derive(Default)]
pub(super) struct BackFields(Failed);

impl BackFields {
    pub fn new(program: &CheckedProgram, types: &Types, writes: &Writes, taken: &HashSet<String>) -> Self {
        let has_nodes = program.struct_layouts.values().any(|layout| {
            layout.owned_fields.iter().any(|(_, ty)| matches!(ty, Type::Pointer(_)) && types.is_link(types.id(ty)))
        });
        let mut failed = Failed::default();
        if !has_nodes {
            return Self(failed);
        }
        for func in program.functions.iter().filter(|f| taken.contains(&f.key) || program.callbacks.contains_key(&f.sym_name)) {
            let args = 0..func.params.len();
            failed.given.extend(args.clone().map(|index| (func.key.clone(), index)));
            failed.kept.insert(func.key.clone());
            failed.apart.extend(args.clone().flat_map(|i| args.clone().map(move |j| (func.key.clone(), i, j))));
        }
        let running = running(program, taken);
        let known: HashMap<&str, &TFunction> = program.functions.iter().map(|f| (f.key.as_str(), f)).collect();
        loop {
            let mut next = failed.clone();
            for func in running.iter().copied().chain(&program.tests) {
                pass::check(func, (types, writes, &known), &mut next);
            }
            if next == failed {
                return Self(failed);
            }
            failed = next;
        }
    }

    /// The first store that may let this field lead behind its node.
    pub fn store(&self, object: &Type, offset: usize) -> Option<&(String, usize)> {
        self.0.stores.get(&place(object, offset))
    }

    /// Does the pointer at `spot` surely not lead behind its node?
    pub fn contains(&self, spot: &Spot, types: &Types) -> bool {
        let object = types.name(spot.ty);
        let is_field = types.pointee(&object).is_some_and(|layout| {
            layout.fields.iter().any(|(_, ty, at)| *at == spot.offset && matches!(ty, Type::Pointer(_)))
        });
        let mut turned = self.0.types.iter().map(|ty| types.id(&Type::Pointer(Box::new(ty.clone()))));
        is_field
            && types.is_link(spot.ty)
            && !self.0.fields.contains(&place(&object, spot.offset))
            && !turned.any(|ty| types.has_part(spot.ty, ty))
    }
}
