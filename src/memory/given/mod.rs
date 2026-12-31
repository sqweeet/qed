//! Objects in plain fields that get an owner or are freed.
//!
//! The analyzer trusts the program when it frees `a.b` or gives it to an owner,
//! although `a.b` has none that it knows. After that, neither this field nor
//! any other way to the object may be read. This pass finds out what those ways
//! are: it runs the program on abstract objects, from `main`, and each call on
//! the objects of its caller. It only runs if the program does such a thing.
//!
//! - `value`: one pointer: its objects, its name, the fields that hold it
//! - `heap`: what fields lead to; `frame`: the variables of one function
//! - `parts`: the pointers in a type, and what it owns
//! - `walk`: statements; `eval`: expressions; `spot`: places that hold values
//! - `give`: an object is freed or gets an owner; `call`, `effects`: calls
//! - `steps`: loops over the elements of an array
//! - `names`: numbers for objects; `fault`: messages

mod call;
mod effects;
mod eval;
mod fault;
mod frame;
mod give;
mod heap;
mod names;
mod parts;
mod spot;
mod steps;
mod value;
mod walk;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{CheckedProgram, TExpr, TFunction};

use super::summary::IndirectCalls;
use super::types::Types;
use super::walk::each_expr_in;
use effects::Out;
use fault::Fault;
use heap::Heap;
use names::{Name, Names};
use value::{Ptr, Tag, Val};

/// An expression whose value the analyzer took on the word of the program.
#[derive(Debug, Clone)]
pub(super) struct Take {
    pub span: Span,
    /// Several expressions may have one span, as in lowered code.
    pub shape: String,
    pub freed: bool,
}

/// A function, and which of its arguments are null.
type Context = (usize, Vec<bool>);

/// A recursive function whose result is not stable yet.
struct Active {
    args: Vec<Val>,
    heap: Heap,
    out: Option<Rc<Out>>,
    changed: bool,
}

pub(super) struct Pass<'a> {
    types: &'a Types<'a>,
    indirect: &'a IndirectCalls,
    funcs: Vec<&'a TFunction>,
    by_key: HashMap<&'a str, usize>,
    by_symbol: HashMap<&'a str, usize>,
    /// Functions that call each other have the same number.
    groups: Vec<usize>,
    recursive: Vec<bool>,
    /// Addresses of expressions, and whether the value is freed.
    takes: HashMap<usize, bool>,
    names: Names,
    cache: HashMap<(usize, Vec<Val>, Heap), Option<Rc<Out>>>,
    active: HashMap<Context, Active>,
    /// Functions whose early result was used.
    consulted: BTreeSet<Context>,
    reached: HashSet<usize>,
}

fn address(expr: &TExpr) -> usize {
    std::ptr::from_ref(expr) as usize
}

/// `takes`: for every function, and then for every test.
pub(super) fn check(
    program: &CheckedProgram,
    types: &Types,
    indirect: &IndirectCalls,
    order: &[(Vec<usize>, bool)],
    takes: &[&[Take]],
) -> Result<(), CompileError> {
    let funcs: Vec<&TFunction> = program.functions.iter().chain(&program.tests).collect();
    let mut found = HashMap::new();
    let mut takers = Vec::new();
    for (index, func) in funcs.iter().enumerate() {
        if func.is_library || takes[index].is_empty() {
            continue;
        }
        takers.push(index);
        each_expr_in(&func.body, &mut |expr| {
            for take in takes[index].iter().filter(|take| take.span == expr.span) {
                if take.shape == format!("{expr:?}") {
                    *found.entry(address(expr)).or_insert(false) |= take.freed;
                }
            }
        });
    }
    if found.is_empty() {
        return Ok(());
    }
    let mut groups = vec![usize::MAX; funcs.len()];
    let mut recursive = vec![false; funcs.len()];
    for (number, (group, is_recursive)) in order.iter().enumerate() {
        for &index in group {
            groups[index] = number;
            recursive[index] = *is_recursive;
        }
    }
    let mut pass = Pass {
        types,
        indirect,
        by_key: program.functions.iter().enumerate().map(|(i, f)| (f.key.as_str(), i)).collect(),
        by_symbol: program.functions.iter().enumerate().map(|(i, f)| (f.sym_name.as_str(), i)).collect(),
        funcs,
        groups,
        recursive,
        takes: found,
        names: Names::default(),
        cache: HashMap::new(),
        active: HashMap::new(),
        consulted: BTreeSet::new(),
        reached: HashSet::new(),
    };
    let entry = (0..pass.funcs.len()).filter(|&i| pass.funcs[i].is_entry_main || pass.funcs[i].is_test);
    let starts: Vec<usize> = entry.chain(takers).collect();
    for start in starts {
        if !pass.reached.contains(&start) {
            pass.start(start).map_err(|fault| pass.report(&fault))?;
        }
    }
    Ok(())
}

impl Pass<'_> {
    /// Runs a function that nothing in this program calls.
    fn start(&mut self, func: usize) -> Result<(), Fault> {
        let mut heap = Heap::default();
        let mut args = Vec::new();
        for (index, (_, slot, ty)) in self.funcs[func].params.iter().enumerate() {
            let module = self.funcs[func].slot_names[*slot] == super::globals::PARAMETER;
            let mut val = Val::default();
            for (at, _) in parts::pointers(self.types, ty) {
                let key = self.names.get(func, Name::Param(index, at));
                // There are no outer calls yet.
                let above = BTreeSet::from([self.names.get(func, Name::Outside)]);
                let apart = above.clone();
                let mut ptr = Ptr { key, tags: [Tag::New { site: key, old: false }].into(), above, apart, ..Ptr::default() };
                if !module {
                    heap.foreign.insert(key);
                    ptr.places.insert(Heap::unknown(key));
                }
                val.add(at, &ptr);
            }
            args.push(val);
        }
        self.invoke(func, args, heap).map(|_| ())
    }
}
