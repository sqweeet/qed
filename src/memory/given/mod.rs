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
//! - `facts`: what single fields surely hold
//! - `guards`: fields that hold an object only while some variable is null
//! - `quiet`: calls that do not matter; `part`: what the others can see
//! - `steps`: loops over the elements of an array
//! - `names`: numbers for objects; `fault`: messages

mod call;
mod effects;
mod eval;
mod facts;
mod fault;
mod frame;
mod give;
mod guards;
mod heap;
mod names;
mod part;
mod parts;
mod quiet;
mod spot;
mod steps;
mod value;
mod walk;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{CheckedProgram, TExpr, TFunction};
use crate::syntax::ast::Type;

use super::summary::IndirectCalls;
use super::types::Types;
use super::walk::each_expr_in;
use effects::Out;
use fault::Fault;
use heap::Heap;
use names::{Name, Names};
use quiet::Noise;
use value::{Ptr, Tag, Val};

/// An expression whose value the analyzer took on the word of the program.
#[derive(Debug, Clone)]
pub(super) struct Take {
    pub span: Span,
    /// Several expressions may have one span, as in lowered code.
    pub shape: String,
    pub freed: bool,
}

/// What the analyzer knows about one function.
#[derive(Debug, Default)]
pub(super) struct Handover {
    /// Values without a known owner that were freed or got one.
    pub takes: Vec<Take>,
    /// Variables that end, and whether each end frees what they hold.
    pub freed: BTreeMap<usize, bool>,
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
    quiet: Vec<Noise>,
    /// Addresses of expressions, and whether the value is freed.
    takes: HashMap<usize, bool>,
    /// Parameters that each call frees, by function and variable.
    freed: HashSet<(usize, usize)>,
    names: Names,
    cache: HashMap<(usize, Vec<Val>, Heap), Option<Rc<Out>>>,
    active: HashMap<Context, Active>,
    /// Functions whose early result was used.
    consulted: BTreeSet<Context>,
    reached: HashSet<usize>,
    /// Only mistakes that are certain count.
    lenient: bool,
}

fn address(expr: &TExpr) -> usize {
    std::ptr::from_ref(expr) as usize
}

/// `given`: for every function, and then for every test.
pub(super) fn check(
    program: &CheckedProgram,
    types: &Types,
    indirect: &IndirectCalls,
    order: &[(Vec<usize>, bool)],
    given: &[&Handover],
) -> Result<(), CompileError> {
    let funcs: Vec<&TFunction> = program.functions.iter().chain(&program.tests).collect();
    let mut found = HashMap::new();
    let mut takers = Vec::new();
    for (index, func) in funcs.iter().enumerate() {
        if func.is_library || given[index].takes.is_empty() {
            continue;
        }
        takers.push(index);
        each_expr_in(&func.body, &mut |expr| {
            for take in given[index].takes.iter().filter(|take| take.span == expr.span) {
                if take.shape == format!("{expr:?}") {
                    *found.entry(address(expr)).or_insert(false) |= take.freed;
                }
            }
        });
    }
    if found.is_empty() {
        return Ok(());
    }
    let mut freed = HashSet::new();
    for (index, func) in funcs.iter().enumerate() {
        let params = func.params.iter().filter(|(_, slot, ty)| {
            matches!(ty, Type::Pointer(_)) && given[index].freed.get(slot) == Some(&true)
        });
        freed.extend(params.map(|(_, slot, _)| (index, *slot)));
    }
    let mut groups = vec![usize::MAX; funcs.len()];
    let mut recursive = vec![false; funcs.len()];
    for (number, (group, is_recursive)) in order.iter().enumerate() {
        for &index in group {
            groups[index] = number;
            recursive[index] = *is_recursive;
        }
    }
    let by_key = program.functions.iter().enumerate().map(|(i, f)| (f.key.as_str(), i)).collect();
    let quiet = quiet::find(&quiet::Program { funcs: &funcs, by_key: &by_key, indirect, types, takes: &found, freed: &freed });
    let mut pass = Pass {
        types,
        indirect,
        quiet,
        by_key,
        by_symbol: program.functions.iter().enumerate().map(|(i, f)| (f.sym_name.as_str(), i)).collect(),
        funcs,
        groups,
        recursive,
        takes: found,
        freed,
        names: Names::default(),
        cache: HashMap::new(),
        active: HashMap::new(),
        consulted: BTreeSet::new(),
        reached: HashSet::new(),
        lenient: false,
    };
    let entry = (0..pass.funcs.len()).filter(|&i| pass.funcs[i].is_entry_main || pass.funcs[i].is_test);
    // C code may call a function whose address it gets.
    let is_taken = |func: &usize| pass.quiet[*func] != Noise::None && indirect.is_target(&pass.funcs[*func].key);
    let taken: Vec<usize> = (0..pass.funcs.len()).filter(is_taken).collect();
    let starts: Vec<(usize, bool)> = entry.chain(taken).map(|func| (func, false)).collect();
    // Nothing calls the others. What they get is not known, but it does no harm.
    for (start, lenient) in starts.into_iter().chain(takers.into_iter().map(|func| (func, true))) {
        if !pass.reached.contains(&start) {
            pass.lenient = lenient;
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
