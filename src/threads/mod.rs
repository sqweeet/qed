//! What makes `std/thread` safe, checked before anything is proven.
//!
//! - `crossing`: only values that nobody else can reach go to another thread (`E0420`)
//! - `variables`: a thread stays away from the variables of a module (`E0421`)
//! - `sharing`: the body of a parallel loop only reads what it shares (`E0422`)
//! - `failures`: what `attempt` runs can be given up at any point (`E0423`)
//! - `handles`: nobody builds a handle by hand or looks inside of one (`E0420`), also for `std/tcp`
//! - `closures`: which functions run for a function value or a closure
//! - `borrowed`: which values of a function lead to what it borrowed
//!
//! Nothing here runs for a program without the modules.

mod borrowed;
mod closures;
mod crossing;
mod failures;
mod handles;
mod sharing;
mod variables;

use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::prover::walk::{each_expr, each_stmt, own_exprs};
use crate::sema::border::foreign_values;
use crate::sema::global_use::thread_module;
use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction};
use crate::syntax::ast::Type;

pub fn check(program: &CheckedProgram) -> Result<(), CompileError> {
    handles::check(program)?;
    // Connections and what is parked with them come back in another thread.
    if let Some(home) = waiter_module(program) {
        let mut calls = Threads::of(program, home);
        // The other functions of the module take nothing that another thread gets.
        calls.entries.retain(|entry| entry.key.contains("Waiter"));
        crossing::check(&calls)?;
    }
    let Some(threads) = Threads::new(program) else { return Ok(()) };
    crossing::check(&threads)?;
    failures::check(&threads)?;
    variables::check(&threads)?;
    sharing::check(&threads)
}

/// A call of the program into `std/thread`, or into `std/tcp` for a waiter.
struct Entry<'a> {
    func: &'a TFunction,
    /// `spawn`, `Channel.send`
    name: String,
    key: &'a str,
    args: &'a [TExpr],
    span: Span,
}

struct Threads<'a> {
    program: &'a CheckedProgram,
    /// The module that is called: `m3`.
    home: &'a str,
    functions: HashMap<&'a str, &'a TFunction>,
    /// Functions used as values, by type.
    taken: HashMap<Type, Vec<&'a TFunction>>,
    /// A value of these types may be a C function.
    foreign: HashSet<Type>,
    by_symbol: HashMap<&'a str, &'a TFunction>,
    entries: Vec<Entry<'a>>,
}

fn module(key: &str) -> &str {
    key.split("::").next().unwrap_or("")
}

fn type_of(func: &TFunction) -> Type {
    let params = func.params.iter().map(|(_, _, ty)| ty.clone()).collect();
    Type::Fn { params, ret: Box::new(func.return_type.clone()) }
}

/// Every expression that runs, with the place of its statement.
fn exprs_of<'a>(func: &'a TFunction, f: &mut dyn FnMut(&'a TExpr)) {
    each_stmt(&func.body, &mut |stmt| own_exprs(stmt, &mut |e| each_expr(e, f)));
}

impl<'a> Threads<'a> {
    fn new(program: &'a CheckedProgram) -> Option<Self> {
        Some(Self::of(program, thread_module(program)?))
    }

    fn of(program: &'a CheckedProgram, home: &'a str) -> Self {
        let mut out = Self {
            program,
            home,
            functions: program.functions.iter().map(|f| (f.key.as_str(), f)).collect(),
            taken: HashMap::new(),
            foreign: foreign_values(program),
            by_symbol: program.functions.iter().map(|f| (f.sym_name.as_str(), f)).collect(),
            entries: Vec::new(),
        };
        let mut seen = HashSet::new();
        for func in program.functions.iter().chain(&program.tests) {
            let outside = module(&func.key) != home;
            exprs_of(func, &mut |e| match &e.kind {
                TExprKind::FuncRef { target_sym } => {
                    if let Some(target) = out.by_symbol.get(target_sym.as_str()).filter(|f| seen.insert(&f.key)) {
                        out.taken.entry(type_of(target)).or_default().push(target);
                    }
                }
                TExprKind::Call { callee_key, args, .. } if outside && module(callee_key) == home => {
                    let shown = program.func_registry.get(callee_key).map_or("", |f| f.display_name.as_str());
                    out.entries.push(Entry { func, name: plain_name(shown), key: callee_key, args, span: e.span });
                }
                _ => {}
            });
        }
        out
    }

    /// The functions that a call through a value of this type may reach.
    fn targets(&self, ty: &Type) -> &[&'a TFunction] {
        self.taken.get(ty).map(Vec::as_slice).unwrap_or_default()
    }
}

/// The module `std/tcp`, if the program uses a waiter.
fn waiter_module(program: &CheckedProgram) -> Option<&str> {
    let mut handles = program.struct_layouts.iter().filter(|(_, layout)| layout.release.is_some());
    handles.find_map(|(key, _)| key.split_once("::").filter(|(_, name)| name.starts_with("Waiter")).map(|(home, _)| home))
}

fn error(func: &TFunction, code: &'static str, span: Span, message: String, hint: &str) -> CompileError {
    CompileError::with_span(code, &func.file, &func.source, span, message).with_hint(hint)
}

/// `thread.Channel<Vec<int>>.send` as the programmer wrote it: `Channel.send`.
fn plain_name(shown: &str) -> String {
    let mut depth = 0;
    let mut out = String::new();
    // The arrow of a function type closes nothing.
    for c in shown.replace("->", "").chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            c if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out.strip_prefix("thread.").or_else(|| out.strip_prefix("tcp.")).map(str::to_string).unwrap_or(out)
}
