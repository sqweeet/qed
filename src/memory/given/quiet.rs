//! What calls may do. Many functions change nothing which this pass knows about:
//! they store no pointer, give nothing away and return none. A call of one
//! matters only if it may read something that was given away.

use std::collections::{HashMap, HashSet};

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::super::types::Types;
use super::super::summary::IndirectCalls;
use super::super::walk::{each_expr, each_expr_in};
use super::address;
use super::frame::State;
use super::value::Val;

/// What a call of a function may do to the objects of its caller.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Noise {
    /// Nothing, as above.
    None,
    /// It stores pointers, or returns one.
    Stores,
    /// It gives something away, or nobody knows.
    Gives,
}

/// `takes` and `freed` as in `Pass`.
pub(super) struct Program<'a> {
    pub funcs: &'a [&'a TFunction],
    pub by_key: &'a HashMap<&'a str, usize>,
    pub indirect: &'a IndirectCalls,
    pub types: &'a Types<'a>,
    pub takes: &'a HashMap<usize, bool>,
    pub freed: &'a HashSet<(usize, usize)>,
}

pub(super) fn find(program: &Program) -> Vec<Noise> {
    let mut noise = vec![Noise::None; program.funcs.len()];
    let mut calls: Vec<HashSet<usize>> = vec![HashSet::new(); noise.len()];
    for (index, func) in program.funcs.iter().enumerate() {
        let is_silent = !program.types.tracks(&func.return_type) && !stores(&func.body, program.types);
        noise[index] = if is_silent { Noise::None } else { Noise::Stores };
        let mut visit = |expr: &TExpr| {
            let more = own_noise(program, expr, &mut calls[index]);
            noise[index] = noise[index].max(more);
        };
        each_expr_in(&func.body, &mut visit);
        let contracts = func.requires.iter().chain(&func.ensures);
        contracts.for_each(|contract| each_expr(&contract.expr, &mut visit));
    }
    program.freed.iter().for_each(|(func, _)| noise[*func] = Noise::Gives);
    loop {
        let old = noise.clone();
        for (index, calls) in calls.iter().enumerate() {
            noise[index] = calls.iter().map(|callee| noise[*callee]).fold(noise[index], Noise::max);
        }
        if noise == old {
            return noise;
        }
    }
}

/// What this expression does, except for the functions of this program that it
/// calls. Those are added to `calls`.
fn own_noise(program: &Program, expr: &TExpr, calls: &mut HashSet<usize>) -> Noise {
    if program.takes.contains_key(&address(expr)) {
        return Noise::Gives;
    }
    match &expr.kind {
        // `move a.b` stores null.
        TExprKind::CallIndirect { .. } if expr.taken_place().is_some() => Noise::Stores,
        TExprKind::CallIndirect { callee, .. } => {
            calls.extend(program.indirect.targets(&callee.ty).iter().filter_map(|key| program.by_key.get(key.as_str())));
            Noise::None
        }
        TExprKind::Call { callee_key, args, .. } => match program.by_key.get(callee_key.as_str()) {
            Some(callee) => {
                calls.insert(*callee);
                Noise::None
            }
            // C code may call what it gets.
            None if args.iter().any(|arg| matches!(arg.ty, Type::Fn { .. })) => Noise::Gives,
            None => Noise::None,
        },
        _ => Noise::None,
    }
}

/// Does any of these statements store a pointer in an object?
fn stores(stmts: &[TStmt], types: &Types) -> bool {
    stmts.iter().any(|stmt| match stmt {
        TStmt::StoreField { field_ty: ty, .. } | TStmt::StoreIndex { elem_ty: ty, .. } => types.tracks(ty),
        TStmt::If { then_body, else_body, .. } => {
            stores(then_body, types) || stores(else_body.as_deref().unwrap_or_default(), types)
        }
        TStmt::For { init, step, body, .. } => {
            init.iter().chain(step).any(|part| stores(std::slice::from_ref(part), types)) || stores(body, types)
        }
        TStmt::While { body, .. } | TStmt::Arena { body, .. } | TStmt::Block(body) => stores(body, types),
        TStmt::Defer { stmt, .. } => stores(std::slice::from_ref(stmt), types),
        TStmt::StateMachine { .. } => true,
        TStmt::StoreLocal { .. }
        | TStmt::Expr(_)
        | TStmt::Prove { .. }
        | TStmt::Assert { .. }
        | TStmt::Return { .. }
        | TStmt::Break
        | TStmt::Continue
        | TStmt::ArenaDestroy { .. }
        | TStmt::DropPtr { .. }
        | TStmt::DropSlice { .. } => false,
    })
}

impl State {
    /// Can nobody who starts at these values find a field that must not be read?
    pub fn is_clean(&self, vals: &[Val]) -> bool {
        if vals.iter().flat_map(Val::ptrs).any(|ptr| ptr.dead.is_some()) {
            return false;
        }
        let mut stale = self.heap.cells.iter().filter(|(_, cell)| !cell.stale.is_empty()).peekable();
        if stale.peek().is_none() {
            return true;
        }
        let tags = vals.iter().flat_map(Val::ptrs).flat_map(|ptr| &ptr.tags).copied().collect();
        let reached = self.heap.reach(&tags, 0);
        stale.all(|((tag, _), _)| !reached.contains(tag))
    }
}
