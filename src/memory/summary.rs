//! What a call does to its arguments, and the analysis order that makes every
//! callee known before its callers.

use std::collections::{HashMap, HashSet};

use crate::sema::ir::{CheckedProgram, TExprKind, TFunction};
use crate::syntax::ast::Type;

use super::types::TyId;
use super::value::{Held, Loan, Owns, Val};
use super::walk::each_expr_in;

/// Effects on one parameter.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct ParamEffect {
    /// The callee frees the argument or gives it to a new owner.
    pub consumes: bool,
    /// Types of owned contents that may be released.
    pub releases: Vec<TyId>,
    /// The same for objects reached through plain pointers stored in it.
    pub releases_via: Vec<TyId>,
    /// Pointers of these types were read from plain fields and given to an
    /// owner or freed. That is wrong if the caller knows who owns them.
    pub takes_via: Vec<TyId>,
    /// Element buffers of containers that were changed. Loops over them must
    /// not go on, even when nothing was released.
    pub changes: Vec<TyId>,
    /// The pointer may be kept somewhere the analysis cannot follow.
    pub escapes: bool,
    /// Stored as an element of a plain slice or buffer. As with a direct
    /// `items[i] = x`, an owned argument moves there and nobody frees it.
    pub leaks: bool,
    /// Borrowed strings are stored through this `*str`. The strings of a
    /// `str[]` must not be replaced that way.
    pub fills: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct Summary {
    pub params: Vec<ParamEffect>,
    /// The returned value. Its loans refer to parameters only.
    pub result: Val,
    /// `(into, loan)`: the object of parameter `into` keeps this borrow.
    pub stores: Vec<(usize, Held)>,
}

impl Summary {
    /// The starting point for recursive functions: no effects, no result.
    pub fn bottom(func: &TFunction) -> Self {
        let params = (0..func.params.len())
            .map(|i| ParamEffect {
                consumes: func.param_owned.get(i).copied().unwrap_or(false),
                ..Default::default()
            })
            .collect();
        Self { params, result: Val::none(), stores: Vec::new() }
    }

    pub fn merge(&mut self, other: &Summary) {
        if self.params.len() < other.params.len() {
            self.params.resize(other.params.len(), ParamEffect::default());
        }
        for (mine, theirs) in self.params.iter_mut().zip(&other.params) {
            mine.consumes |= theirs.consumes;
            mine.escapes |= theirs.escapes;
            mine.leaks |= theirs.leaks;
            mine.fills |= theirs.fills;
            add_types(&mut mine.releases, &theirs.releases);
            add_types(&mut mine.releases_via, &theirs.releases_via);
            add_types(&mut mine.changes, &theirs.changes);
            add_types(&mut mine.takes_via, &theirs.takes_via);
        }
        self.result = join_results(&self.result, &other.result);
        for store in &other.stores {
            if !self.stores.contains(store) {
                self.stores.push(store.clone());
            }
        }
    }
}

/// Adds sorted types to a sorted set. Returns true if it grew.
pub(super) fn add_types(set: &mut Vec<TyId>, more: &[TyId]) {
    for ty in more {
        if let Err(at) = set.binary_search(ty) {
            set.insert(at, *ty);
        }
    }
}

/// The value of a call that returns `a` on some paths and `b` on others.
/// An owned pointer mixed with one of unknown origin cannot be freed.
pub(super) fn join_results(a: &Val, b: &Val) -> Val {
    let mut out = a.join(b);
    if out.owns == Owns::Maybe {
        out.owns = Owns::No;
        out.raw = true;
    }
    out
}

/// Does the loan in a summary refer to parameter `index`?
pub(super) fn param_of(loan: &Loan) -> Option<usize> {
    match loan.root {
        super::value::Root::Param(index) => Some(index),
        super::value::Root::Slot(_) => None,
    }
}

/// Functions grouped so that every group only calls earlier groups or itself.
/// The flag tells whether a group is recursive.
pub(super) fn call_order(program: &CheckedProgram) -> (Vec<(Vec<usize>, bool)>, HashSet<String>) {
    let functions = &program.functions;
    let by_key: HashMap<&str, usize> =
        functions.iter().enumerate().map(|(i, f)| (f.key.as_str(), i)).collect();
    let by_symbol: HashMap<&str, usize> =
        functions.iter().enumerate().map(|(i, f)| (f.sym_name.as_str(), i)).collect();

    let mut calls: Vec<Vec<usize>> = Vec::with_capacity(functions.len());
    let mut indirect = Vec::new();
    let mut taken: HashSet<usize> = HashSet::new();
    let mut scan = |func: &TFunction, index: Option<usize>| {
        let mut out = Vec::new();
        let mut has_indirect = false;
        each_expr_in(&func.body, &mut |e| match &e.kind {
            TExprKind::Call { callee_key, .. } => out.extend(by_key.get(callee_key.as_str())),
            TExprKind::FuncRef { target_sym } => taken.extend(by_symbol.get(target_sym.as_str())),
            TExprKind::CallIndirect { .. } if e.taken_field().is_none() => has_indirect = true,
            _ => {}
        });
        out.sort_unstable();
        out.dedup();
        if let (Some(index), true) = (index, has_indirect) {
            indirect.push(index);
        }
        out
    };
    for (i, func) in functions.iter().enumerate() {
        calls.push(scan(func, Some(i)));
    }
    for test in &program.tests {
        scan(test, None);
    }
    for caller in indirect {
        calls[caller].extend(&taken);
        calls[caller].sort_unstable();
        calls[caller].dedup();
    }
    let taken = taken.into_iter().map(|i| functions[i].key.clone()).collect();
    (components(&calls), taken)
}

/// Tarjan's algorithm with an explicit stack. Components come out callees first.
fn components(calls: &[Vec<usize>]) -> Vec<(Vec<usize>, bool)> {
    const UNSEEN: usize = usize::MAX;
    let mut order = vec![UNSEEN; calls.len()];
    let mut low = vec![0; calls.len()];
    let mut on_stack = vec![false; calls.len()];
    let mut stack = Vec::new();
    let mut out = Vec::new();
    let mut next = 0;
    for start in 0..calls.len() {
        if order[start] != UNSEEN {
            continue;
        }
        let mut work = vec![(start, 0)];
        while let Some((node, edge)) = work.pop() {
            if edge == 0 {
                order[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            } else {
                low[node] = low[node].min(low[calls[node][edge - 1]]);
            }
            let unseen = (edge..calls[node].len()).find(|&e| {
                let callee = calls[node][e];
                if order[callee] != UNSEEN && on_stack[callee] {
                    low[node] = low[node].min(order[callee]);
                }
                order[callee] == UNSEEN
            });
            if let Some(e) = unseen {
                work.push((node, e + 1));
                work.push((calls[node][e], 0));
                continue;
            }
            if low[node] == order[node] {
                let at = stack.iter().rposition(|&n| n == node).unwrap_or(0);
                let mut group = stack.split_off(at);
                group.iter().for_each(|&n| on_stack[n] = false);
                group.sort_unstable();
                let recursive = group.len() > 1 || calls[node].contains(&node);
                out.push((group, recursive));
            }
        }
    }
    out
}

/// Summaries for calls through a function value. Every function whose address
/// is taken is known, so the join over one signature covers all targets.
#[derive(Default)]
pub(super) struct IndirectCalls {
    targets: HashMap<Type, Vec<String>>,
}

impl IndirectCalls {
    pub fn new(program: &CheckedProgram, taken: &HashSet<String>) -> Self {
        let mut targets: HashMap<Type, Vec<String>> = HashMap::new();
        for func in program.functions.iter().filter(|f| taken.contains(&f.key)) {
            let ty = Type::Fn {
                params: func.params.iter().map(|(_, _, t)| t.clone()).collect(),
                ret: Box::new(func.return_type.clone()),
            };
            targets.entry(ty).or_default().push(func.key.clone());
        }
        Self { targets }
    }

    /// Functions that return a borrowed string while another function of the
    /// same signature returns a new one.
    pub fn str_disagreements(&self, summaries: &HashMap<String, Summary>) -> HashSet<String> {
        let mut out = HashSet::new();
        for (ty, keys) in &self.targets {
            if !matches!(ty, Type::Fn { ret, .. } if **ret == Type::Str) {
                continue;
            }
            let owned = |key: &&String| summaries.get(*key).is_some_and(|s| s.result.owns == Owns::Yes);
            if keys.iter().any(|k| owned(&k)) {
                out.extend(keys.iter().filter(|k| !owned(k)).cloned());
            }
        }
        out
    }

    pub fn targets(&self, ty: &Type) -> &[String] {
        self.targets.get(ty).map(Vec::as_slice).unwrap_or_default()
    }
}
