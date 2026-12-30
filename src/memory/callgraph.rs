//! The order in which functions are analyzed: callees before their callers.

use std::collections::{HashMap, HashSet};

use crate::sema::closures::is_environment;
use crate::sema::ir::{CheckedProgram, TExprKind, TFunction};
use crate::syntax::ast::Type;

use super::walk::each_expr_in;

/// The functions that get the captures of a closure, by the struct with these.
#[derive(Default)]
pub(super) struct Bodies(HashMap<String, Vec<String>>);

impl Bodies {
    pub fn new(program: &CheckedProgram) -> Self {
        let mut bodies = Self::default();
        for func in &program.functions {
            if let Some((_, _, Type::Pointer(env))) = func.params.first() {
                if let Some(key) = canonical_key(env).filter(|key| is_environment(key)) {
                    bodies.0.entry(key).or_default().push(func.key.clone());
                }
            }
        }
        bodies
    }

    pub fn of(&self, env: &str) -> &[String] {
        self.0.get(env).map_or(&[], Vec::as_slice)
    }
}

fn canonical_key(ty: &Type) -> Option<String> {
    match ty {
        Type::Struct(Some(module), name) => Some(format!("{module}::{name}")),
        _ => None,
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

    let bodies = Bodies::new(program);
    let mut calls: Vec<Vec<usize>> = Vec::with_capacity(functions.len());
    let mut indirect = Vec::new();
    let mut taken: HashSet<usize> = HashSet::new();
    let mut scan = |func: &TFunction, index: Option<usize>| {
        let mut out = Vec::new();
        let mut has_indirect = false;
        each_expr_in(&func.body, &mut |e| match &e.kind {
            TExprKind::Call { callee_key, .. } => out.extend(by_key.get(callee_key.as_str())),
            // What the closure does to a capture counts where it is made.
            TExprKind::NewStruct { struct_key, .. } => {
                out.extend(bodies.of(struct_key).iter().filter_map(|key| by_key.get(key.as_str())));
            }
            TExprKind::FuncRef { target_sym } => taken.extend(by_symbol.get(target_sym.as_str())),
            TExprKind::CallIndirect { .. } if e.taken_place().is_none() => has_indirect = true,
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
