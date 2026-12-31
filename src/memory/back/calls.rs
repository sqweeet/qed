//! What a function gets and gives back, and who points at a node afterwards.

use std::collections::HashSet;

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::super::walk::each_expr;
use super::facts::{is_inside, meet, Names, New, Value};
use super::pass::Pass;
use super::Lead;

impl Pass<'_> {
    /// What holds for the parameters in every call.
    pub(super) fn enter(&mut self) {
        let is_owned = |index: usize| self.func.param_owned.get(index) == Some(&true);
        let key = &self.func.key;
        for (index, (_, slot, ty)) in self.func.params.iter().enumerate() {
            let arg = (key.clone(), index);
            if is_owned(index) && self.holds_nodes(ty) && !self.failed.given.contains(&arg) {
                let mut new = New::default();
                for (_, lead) in self.failed.aimed.iter().filter(|(to, _)| *to == arg) {
                    let names = lead.to.map(|to| (self.func.params[to].1, Vec::new())).into_iter().collect();
                    let list = if lead.top { &mut new.aims } else { &mut new.inner };
                    list.push((lead.offset, names));
                }
                self.facts.vars[*slot].new = Some(new);
            }
            if !is_owned(index) && self.is_node(ty) {
                let others = self.func.params.iter().enumerate().filter(|(to, (_, _, ty))| *to != index && !is_owned(*to) && self.is_node(ty));
                let front = others.filter(|(to, _)| !self.failed.apart.contains(&(key.clone(), index, *to)));
                let front: Names = front.map(|(_, (_, slot, _))| (*slot, Vec::new())).collect();
                self.facts.vars[*slot].front = front;
            }
        }
    }

    /// New nodes that a call returns.
    pub(super) fn result(&self, callee: &str, args: &[TExpr]) -> New {
        let mut new = New::default();
        for ((_, index), offset, top) in self.failed.leads.iter().filter(|((key, _), ..)| key == callee) {
            let Some(value) = args.get(*index).map(|arg| self.value(arg)).filter(|value| !value.var.null) else { continue };
            let list = if *top { &mut new.aims } else { &mut new.inner };
            list.push((*offset, value.var.same));
        }
        new
    }

    /// `returns_none`: no pointer to a node can be in what the call returns.
    pub(super) fn note_args(&mut self, callee: &str, args: &[TExpr], returns_none: bool) {
        let values: Vec<Value> = args.iter().map(|arg| self.value(arg)).collect();
        let func = self.known.get(callee).copied();
        let is_owned = |index: usize| func.is_none_or(|f| f.param_owned.get(index) == Some(&true));
        let is_kept = func.is_none() || self.failed.kept.contains(callee) || !returns_none && self.failed.results.contains(callee);
        self.note_order(callee, args, &values);
        // An argument may lead into another one.
        let names: Vec<Names> = values.iter().map(|value| &value.var.same | &value.var.front).collect();
        let nodes: Vec<usize> = (0..args.len()).filter(|at| self.may_lead_to_nodes(&args[*at].ty)).collect();
        for index in nodes {
            let value = &values[index];
            let key = (callee.to_string(), index);
            if !is_owned(index) {
                if is_kept {
                    self.use_up(value);
                }
                continue;
            }
            let is_shared = |index: usize| {
                let others = names.iter().enumerate().filter(|(at, _)| *at != index);
                others.flat_map(|(_, names)| names).any(|path| Some(path.0) == value.slot && is_inside(path, self.types))
            };
            match &value.var.new {
                Some(new) if new.rests.is_empty() && !new.pointed && !is_shared(index) => {
                    let mut open = new.clone();
                    let mut note = |list: &mut Vec<(usize, Names)>, top: bool| {
                        list.retain(|(offset, aim)| {
                            let to = values.iter().enumerate().position(|(at, other)| at != index && !is_owned(at) && meet(aim, &other.var.same));
                            self.failed.aimed.insert((key.clone(), Lead { offset: *offset, top, to }));
                            to.is_none() || is_kept
                        });
                    };
                    note(&mut open.aims, true);
                    note(&mut open.inner, false);
                    self.facts.point_all(&open);
                    self.hand_over(value);
                    continue;
                }
                _ if value.var.null => {}
                _ => _ = self.failed.given.insert(key),
            }
            self.use_up(value);
        }
    }

    /// Which arguments are nodes in front of others?
    fn note_order(&mut self, callee: &str, args: &[TExpr], values: &[Value]) {
        let mut calls = false;
        args.iter().for_each(|arg| each_expr(arg, &mut |e| calls |= matches!(e.kind, TExprKind::Call { .. } | TExprKind::CallIndirect { .. })));
        let nodes: Vec<usize> = (0..args.len()).filter(|at| self.is_node(&args[*at].ty)).collect();
        for &i in &nodes {
            for &j in nodes.iter().filter(|j| **j != i) {
                let (below, front) = (&values[i].var, &values[j].var);
                let is_front = below.null || front.null || meet(&below.front, &front.same);
                if calls || !is_front {
                    self.failed.apart.insert((callee.to_string(), i, j));
                }
            }
        }
    }

    /// The value goes where others may see it.
    pub(super) fn use_up(&mut self, value: &Value) {
        match &value.var.new {
            _ if value.var.null => {}
            Some(new) if !new.old => {
                if value.slot.is_none() {
                    self.facts.point_all(new);
                }
            }
            _ => self.facts.kept = true,
        }
        for slot in self.nodes_around(value) {
            self.facts.end(slot);
        }
    }

    /// The nodes have an owner that knows where they lead.
    pub(super) fn hand_over(&mut self, value: &Value) {
        if let Some(new) = value.slot.and_then(|slot| self.facts.vars[slot].new.as_mut()) {
            new.aims.clear();
            new.inner.clear();
        }
        for slot in self.nodes_around(value) {
            self.facts.end(slot);
        }
    }

    /// The variables with the value, or with a node that owns it.
    fn nodes_around(&self, value: &Value) -> HashSet<usize> {
        value.var.same.iter().filter(|path| is_inside(path, self.types)).map(|(root, _)| *root).chain(value.slot).collect()
    }

    /// A plain field leads there now.
    pub(super) fn point_at(&mut self, value: &Value) {
        if value.var.null {
            return;
        }
        self.facts.kept |= value.var.new.as_ref().is_none_or(|new| new.old);
        for slot in self.nodes_around(value) {
            if let Some(new) = &mut self.facts.vars[slot].new {
                new.pointed = true;
            }
        }
        self.leave(value);
    }

    /// It must not go back to where it was: that may be behind the field.
    pub(super) fn leave(&mut self, value: &Value) {
        let Some(slot) = value.slot else { return };
        for var in self.facts.vars.iter_mut().filter(|var| meet(&var.same, &value.var.same)) {
            var.front.clear();
        }
        self.facts.vars[slot].front.clear();
    }

    pub(super) fn give_back(&mut self, value: &TExpr) {
        let given = self.eval(value);
        if !self.holds_nodes(&value.ty) || given.var.null {
            // A pointer of another type, or a struct with one.
            let may_lead = matches!(value.ty, Type::Pointer(_) | Type::Ptr | Type::Slice(_) | Type::Struct(..) | Type::Generic(..) | Type::Enum(..) | Type::Closure { .. });
            self.facts.kept |= may_lead && !given.var.null;
            return;
        }
        let key = &self.func.key;
        let mut leads = Vec::new();
        let params = &self.func.params;
        let mut lead = |(offset, aim): &(usize, Names), top: bool| {
            let to: Vec<usize> = (0..params.len()).filter(|at| self.steady.contains(&params[*at].1) && aim.contains(&(params[*at].1, Vec::new()))).collect();
            leads.extend(to.first().map(|at| ((key.clone(), *at), *offset, top)));
            !to.is_empty()
        };
        let is_known = given.var.new.as_ref().is_some_and(|new| {
            let all = new.aims.iter().map(|aim| lead(aim, true)).fold(true, |a, b| a && b);
            new.inner.iter().map(|aim| lead(aim, false)).fold(all, |a, b| a && b) && !new.old && !new.pointed && new.wrong.is_empty() && new.rests.is_empty()
        });
        self.failed.leads.extend(leads);
        if !is_known {
            self.failed.results.insert(self.func.key.clone());
            self.facts.kept |= given.var.new.is_none_or(|new| new.old);
        }
    }

    /// A type for which `use_up` has something to do.
    pub(super) fn may_lead_to_nodes(&self, ty: &Type) -> bool {
        self.holds_nodes(ty) || matches!(ty, Type::Pointer(_) | Type::Ptr)
    }
}
