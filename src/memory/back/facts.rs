//! What is known about the variables of a function at some point: which places
//! have the same pointer, which nodes are in front of it, and which are new.

use std::collections::HashSet;

use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::state::Path;
use super::super::types::Types;
use super::super::walk::path_of;

/// Several names of one object.
pub(super) type Names = HashSet<Path>;

/// Stands for a plain field that is not known.
pub(super) const ANY: usize = usize::MAX;

/// A node that nobody owns.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct New {
    /// Where its plain pointers lead.
    pub aims: Vec<(usize, Names)>,
    /// For everything that moved behind it: the nodes that were in front of
    /// that before.
    pub rests: Vec<Names>,
    /// Others may point at it. Otherwise no pointer from outside leads to it or
    /// to a node that it owns, except for `rests`.
    pub pointed: bool,
    /// Plain fields that need a new value before anything else happens.
    pub wrong: Vec<usize>,
    /// Where plain pointers of the nodes behind it lead, if not to a node that
    /// surely owns them.
    pub inner: Vec<(usize, Names)>,
    /// It was in a chain before, so its plain pointers are those from there.
    pub old: bool,
}

impl New {
    /// Everything that its nodes point at.
    pub fn led_to(&self) -> impl Iterator<Item = &Names> {
        self.aims.iter().chain(&self.inner).map(|(_, names)| names).filter(|_| !self.old)
    }

    pub fn add_rests(&mut self, rests: Vec<Names>) {
        for rest in rests {
            if !self.rests.contains(&rest) {
                self.rests.push(rest);
            }
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Var {
    pub same: Names,
    pub front: Names,
    pub new: Option<New>,
    pub null: bool,
}

/// What an expression gives.
#[derive(Debug, Clone, Default)]
pub(super) struct Value {
    pub var: Var,
    /// The variable itself.
    pub slot: Option<usize>,
}

#[derive(Clone)]
pub(super) struct Facts<'a> {
    pub types: &'a Types<'a>,
    pub vars: Vec<Var>,
    /// False after `return`, `break` and `continue`.
    pub live: bool,
    /// Fields of the nodes in these variables that got no new value in time.
    pub late: Vec<(usize, usize)>,
    /// Something outside may point at a node that the function only looks at.
    pub kept: bool,
    /// Fields that have the same pointer: `r.at = r.root`.
    pub equal: Vec<(Path, Path)>,
}

/// What a plain field of a node leads to is not in that node.
pub(super) fn is_inside((_, fields): &Path, types: &Types) -> bool {
    fields.first().is_none_or(|(ty, at)| {
        let object = Type::Pointer(Box::new(ty.clone()));
        types.owns_field(&object, *at) || !types.is_link(types.id(&object))
    })
}

impl Facts<'_> {
    /// Does a node in another variable point into this one?
    fn is_aimed(&self, slot: usize) -> bool {
        let is_here = |names: &Names| {
            names.iter().any(|path| {
                (path.0 == slot || self.vars[path.0].same.contains(&(slot, Vec::new()))) && is_inside(path, self.types)
            }) || meet(names, &self.vars[slot].same)
        };
        let others = self.vars.iter().enumerate().filter(|(other, _)| *other != slot);
        others.filter_map(|(_, var)| var.new.as_ref()).flat_map(New::led_to).any(is_here)
    }

    /// Somebody outside points at the object with these names now.
    pub fn point(&mut self, names: &Names) {
        let mut is_new = false;
        for slot in 0..self.vars.len() {
            let is_here = names.iter().any(|path| path.0 == slot && is_inside(path, self.types)) || meet(names, &self.vars[slot].same);
            if let Some(new) = self.vars[slot].new.as_mut().filter(|_| is_here) {
                new.pointed = true;
                is_new |= !new.old;
            }
        }
        self.kept |= !is_new;
    }

    pub fn point_all(&mut self, new: &New) {
        new.led_to().cloned().collect::<Vec<_>>().iter().for_each(|names| self.point(names));
    }

    /// All known names of the object at `path`.
    pub fn names(&self, path: &Path) -> Names {
        let (slot, fields) = path;
        let twins = self.equal.iter().flat_map(|(a, b)| [(a, b), (b, a)]);
        let twins = twins.filter(|((root, front), _)| root == slot && fields.starts_with(front));
        let twins = twins.map(|((_, front), (root, other))| (*root, [other, &fields[front.len()..]].concat()));
        let mut out: Names = self.vars[*slot].same.iter().map(|(root, front)| (*root, [front, &fields[..]].concat())).collect();
        out.insert(path.clone());
        out.extend(twins);
        out
    }

    /// The nodes that surely own the object at `path`, directly or not.
    pub fn front(&self, path: &Path, types: &Types) -> Names {
        let mut out = Names::new();
        let mut left: Vec<Path> = vec![path.clone()];
        let mut seen = Names::new();
        // `n.next` and `n.next.prev.next` are the same: there are endless names.
        let longest = path.1.len() + 2;
        while let Some(at) = left.pop() {
            if at.1.len() > longest || !seen.insert(at.clone()) {
                continue;
            }
            left.extend(self.names(&at));
            let (slot, mut fields) = at;
            match fields.pop() {
                None => out.extend(self.vars[slot].front.iter().cloned()),
                Some((ty, offset)) if types.owns_field(&Type::Pointer(Box::new(ty.clone())), offset) => {
                    out.extend(self.names(&(slot, fields.clone())));
                    left.push((slot, fields));
                }
                Some(_) => {}
            }
        }
        out
    }

    pub fn forget(&mut self, is_changed: &dyn Fn(&Path) -> bool) {
        let mut lost = Vec::new();
        let led = self.vars.iter().filter_map(|var| var.new.as_ref()).flat_map(New::led_to);
        let hidden: Vec<Names> = led.filter(|names| names.iter().any(is_changed)).cloned().collect();
        hidden.iter().for_each(|names| self.point(names));
        for (slot, var) in self.vars.iter().enumerate() {
            // Its own names, like `n.next.prev`, hide nothing.
            lost.extend(var.same.iter().chain(&var.front).filter(|path| path.0 != slot && is_changed(path)).map(|(root, _)| *root));
        }
        self.vars.iter_mut().for_each(|var| var.forget(is_changed));
        self.equal.retain(|(a, b)| !is_changed(a) && !is_changed(b));
        self.not_new(lost);
    }

    /// Something else may lead into these nodes, and nobody knows it.
    fn not_new(&mut self, slots: Vec<usize>) {
        slots.into_iter().for_each(|slot| self.end(slot));
    }

    /// The variable has no node of its own any more.
    pub fn end(&mut self, slot: usize) {
        let new = self.vars[slot].new.take();
        new.iter().for_each(|new| self.point_all(new));
        self.late.extend(new.into_iter().flat_map(|new| new.wrong).map(|at| (slot, at)));
    }

    /// Something happens before the wrong fields have a new value.
    pub fn too_late(&mut self, except: Option<usize>) {
        for (slot, var) in self.vars.iter_mut().enumerate().filter(|(slot, _)| Some(*slot) != except) {
            let wrong = var.new.iter_mut().flat_map(|new| std::mem::take(&mut new.wrong));
            self.late.extend(wrong.map(|at| (slot, at)));
        }
    }

    pub fn clear(&mut self) {
        self.too_late(None);
        self.vars.iter_mut().for_each(|var| *var = Var::default());
        self.equal.clear();
        self.live = true;
    }

    /// The variable gets another value.
    pub fn forget_slot(&mut self, slot: usize) {
        self.end(slot);
        self.forget(&|(root, _)| *root == slot);
        self.vars[slot] = Var::default();
    }

    /// Nothing holds before and after the turns of a loop, except for new nodes
    /// that it does not touch.
    pub fn forget_loop(&mut self, used: &HashSet<usize>) {
        self.too_late(None);
        self.equal.clear();
        let led: Vec<New> = self.vars.iter().filter_map(|var| var.new.clone()).collect();
        led.iter().for_each(|new| self.point_all(new));
        let shared: HashSet<usize> = self.vars.iter().flat_map(|var| var.same.iter().chain(&var.front)).map(|(root, _)| *root).collect();
        for (slot, var) in self.vars.iter_mut().enumerate() {
            let new = var.new.take().filter(|new| {
                !new.pointed && !used.contains(&slot) && !shared.contains(&slot) && var.same.is_empty() && new.aims.is_empty() && new.inner.is_empty() && new.rests.is_empty()
            });
            *var = Var { new, ..Var::default() };
        }
    }

    /// What holds on both ways.
    pub fn join(&mut self, mut other: Self) {
        self.late.append(&mut other.late);
        self.kept |= other.kept;
        other.kept = self.kept;
        if !other.live || !self.live {
            if other.live {
                other.late = std::mem::take(&mut self.late);
                *self = other;
            }
            return;
        }
        self.equal.retain(|pair| other.equal.contains(pair));
        let mut lost = Vec::new();
        for slot in 0..self.vars.len() {
            if self.vars[slot].new.is_none() || other.vars[slot].new.is_none() {
                self.end(slot);
                other.end(slot);
            }
        }
        self.late.append(&mut other.late);
        self.kept |= other.kept;
        for (slot, (mine, theirs)) in self.vars.iter_mut().zip(other.vars).enumerate() {
            lost.extend(mine.same.symmetric_difference(&theirs.same).map(|(root, _)| *root).filter(|root| *root != slot));
            mine.same.retain(|path| theirs.same.contains(path));
            lost.extend(mine.front.symmetric_difference(&theirs.front).map(|(root, _)| *root));
            mine.front.retain(|path| theirs.front.contains(path));
            mine.null &= theirs.null;
            mine.new = mine.new.take().zip(theirs.new).map(|(mut a, b)| {
                b.aims.into_iter().for_each(|aim| if !a.aims.contains(&aim) { a.aims.push(aim) });
                b.inner.into_iter().for_each(|aim| if !a.inner.contains(&aim) { a.inner.push(aim) });
                a.add_rests(b.rests);
                a.pointed |= b.pointed;
                a.old |= b.old;
                a.wrong.extend(b.wrong);
                a
            });
        }
        self.not_new(lost);
    }

    /// The value of a variable or a path. `taken`: it moves away from there.
    pub fn read(&self, expr: &TExpr, taken: bool, types: &Types) -> Value {
        let Some(path) = path_of(expr) else { return Value::default() };
        let front = self.front(&path, types);
        let same = if taken { Names::new() } else { self.names(&path) };
        if !path.1.is_empty() {
            return Value { var: Var { same, front, ..Var::default() }, slot: None };
        }
        let var = &self.vars[path.0];
        let mut new = var.new.clone();
        if let Some(new) = &mut new {
            new.pointed |= self.is_aimed(path.0);
        }
        Value { var: Var { same, front, new, ..*var }, slot: Some(path.0) }
    }
}

impl Var {
    pub fn forget(&mut self, is_changed: &dyn Fn(&Path) -> bool) {
        let keep = |names: &mut Names| names.retain(|path| !is_changed(path));
        keep(&mut self.same);
        keep(&mut self.front);
        if let Some(new) = &mut self.new {
            new.aims.iter_mut().chain(&mut new.inner).for_each(|(_, names)| keep(names));
            new.rests.iter_mut().for_each(keep);
        }
    }
}

pub(super) fn meet(a: &Names, b: &Names) -> bool {
    a.iter().any(|path| b.contains(path))
}
