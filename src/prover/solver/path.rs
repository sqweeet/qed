//! Path assumptions and the independent groups they fall into.
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::prover::linear::Form;

/// One assumption of a path. States are cloned at every branch, so the formula
/// is shared, and its identity is a cache key for the queries it takes part in.
#[derive(Debug, Clone)]
pub struct Cond(Rc<CondData>);

#[derive(Debug)]
struct CondData {
    form: Form,
    vars: Vec<usize>,
}

impl PartialEq for Cond {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Cond {}

impl Hash for Cond {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(Rc::as_ptr(&self.0) as usize);
    }
}

impl Cond {
    pub fn new(form: Form) -> Self {
        let vars = form_vars(&form);
        Self(Rc::new(CondData { form, vars }))
    }

    pub fn form(&self) -> &Form {
        &self.0.form
    }

    pub fn vars(&self) -> &[usize] {
        &self.0.vars
    }
}

pub(super) fn form_vars(form: &Form) -> Vec<usize> {
    fn collect(form: &Form, out: &mut Vec<usize>) {
        match form {
            Form::Le(row) => out.extend(row.expr.terms.iter().map(|&(v, _)| v)),
            Form::And(a, b) | Form::Or(a, b) => {
                collect(a, out);
                collect(b, out);
            }
            Form::True | Form::False | Form::Opaque => {}
        }
    }
    let mut vars = Vec::new();
    collect(form, &mut vars);
    vars.sort_unstable();
    vars.dedup();
    vars
}

/// Union-find over indices. The smaller index of a set is its root.
pub(super) struct Sets(Vec<usize>);

impl Sets {
    fn new(n: usize) -> Self {
        Self((0..n).collect())
    }

    pub(super) fn root(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.root(a), self.root(b));
        self.0[a.max(b)] = a.min(b);
    }
}

/// The last item that named each variable, reused between queries. Entries of
/// earlier queries carry an older stamp.
#[derive(Default)]
pub(super) struct Owners {
    stamp: usize,
    last: Vec<(usize, usize)>,
}

impl Owners {
    /// Groups items that share a variable, directly or through other items.
    pub(super) fn connect<'a>(
        &mut self,
        count: usize,
        items: impl Iterator<Item = &'a [usize]>,
    ) -> Sets {
        self.stamp += 1;
        let mut sets = Sets::new(count);
        for (i, vars) in items.enumerate() {
            for &v in vars {
                if self.last.len() <= v {
                    self.last.resize(v + 64, (0, 0));
                }
                if self.last[v].0 == self.stamp {
                    sets.join(i, self.last[v].1);
                }
                self.last[v] = (self.stamp, i);
            }
        }
        sets
    }
}

/// Splits a path into the assumptions connected to `seed` through shared
/// variables, and the remaining groups, which cannot influence it.
pub(super) fn split<'a>(
    owners: &mut Owners,
    conds: &'a [Cond],
    seed: &[usize],
) -> (Vec<&'a Cond>, Vec<Vec<&'a Cond>>) {
    // Index 0 stands for the seed.
    let items = std::iter::once(seed).chain(conds.iter().map(Cond::vars));
    let mut sets = owners.connect(conds.len() + 1, items);
    let mut related = Vec::new();
    let mut index = vec![usize::MAX; conds.len() + 1];
    let mut rest: Vec<Vec<&Cond>> = Vec::new();
    for (i, cond) in conds.iter().enumerate() {
        let root = sets.root(i + 1);
        if root == 0 {
            related.push(cond);
            continue;
        }
        if index[root] == usize::MAX {
            index[root] = rest.len();
            rest.push(Vec::new());
        }
        rest[index[root]].push(cond);
    }
    (related, rest)
}
