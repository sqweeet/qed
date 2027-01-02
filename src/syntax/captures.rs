//! Which variables a function value uses, and how the code around it and the
//! function itself treat them. The types decide later what that means, see
//! `sema/checker/closure.rs`.
use std::collections::HashMap;

use crate::diagnostics::Span;

use super::ast::*;
use super::scopes::{Origin, Visitor, Walker};

/// A variable of the function around it that a function value uses.
#[derive(Debug, Clone)]
pub(crate) struct Capture {
    pub name: String,
    /// Where the variable was declared.
    pub declared: usize,
    /// It gets a new value in a function value, or after this one exists. So
    /// both sides have to look at the same variable.
    pub shared: bool,
    /// The same for a part of it, which matters for a struct by value.
    pub touched: bool,
    /// The same for an element behind it, which matters for an inline array.
    pub element_touched: bool,
    /// It is the variable of a `for` loop that changes in the body.
    pub in_loop: bool,
    /// A `move` function changes its own copy (or a part of it).
    pub own_written: bool,
    pub own_touched: bool,
    pub own_element_touched: bool,
}

/// The captures of the function values that stand in no other one, by the
/// place where they start.
pub(crate) type Captures = HashMap<usize, Vec<Capture>>;

struct Declared {
    at: usize,
    start: usize,
    origin: Origin,
    /// Outside of every function value.
    outside: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Change {
    Whole,
    Part,
    Element,
}

struct Event {
    at: usize,
    id: usize,
    change: Change,
    /// Inside of a function value.
    inner: bool,
    /// In a `defer`, or through an address.
    any_time: bool,
    /// The step of the loop that declared the variable.
    own_step: bool,
}

struct Function {
    at: usize,
    start: usize,
    is_move: bool,
    /// The name, the variable, and what stands for it inside.
    uses: Vec<(String, usize, usize)>,
}

#[derive(Default)]
struct Collector {
    now: usize,
    declared: HashMap<usize, Declared>,
    events: Vec<Event>,
    functions: Vec<Function>,
    depth: usize,
    defers: usize,
    /// The beginnings of the loops around this place, and finished loops.
    open: Vec<usize>,
    loops: Vec<(usize, usize)>,
    steps: Vec<usize>,
}

impl Collector {
    fn tick(&mut self) -> usize {
        self.now += 1;
        self.now
    }

    fn event(&mut self, id: Option<usize>, change: Change, any_time: bool) {
        let at = self.tick();
        let Some(id) = id else { return };
        // The loop declares its variable right before it begins.
        let own = |d: &Declared| d.origin == Origin::Loop && self.steps.last() == Some(&(d.at + 1));
        let own_step = self.depth == 0 && self.declared.get(&id).is_some_and(own);
        self.events.push(Event { at, id, change, inner: self.depth > 0, any_time: any_time || self.defers > 0, own_step });
    }

    /// Can the event come after the function value was made?
    fn is_later(&self, event: &Event, made: usize, declared: &Declared) -> bool {
        let around = |&(start, end): &(usize, usize)| {
            let inside = |at| start <= at && at <= end;
            inside(event.at) && inside(made) && declared.at < start && declared.origin != Origin::Loop
        };
        event.inner || event.any_time || event.at > made || self.loops.iter().any(around)
    }

    fn capture(&self, function: &Function, (name, outer, inner): &(String, usize, usize)) -> Option<Capture> {
        let declared = self.declared.get(outer)?;
        let made: Vec<_> = self.functions.iter().filter(|f| !f.is_move && f.uses.iter().any(|(_, id, _)| id == outer)).collect();
        let changes = |change: Change| {
            let mut events = self.events.iter().filter(|e| e.id == *outer && e.change == change && !e.own_step);
            !function.is_move && events.any(|e| made.iter().any(|f| self.is_later(e, f.at, declared)))
        };
        let own = |change: Change| function.is_move && self.events.iter().any(|e| e.id == *inner && e.change == change);
        Some(Capture {
            name: name.clone(),
            declared: declared.start,
            shared: changes(Change::Whole),
            touched: changes(Change::Part),
            element_touched: changes(Change::Element),
            in_loop: matches!(declared.origin, Origin::Loop | Origin::Counter),
            own_written: own(Change::Whole),
            own_touched: own(Change::Part),
            own_element_touched: own(Change::Element),
        })
    }
}

impl Visitor for Collector {
    fn declare(&mut self, id: usize, _: &str, span: Span, origin: Origin) {
        let at = self.tick();
        self.declared.insert(id, Declared { at, start: span.start, origin, outside: self.depth == 0 });
    }

    fn write(&mut self, id: Option<usize>, _: &mut AssignTarget) {
        self.event(id, Change::Whole, false);
    }

    fn touch(&mut self, id: Option<usize>, _: &str) {
        self.event(id, Change::Part, false);
    }

    fn touch_element(&mut self, id: Option<usize>, any_time: bool) {
        self.event(id, Change::Element, any_time);
    }

    fn capture(&mut self, name: &str, outer: usize, inner: usize, _: usize) {
        // The walk reports it for every function between the two places. The
        // outermost one knows the variable by its own id.
        if self.declared.get(&outer).is_some_and(|d| d.outside) {
            let function = self.functions.last_mut().expect("the function around it");
            if !function.uses.iter().any(|(_, known, _)| *known == outer) {
                function.uses.push((name.to_string(), outer, inner));
            }
        }
    }

    fn enter_function(&mut self, span: Span, is_move: bool) {
        let at = self.tick();
        if self.depth == 0 {
            self.functions.push(Function { at, start: span.start, is_move, uses: Vec::new() });
        }
        self.depth += 1;
    }

    fn leave_function(&mut self, _: &mut Expr) {
        self.depth -= 1;
    }

    fn enter_loop(&mut self) {
        let at = self.tick();
        self.open.push(at);
    }

    fn enter_step(&mut self) {
        self.steps.push(*self.open.last().expect("the loop of this step"));
    }

    fn leave_step(&mut self) {
        self.steps.pop();
    }

    fn leave_loop(&mut self) {
        let start = self.open.pop().expect("the loop that ends");
        let end = self.tick();
        self.loops.push((start, end));
    }

    fn enter_defer(&mut self) {
        self.defers += 1;
    }

    fn leave_defer(&mut self) {
        self.defers -= 1;
    }
}

/// What can hold function values: a function, or the body of a test.
pub(crate) enum Scope<'a> {
    Function(&'a mut FunctionDecl),
    Body(&'a mut Block),
}

impl Scope<'_> {
    pub fn walk(self, visitor: &mut impl Visitor) {
        match self {
            Scope::Function(function) => Walker::new(visitor).function(function),
            Scope::Body(body) => Walker::new(visitor).body(body),
        }
    }
}

pub(crate) fn captures(scope: Scope) -> Captures {
    let mut found = Collector::default();
    scope.walk(&mut found);
    let of = |f: &Function| f.uses.iter().filter_map(|used| found.capture(f, used)).collect();
    found.functions.iter().map(|f| (f.start, of(f))).collect()
}
