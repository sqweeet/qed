//! Runs a function on the inputs of a counterexample. The solver looks at
//! single steps, so its model of a loop or of a call may describe a state that
//! never comes up. Only a check that fails here is reported as disproven.
mod expr;
mod memory;
mod stmt;

use std::collections::HashMap as Table;

use crate::diagnostics::Span;
use crate::sema::ir::TFunction;
use crate::syntax::ast::Type;

use super::checks::Check;
use super::effects::World;
use super::symbolic::part_name;
use memory::{Kind, Memory, Value};

/// Statements and calls that one function may spend on its counterexamples.
const FUEL: usize = 200_000;
/// What a single run may take of it.
const RUN: usize = 20_000;
/// Calls nest natively, so this limits the stack of the compiler.
const DEPTH: usize = 32;
/// How many smaller inputs are tried once a failure is found.
const SHRINKS: usize = 200;

/// The functions of the program by symbol.
pub(super) type Bodies<'a> = Table<&'a str, &'a TFunction>;

/// The values of a model for the inputs: `n`, `p.x`, `s.len`.
pub(super) type Inputs = Table<String, i128>;

/// A check of the function that is being verified.
pub(super) type Site = (Span, Check);

/// Why a run ended early.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stop {
    /// A check failed. The number is the depth of its function.
    Failed(usize, usize, usize, Check),
    /// The program stopped in another way.
    Trapped,
    /// Something this interpreter does not model, or no fuel left.
    Unknown,
}

type Run<T> = Result<T, Stop>;

#[derive(Debug, Clone)]
pub(super) enum Replay {
    /// The check fails for these inputs. The locals are those of that moment.
    Fails { inputs: Vec<(String, i128)>, locals: Vec<(usize, i128)> },
    /// The runs ended without this failure.
    Holds,
    Unknown,
}

pub(super) struct Machine<'a> {
    world: &'a World<'a>,
    bodies: &'a Bodies<'a>,
    memory: Memory,
    frames: Vec<Frame<'a>>,
    left: usize,
    /// Fuel of the function for all runs.
    total: usize,
}

struct Frame<'a> {
    func: &'a TFunction,
    slots: Vec<Option<Value>>,
    defers: Vec<Vec<&'a crate::sema::ir::TStmt>>,
}

impl<'a> Machine<'a> {
    pub(super) fn new(world: &'a World<'a>, bodies: &'a Bodies<'a>) -> Self {
        Self { world, bodies, memory: Memory::default(), frames: Vec::new(), left: 0, total: FUEL }
    }

    /// Looks for a run of the function in which the check at `site` fails.
    pub(super) fn replay(&mut self, func: &'a TFunction, model: &Inputs, site: Site) -> Replay {
        let mut result = Replay::Holds;
        // What the model leaves open, and whether pointers of one type are equal.
        for (rest, shared) in [(0, false), (1, false), (0, true), (-1, false), (7, true)] {
            let (stop, used) = self.attempt(func, model, rest, shared);
            if is_failure(stop, site) {
                return self.shrink(func, used, rest, shared, site);
            }
            if stop == Some(Stop::Unknown) {
                result = Replay::Unknown;
            }
        }
        result
    }

    /// Small numbers are easier to follow than what the solver came up with.
    fn shrink(&mut self, func: &'a TFunction, first: Vec<(String, i128)>, rest: i64, shared: bool, site: Site) -> Replay {
        let mut best = first;
        let mut tries = 0;
        for i in 0..best.len() {
            let mut step = best[i].1.unsigned_abs();
            let toward = |v: i128, by: u128| if v < 0 { v.wrapping_add_unsigned(by) } else { v.wrapping_sub_unsigned(by) };
            while step > 0 && best[i].1 != 0 && tries < SHRINKS {
                tries += 1;
                let mut next = best.clone();
                next[i].1 = toward(best[i].1, step.min(best[i].1.unsigned_abs()));
                let inputs = next.iter().cloned().collect();
                let (stop, used) = self.attempt(func, &inputs, rest, shared);
                // The number of an enum may be replaced by one of a variant.
                if is_failure(stop, site) && used == next {
                    best = next;
                } else {
                    step /= 2;
                }
            }
        }
        // The last run may have been one without the failure.
        self.total = self.total.max(RUN);
        let inputs = best.iter().cloned().collect();
        self.attempt(func, &inputs, rest, shared);
        let slots = self.frames.first().map_or(&[][..], |frame| &frame.slots);
        let shown = |(slot, value): (usize, &Option<Value>)| match value {
            Some(Value::Int(v)) => Some((slot, func.slot_types[slot].number(*v))),
            Some(Value::Slice(_, len)) => Some((slot, i128::from(*len))),
            Some(Value::Str(text)) => Some((slot, text.len() as i128)),
            _ => None,
        };
        Replay::Fails { inputs: best, locals: slots.iter().enumerate().filter_map(shown).collect() }
    }

    /// The frames stay as they were when the run stopped.
    fn attempt(&mut self, func: &'a TFunction, model: &Inputs, rest: i64, shared: bool) -> (Option<Stop>, Vec<(String, i128)>) {
        self.memory = Memory::default();
        self.frames.clear();
        self.left = RUN.min(self.total);
        let before = self.left;
        let mut used = Vec::new();
        let result = self.start(func, model, rest, shared, &mut used);
        self.total -= before - self.left;
        (result.err(), used)
    }

    fn start(&mut self, func: &'a TFunction, model: &Inputs, rest: i64, shared: bool, used: &mut Vec<(String, i128)>) -> Run<()> {
        let mut args = Vec::with_capacity(func.params.len());
        let mut given = Given { model, rest, shared: shared.then(Vec::new), used };
        for (name, _, ty) in &func.params {
            args.push(self.input(&mut given, name, ty, 0)?);
        }
        self.enter(func, args)?;
        for req in &func.requires {
            if !self.test(&req.expr)? {
                return Err(Stop::Trapped);
            }
        }
        self.body()
    }

    fn enter(&mut self, func: &'a TFunction, args: Vec<Value>) -> Run<()> {
        if self.frames.len() >= DEPTH {
            return Err(Stop::Unknown);
        }
        let mut slots = vec![None; func.slot_types.len()];
        for ((_, slot, _), arg) in func.params.iter().zip(args) {
            slots[*slot] = Some(arg);
        }
        self.frames.push(Frame { func, slots, defers: Vec::new() });
        Ok(())
    }

    fn input(&mut self, given: &mut Given, name: &str, ty: &Type, depth: usize) -> Run<Value> {
        Ok(match ty {
            Type::Int | Type::U8 | Type::Narrow(_) => {
                let (min, max) = ty.int_range().expect("an integer type");
                Value::Int(given.number(name.into(), min, max))
            }
            Type::Enum(key, _) => match self.world.enums.first(key) {
                // The solver does not know that only variants come up.
                Some(tag) if !ty.is_data_enum_with(self.world.layouts) => {
                    let chosen = given.model.get(name).and_then(|v| i64::try_from(*v).ok()).filter(|v| self.world.enums.contains(key, *v));
                    let value = chosen.unwrap_or(tag);
                    given.used.push((name.into(), value.into()));
                    Value::Int(value)
                }
                _ => return Err(Stop::Unknown),
            },
            Type::Bool => Value::Bool(given.rest & 1 == 1),
            Type::Float => Value::Float(given.rest as f64),
            Type::Slice(_) => {
                let len = given.number(format!("{name}.len"), 0, i64::MAX.into());
                Value::Slice(self.memory.allocate(Kind::Input(given.rest)), len)
            }
            Type::Str => {
                let len = given.number(format!("{name}.len"), 0, i64::MAX.into());
                if len > 4096 {
                    return Err(Stop::Unknown);
                }
                Value::Str(vec![b'a'; len as usize].into())
            }
            Type::Pointer(inner) if self.world.struct_id(inner).is_some() && depth < 3 => {
                let known = given.shared.as_ref().and_then(|all| all.iter().find(|(ty, _)| ty == &**inner));
                match known {
                    Some(&(_, obj)) => Value::Address(obj, 0),
                    None => {
                        let value = self.input(given, name, inner, depth + 1)?;
                        if let (Some(all), Value::Address(obj, _)) = (&mut given.shared, &value) {
                            all.push(((**inner).clone(), *obj));
                        }
                        value
                    }
                }
            }
            Type::Struct(..) => {
                let Some(id) = self.world.struct_id(ty) else { return Err(Stop::Unknown) };
                let obj = self.memory.allocate(Kind::Unset);
                for (field, ty, offset) in &self.world.structs[id].fields {
                    if *ty == Type::Int && self.world.is_natural(id, *offset) {
                        let value = given.number(part_name(name, field), 0, i64::MAX.into());
                        self.store((obj, *offset), ty, Value::Int(value))?;
                        continue;
                    }
                    // An access to what cannot be made up ends the run.
                    if let Ok(value) = self.input(given, &part_name(name, field), ty, depth) {
                        self.store((obj, *offset), ty, value)?;
                    }
                }
                Value::Address(obj, 0)
            }
            _ => Value::Unset,
        })
    }
}

/// Where the values of the parameters come from.
struct Given<'m> {
    model: &'m Inputs,
    rest: i64,
    /// The first object of every type, if pointers share it.
    shared: Option<Vec<(Type, usize)>>,
    used: &'m mut Vec<(String, i128)>,
}

impl Given<'_> {
    /// The bits of the number for this input.
    fn number(&mut self, name: String, min: i128, max: i128) -> i64 {
        let value = self.model.get(&name).copied().unwrap_or(self.rest.into()).clamp(min, max);
        self.used.push((name, value));
        value as i64
    }
}

fn is_failure(stop: Option<Stop>, (span, check): Site) -> bool {
    stop == Some(Stop::Failed(1, span.start, span.end, check))
}
