//! Calls inside of a contract, see `eval.rs`.
use std::collections::BTreeSet;

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::eval::{Checked, Eval, Frame, MOST_CONTEXTS};
use super::foreign::Foreign;
use super::value::{leads_somewhere, Origin, Val};

impl<'a> Eval<'a> {
    pub(super) fn call(&mut self, key: &'a str, sym: &str, args: &'a [TExpr], values: Vec<Val>, line: usize) -> Checked<Val> {
        let program = self.program;
        let Some(function) = program.functions.get(key).copied() else {
            return self.call_foreign(key, sym, args, &values, line);
        };
        for ((arg, value), owned) in args.iter().zip(&values).zip(&function.param_owned) {
            if *owned {
                self.give(&arg.ty, value, line)?;
            }
        }
        if program.is_quiet_function(key) && !leads_somewhere(&function.return_type, self.layouts()) {
            return Ok(Val::default());
        }
        let contexts = self.calls.entry(key).or_default();
        let mut values = values;
        if !contexts.results.contains_key(&values) && contexts.results.len() >= MOST_CONTEXTS {
            let joined = contexts.joined.get_or_insert_with(|| vec![Val::default(); values.len()]);
            for (all, value) in joined.iter_mut().zip(&values) {
                all.join(value);
            }
            values.clone_from(joined);
        }
        if !self.seen.insert((key, values.clone())) {
            // It runs already, or ran in this round. The next one sees more.
            return Ok(contexts.results.get(&values).cloned().unwrap_or_default());
        }
        let mut slots = vec![Val::default(); function.slot_types.len()];
        for ((_, slot, _), value) in function.params.iter().zip(&values) {
            slots[*slot] = value.clone();
        }
        let mut frame = Frame { slots: Some(slots), result: Val::default(), grew: true };
        self.path.push(function);
        while std::mem::take(&mut frame.grew) {
            self.body(&function.body, &mut frame)?;
        }
        self.path.pop();
        let results = &mut self.calls.entry(key).or_default().results;
        let is_new = !results.contains_key(&values);
        let result = results.entry(values).or_default();
        self.changed |= result.join(&frame.result) || is_new;
        Ok(result.clone())
    }

    fn call_foreign(&mut self, key: &str, sym: &str, args: &[TExpr], values: &[Val], line: usize) -> Checked<Val> {
        let changes = |value: Option<&Val>| value.is_none_or(|value| value.outer);
        let name = self.program.foreign_name(key, sym);
        match self.program.foreign(key) {
            Foreign::Reads => Ok(Val::default()),
            Foreign::Ends if args.get(1).is_some_and(|end| matches!(end.kind, TExprKind::NullLit)) => Ok(Val::default()),
            Foreign::Finds => Ok(values.first().cloned().unwrap_or_else(Val::top)),
            Foreign::Fills(at) if !changes(values.get(at)) => Ok(Val::default()),
            Foreign::Copies(from_second) if !changes(values.first()) => {
                if let Some(from) = values.get(1).filter(|_| from_second) {
                    let leads_nowhere = matches!(from.origin, Origin::Nothing | Origin::Flat);
                    if !leads_nowhere && (from.outer || from.origin != values[0].origin) {
                        self.mix();
                    }
                }
                Ok(values[0].clone())
            }
            Foreign::Unknown => {
                self.refuse(format!("calls the C function '{name}', which may change anything"), line)
            }
            _ => self.refuse(format!("lets the C function '{name}' write into memory that it did not create"), line),
        }
    }

    pub(super) fn call_value(&mut self, ty: &Type, to: &Val, args: &'a [TExpr], values: Vec<Val>, line: usize) -> Checked<Val> {
        let program = self.program;
        let targets: BTreeSet<String> = match &to.functions {
            Some(known) => known.clone(),
            None if program.unknown.contains(ty) => {
                return self.refuse("calls a function that C or a cast may have put there".to_string(), line);
            }
            None => program.taken_functions(ty).map(str::to_string).collect(),
        };
        let mut result = Val::default();
        for sym in &targets {
            let Some((sym, key)) = program.by_symbol.get_key_value(sym.as_str()) else {
                return self.refuse(format!("calls the unknown function '{sym}'"), line);
            };
            result.join(&self.call(key, sym, args, values.clone(), line)?);
        }
        Ok(result)
    }
}
