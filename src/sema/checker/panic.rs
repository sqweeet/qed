//! `panic(message)`: ends the program, so nothing after it needs a value.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::FnChecker;

/// `__qed_panic(message, at)` of the standard library, with the place that a
/// parameter `at: str = __qed_caller` got from the caller.
const AT: &str = "__qed_panic";
const CALLER: &str = "__qed_caller";
/// The value of that default until `check_args` knows the call.
const MARK: &str = "\0caller";

impl FnChecker<'_> {
    /// The statement for a call of `panic`. None if it is something else, like
    /// a function of the program with this name.
    pub(super) fn check_panic(&mut self, e: &Expr) -> Result<Option<TStmt>, CompileError> {
        let ExprKind::Call { module: None, name, args, .. } = &e.kind else { return Ok(None) };
        let count = match name.as_str() {
            AT => 2,
            PANIC if !self.has_own(PANIC) => 1,
            _ => return Ok(None),
        };
        if args.len() != count {
            return Err(self.err("E0311", e.span, "panic expects 1 argument: panic(\"message\")"));
        }
        let message = self.check_expr_expected(&args[0], Some(&Type::Str))?;
        if message.ty != Type::Str {
            return Err(self
                .err("E0311", args[0].span, format!("the message of 'panic' must be 'str', found '{}'", message.ty))
                .with_hint("write other values into a text: panic(f\"unexpected {value}\")"));
        }
        let span = e.span;
        let at = match args.get(1) {
            Some(at) => self.check_expr(at)?,
            None => TExpr { kind: TExprKind::StrLit(self.panic_place(span)), ty: Type::Str, span },
        };
        let print = TExprKind::BuiltinPrint { newline: true, stderr: true, args: vec![at, message] };
        let truth = |value| TExpr { kind: TExprKind::BoolLit(value), ty: Type::Bool, span };
        Ok(Some(TStmt::Block(vec![
            TStmt::Expr(TExpr { kind: print, ty: Type::Void, span }),
            TStmt::Assert { cond: truth(false), message: String::new(), location: String::new(), span },
            // Every pass knows that nothing follows such a loop.
            TStmt::While { cond: truth(true), invariants: Vec::new(), body: Vec::new(), span },
        ])))
    }

    /// `panic` where a value is needed.
    pub(super) fn misplaced_panic(&self, name: &str, span: Span) -> Option<CompileError> {
        (name == PANIC && !self.has_own(PANIC)).then(|| {
            self.err("E0311", span, "'panic' gives no value")
                .with_hint("write it as a statement, or as a whole branch of 'if' or 'match'")
        })
    }

    pub(crate) fn caller_default(&self, default: &Expr) -> Option<TExpr> {
        matches!(&default.kind, ExprKind::Var(name) if name == CALLER)
            .then(|| TExpr { kind: TExprKind::StrLit(MARK.to_string()), ty: Type::Str, span: default.span })
    }

    /// Puts the place of the call into the default of `caller_default`.
    pub(super) fn fill_caller(&self, value: &mut TExpr) {
        if matches!(&value.kind, TExprKind::StrLit(text) if text == MARK) {
            value.kind = TExprKind::StrLit(self.panic_place(value.span));
        }
    }

    fn panic_place(&self, span: Span) -> String {
        format!("PANIC ({}:{}):", self.module.display_name, span.line)
    }

    /// Does the name mean something of the program here?
    fn has_own(&self, name: &str) -> bool {
        self.sigs[self.module.id].contains_key(name)
            || self.module.imported_symbols.contains_key(name)
            || self.lookup_var(name).is_some()
            || self.consts.contains_key(&(self.module.id, name.to_string()))
    }
}
