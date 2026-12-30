//! Pieces of source trees for closures: the variants of a closure type and the
//! function that calls them.

use crate::diagnostics::Span;
use crate::syntax::ast::*;

use super::{call_name, closure_type, ClosureType, Source};

pub(super) fn expr(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

pub(super) fn var(name: &str, span: Span) -> Expr {
    expr(ExprKind::Var(name.to_string()), span)
}

pub(super) fn field(base: Expr, name: &str) -> Expr {
    let span = base.span;
    expr(ExprKind::FieldAccess { base: Box::new(base), field: name.to_string() }, span)
}

pub(super) fn in_module(module: usize) -> Option<String> {
    Some(format!("__m{module}"))
}

/// `__m0.<type>.<variant>(payload)`
pub(super) fn variant(symbol: &str, name: String, payload: Vec<Expr>, span: Span) -> Expr {
    let base = Box::new(field(var("__m0", span), symbol));
    expr(ExprKind::MethodCall { base, name, type_args: Vec::new(), args: payload }, span)
}

pub(super) fn new_struct(module: usize, name: &str, fields: Vec<(String, Expr)>, span: Span) -> Expr {
    let fields = fields.into_iter().map(|(name, value)| (name, value, span)).collect();
    let name = name.to_string();
    expr(ExprKind::NewStruct { module: in_module(module), name, type_args: Vec::new(), fields, is_heap: true }, span)
}

pub(super) fn define(name: &str, init: Expr) -> Stmt {
    let span = init.span;
    Stmt::Let { name: name.to_string(), ty: None, init, span }
}

pub(super) fn block(stmts: Vec<Stmt>, span: Span) -> Block {
    Block { stmts, span }
}

pub(super) fn struct_decl(name: String, fields: Vec<(String, Type, bool)>, span: Span) -> StructDecl {
    let fields = fields.into_iter().map(|(name, ty, is_owned)| StructField { name, ty, is_owned, is_buffer: false, span });
    StructDecl { name, type_params: Vec::new(), bounds: Vec::new(), fields: fields.collect(), span, is_extern: false, used_at: None }
}

impl ClosureType {
    pub(super) fn variant(&self, source: &Source) -> EnumVariant {
        let payload = match source {
            Source::Empty => Some(Type::Int),
            Source::Pointer => Some(Type::Fn { params: self.params.clone(), ret: Box::new(self.ret.clone()) }),
            Source::Function { .. } => None,
            Source::Closure { module, env, .. } => {
                Some(Type::Pointer(Box::new(Type::Struct(in_module(*module), env.clone()))))
            }
        };
        EnumVariant { name: source.variant(), value: None, payload, span: Span::dummy() }
    }

    pub(super) fn call(&self, symbol: &str) -> FunctionDecl {
        let span = Span::dummy();
        let param = |name: String, ty: Type| Param { name, ty, is_owned: false, default: None, span };
        let names: Vec<String> = (0..self.params.len()).map(|at| format!("__qed_arg{at}")).collect();
        let args = || names.iter().map(|name| var(name, span));
        let arms = self.variants.iter().map(|source| {
            let (bound, call) = match source {
                Source::Empty => (Some("_"), None),
                Source::Pointer => {
                    let callee = Box::new(var("__qed_to", span));
                    (Some("__qed_to"), Some(ExprKind::CallValue { callee, args: args().collect() }))
                }
                Source::Function { module, name } => (None, Some((module, name, args().collect::<Vec<_>>())).map(to_call)),
                Source::Closure { module, name, .. } => {
                    (Some("__qed_env"), Some((module, name, [var("__qed_env", span)].into_iter().chain(args()).collect())).map(to_call))
                }
            };
            let stmts = match call {
                None => {
                    let text = ExprKind::StrLit("this closure was moved away".to_string());
                    let args = vec![expr(ExprKind::BoolLit(false), span), expr(text, span)];
                    let check = ExprKind::Call { module: None, name: "assert".to_string(), type_args: Vec::new(), args };
                    let cond = expr(ExprKind::BoolLit(true), span);
                    let stop = Stmt::While { cond, invariants: Vec::new(), body: block(Vec::new(), span), span };
                    vec![Stmt::Expr { expr: expr(check, span), span }, stop]
                }
                Some(call) if self.ret == Type::Void => {
                    vec![Stmt::Expr { expr: expr(call, span), span }, Stmt::Return { value: None, span }]
                }
                Some(call) => vec![Stmt::Return { value: Some(expr(call, span)), span }],
            };
            let value = match bound {
                Some(bound) => {
                    let base = Box::new(var(symbol, span));
                    let args = vec![var(bound, span)];
                    expr(ExprKind::MethodCall { base, name: source.variant(), type_args: Vec::new(), args }, span)
                }
                None => field(var(symbol, span), &source.variant()),
            };
            let pattern = MatchPattern::Any(vec![PatternPart { value, end: None, inclusive: false, inner: None }]);
            MatchArm { pattern, body: block(stmts, span), span }
        });
        let ask = Stmt::Match { scrutinee: var("__qed_closure", span), arms: arms.collect(), span };
        let own = param("__qed_closure".to_string(), closure_type(symbol));
        FunctionDecl {
            strict: false,
            bounds: Vec::new(),
            name: call_name(symbol),
            type_params: Vec::new(),
            params: [own].into_iter().chain(names.iter().cloned().zip(self.params.iter().cloned()).map(|(n, t)| param(n, t))).collect(),
            return_type: self.ret.clone(),
            requires: Vec::new(),
            ensures: Vec::new(),
            body: block(vec![ask], span),
            span,
        }
    }
}

fn to_call((module, name, args): (&usize, &String, Vec<Expr>)) -> ExprKind {
    ExprKind::Call { module: in_module(*module), name: name.clone(), type_args: Vec::new(), args }
}
