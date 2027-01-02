//! The enum that holds the values of an interface, and its methods:
//!
//! ```text
//! enum Shape { __m0_Circle(*Circle), __m0_Color(Color) }
//! impl Shape {
//!     fn area(self) -> float { match self {
//!         Shape.__m0_Circle(__object) => { return __object.area(); }
//!         Shape.__m0_Color(__object) => { return __object.area(); }
//!     } }
//! }
//! ```
use crate::diagnostics::Span;
use crate::syntax::ast::*;

use super::Member;

/// No parameter has a name with a space.
const OBJECT: &str = "__object ";
/// The variant of an interface that no type has. Nothing converts to it.
pub(in crate::sema) const NOBODY: &str = "__qed_nobody";
/// The number of the first variant. Memory that nobody has filled is zero, so
/// a value in it is of no type instead of the first one.
const FIRST: i64 = 1;

pub(super) fn values(decl: &InterfaceDecl, members: &[Member]) -> (EnumDecl, ImplDecl) {
    let mut variants: Vec<EnumVariant> = members
        .iter()
        .map(|Member { owner: (id, name), is_enum }| {
            let value = Type::Struct(Some(format!("__m{id}")), name.clone());
            let payload = if *is_enum { value } else { Type::Pointer(Box::new(value)) };
            EnumVariant { name: format!("__m{id}_{name}"), value: None, payload: Some(payload), span: decl.span }
        })
        .collect();
    let has_members = !variants.is_empty();
    if !has_members {
        // A library may work with an interface that nothing has yet. No
        // program can make this value.
        variants.push(EnumVariant { name: NOBODY.to_string(), value: None, payload: Some(Type::Int), span: decl.span });
    }
    variants[0].value = Some(FIRST);
    let methods = decl.methods.iter().map(|method| {
        let stmts = if has_members { vec![select(decl, method, &variants)] } else { vec![forever(method.span)] };
        FunctionDecl { body: Block { stmts, span: method.span }, params: params(decl, method), ..method.clone() }
    });
    let methods = ImplDecl {
        interface: None,
        type_params: Vec::new(),
        struct_name: decl.name.clone(),
        struct_type_args: Vec::new(),
        methods: methods.collect(),
        span: decl.span,
    };
    let values = EnumDecl {
        name: decl.name.clone(),
        display_name: None,
        type_params: Vec::new(),
        bounds: Vec::new(),
        is_interface: true,
        variants,
        span: decl.span,
    };
    (values, methods)
}

fn params(decl: &InterfaceDecl, method: &FunctionDecl) -> Vec<Param> {
    let mut params = method.params.clone();
    params[0].ty = Type::Pointer(Box::new(Type::Struct(None, decl.name.clone())));
    params
}

fn var(name: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Var(name.to_string()), span }
}

fn forever(span: Span) -> Stmt {
    let cond = Expr { kind: ExprKind::BoolLit(true), span };
    Stmt::While { cond, invariants: Vec::new(), body: Block { stmts: Vec::new(), span }, span }
}

fn select(decl: &InterfaceDecl, method: &FunctionDecl, variants: &[EnumVariant]) -> Stmt {
    let span = method.span;
    let on = |base: Expr, name: &str, args: Vec<Expr>| {
        let kind = ExprKind::MethodCall { base: Box::new(base), name: name.to_string(), type_args: Vec::new(), args };
        Expr { kind, span }
    };
    let arms = variants.iter().map(|variant| {
        let args = method.params[1..].iter().map(|p| var(&p.name, span)).collect();
        let call = on(var(OBJECT, span), &method.name, args);
        let stmt = if method.return_type == Type::Void {
            Stmt::Expr { expr: call, span }
        } else {
            Stmt::Return { value: Some(call), span }
        };
        let value = on(var(&decl.name, span), &variant.name, vec![var(OBJECT, span)]);
        let pattern = MatchPattern::Any(vec![PatternPart { value, end: None, inclusive: false, inner: None }]);
        MatchArm { pattern, body: Block { stmts: vec![stmt], span }, span }
    });
    let whole = var("self", span);
    let scrutinee = if method.params[0].is_owned { Expr { kind: ExprKind::Move(Box::new(whole)), span } } else { whole };
    Stmt::Match { scrutinee, arms: arms.collect(), span }
}
