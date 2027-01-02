//! Interfaces: `interface Shape { fn area(self) -> float; }`,
//! `impl Shape for Circle { ... }` and bounds, `fn total<T: Shape + Named>(...)`.
//!
//! `interface` is an ordinary name everywhere but at the start of a declaration.
use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::token::TokenKind;

use super::Parser;

impl Parser<'_> {
    pub(super) fn at_interface(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(word) if word == "interface")
            && matches!(self.peek_next_kind(), Some(TokenKind::Ident(_)))
    }

    fn interface_error(&self, span: Span, message: &str, hint: &str) -> CompileError {
        CompileError::with_span("E0233", self.file, self.src, span, message).with_hint(hint)
    }

    pub(super) fn parse_interface(&mut self) -> Result<InterfaceDecl, CompileError> {
        let span = self.advance().span;
        let name = self.expect_ident("E0233", "expected the name of the interface")?;
        if self.check(&TokenKind::Lt) {
            let here = self.peek().span;
            return Err(self.interface_error(here, "an interface cannot have type parameters", "write one interface for each type that you need"));
        }
        self.expect_kind(&TokenKind::LBrace, "E0233", "expected '{' after the name of the interface")?;
        let mut methods: Vec<FunctionDecl> = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let method = self.parse_interface_method()?;
            if methods.iter().any(|m| m.name == method.name) {
                let message = format!("the interface '{name}' has the method '{}' twice", method.name);
                return Err(self.interface_error(method.span, &message, "give one of them another name"));
            }
            methods.push(method);
        }
        self.expect_kind(&TokenKind::RBrace, "E0233", "expected '}' after the methods of the interface")?;
        if methods.is_empty() {
            return Err(self.interface_error(span, &format!("the interface '{name}' has no methods"), "declare one: `fn area(self) -> float;`"));
        }
        let bound_only = methods.iter().any(|m| {
            m.params.iter().filter(|p| p.name != "self").map(|p| &p.ty).chain([&m.return_type]).any(uses_self)
        });
        Ok(InterfaceDecl { name, methods, span, bound_only })
    }

    fn parse_interface_method(&mut self) -> Result<FunctionDecl, CompileError> {
        self.expect_kind(&TokenKind::Fn, "E0233", "expected 'fn' in the interface")?;
        let span = self.peek().span;
        let name = self.expect_member("E0233", "expected the name of a method")?;
        if self.check(&TokenKind::Lt) {
            let here = self.peek().span;
            return Err(self.interface_error(here, "a method of an interface cannot have type parameters", "name the types"));
        }
        let own_type = Type::Pointer(Box::new(Type::Struct(None, SELF_TYPE.to_string())));
        let params = self.parse_params(Some(&own_type))?;
        if params.first().is_none_or(|p| p.name != "self" || p.ty != own_type) {
            return Err(self.interface_error(span, &format!("the method '{name}' of an interface needs an object"), "write `self` or `own self` as the first parameter, without a type"));
        }
        if let Some(param) = params.iter().find(|p| p.default.is_some()) {
            return Err(self.interface_error(param.span, "a method of an interface has no default arguments", "leave the default value out"));
        }
        let return_type = if self.eat(&TokenKind::Arrow) { self.parse_type()? } else { Type::Void };
        let (requires, ensures) = self.parse_fn_contracts()?;
        if self.check(&TokenKind::LBrace) {
            let here = self.peek().span;
            return Err(self.interface_error(here, "a method of an interface has no body", "end it with `;` and write the body in `impl ... for ...`"));
        }
        self.expect_kind(&TokenKind::Semicolon, "E0233", "expected ';' after the method")?;
        let body = Block { stmts: Vec::new(), span };
        Ok(FunctionDecl { strict: false, name, type_params: Vec::new(), bounds: Vec::new(), params, return_type, requires, ensures, body, span })
    }

    /// After `impl Shape`: `for Circle` makes `Shape` an interface, and
    /// `name` becomes the type.
    pub(super) fn parse_impl_interface(&mut self, name: &mut String, span: Span) -> Result<Option<InterfaceRef>, CompileError> {
        let mut interface = InterfaceRef { module: None, name: name.clone(), span };
        if self.eat(&TokenKind::Dot) {
            interface.module = Some(std::mem::take(&mut interface.name));
            interface.name = self.expect_ident("E0227", "expected the name of an interface after '.'")?;
            if !self.check(&TokenKind::For) {
                return Err(self.error_here("E0227", "expected 'for' after the interface")
                    .with_hint("methods can be added to a type only in its own module"));
            }
        }
        if !self.eat(&TokenKind::For) {
            return Ok(None);
        }
        *name = self.expect_ident("E0227", "expected the name of a type after 'for'")?;
        if self.check(&TokenKind::Dot) {
            return Err(self.error_here("E0227", "an interface is implemented in the module of the type"));
        }
        Ok(Some(interface))
    }

    /// `: Shape + Named` after a type parameter.
    pub(super) fn parse_bounds(&mut self, param: &str, bounds: &mut Vec<Bound>) -> Result<(), CompileError> {
        if !self.eat(&TokenKind::Colon) {
            return Ok(());
        }
        loop {
            let span = self.peek().span;
            let mut name = self.expect_ident("E0228", "expected the name of an interface")?;
            let mut module = None;
            if self.eat(&TokenKind::Dot) {
                module = Some(name);
                name = self.expect_ident("E0228", "expected the name of an interface after '.'")?;
            }
            bounds.push(Bound { param: param.to_string(), interface: InterfaceRef { module, name, span } });
            if !self.eat(&TokenKind::Plus) {
                return Ok(());
            }
        }
    }
}

fn uses_self(ty: &Type) -> bool {
    match ty {
        Type::Struct(None, name) => name == SELF_TYPE,
        Type::Pointer(inner) | Type::Slice(inner) => uses_self(inner),
        Type::Generic(_, _, args) => args.iter().any(uses_self),
        Type::Fn { params, ret } => params.iter().any(uses_self) || uses_self(ret),
        _ => false,
    }
}
