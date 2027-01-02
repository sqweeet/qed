mod array;
mod expr;
mod format;
mod interface;
mod loops;
mod stmt;
mod tuple;
mod value;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::prelude::Prelude;
use crate::syntax::reserved;
use crate::syntax::token::{Token, TokenKind};

const MAX_DEPTH: usize = 256;

pub struct Parser<'a> {
    pub(super) file: &'a str,
    pub(super) src: &'a str,
    pub(super) tokens: Vec<Token>,
    pub(super) pos: usize,
    pub(super) pending_gt: bool,
    pub(super) allow_struct_lit: bool,
    /// Parsing the inside of `f"{...}"`.
    pub(super) in_format: bool,
    /// See `refuse_reserved_names`.
    refuses_reserved: bool,
    /// Inside of a block that ends with its value.
    pub(super) gives_value: bool,
    /// Inside of a `strict fn`.
    pub(super) strict: bool,
    /// The loops around this place, see `loops.rs`.
    loops: Vec<loops::Loop>,
    prelude: Prelude,
    /// The depth of a statement that is all of a match arm, see `end_stmt`.
    arm: usize,
    // Bound both parser recursion and the trees built by iterative syntax,
    // e.g. a + b + ... or x.a.b.c. Siblings share the same budget.
    depth: usize,
    height: usize,
}

impl<'a> Parser<'a> {
    pub fn new(file: &'a str, src: &'a str, tokens: Vec<Token>) -> Self {
        let prelude = Prelude::new(&tokens);
        Self::with_prelude(file, src, tokens, prelude)
    }

    fn with_prelude(file: &'a str, src: &'a str, tokens: Vec<Token>, mut prelude: Prelude) -> Self {
        let tokens = prelude.expand(tokens);
        Self {
            file,
            src,
            tokens,
            pos: 0,
            pending_gt: false,
            allow_struct_lit: true,
            in_format: false,
            refuses_reserved: false,
            gives_value: false,
            strict: false,
            loops: Vec::new(),
            prelude,
            arm: 0,
            depth: 0,
            height: 0,
        }
    }

    /// The text comes from a program, which may not write names of the compiler.
    pub fn refuse_reserved_names(&mut self) -> Result<(), CompileError> {
        self.refuses_reserved = true;
        reserved::check(self.file, self.src, &self.tokens)
    }

    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T, CompileError>)
        -> Result<T, CompileError>
    {
        if self.depth >= MAX_DEPTH {
            return Err(self.depth_error());
        }
        let siblings = std::mem::take(&mut self.height);
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        self.height = siblings.max(self.height + 1);
        result
    }

    fn wrap_node(&mut self) -> Result<(), CompileError> {
        if self.depth + self.height >= MAX_DEPTH {
            return Err(self.depth_error());
        }
        self.height += 1;
        Ok(())
    }

    fn depth_error(&self) -> CompileError {
        self.error_here("E0230", "syntax nesting exceeds the limit of 256 levels")
            .with_hint("split the expression, type or statement into smaller pieces")
    }

    pub fn parse_module(mut self) -> Result<ModuleAst, CompileError> {
        let mut imports = Vec::new();
        let mut consts = Vec::new();
        let mut enums = Vec::new();
        let mut interfaces = Vec::new();
        let mut structs = Vec::new();
        let mut impls = Vec::new();
        let mut externs = Vec::new();
        let mut functions = Vec::new();
        let mut tests = Vec::new();

        while !self.is_eof() {
            match self.peek_kind() {
                TokenKind::Import => imports.push(self.parse_import()?),
                TokenKind::Const | TokenKind::Let => consts.push(self.parse_const()?),
                TokenKind::Enum => enums.push(self.parse_enum()?),
                TokenKind::Struct => structs.push(self.parse_struct(false)?),
                TokenKind::Impl => impls.push(self.parse_impl()?),
                TokenKind::Extern if self.peek_next_kind() == Some(&TokenKind::Struct) => {
                    self.advance();
                    structs.push(self.parse_struct(true)?);
                }
                TokenKind::Extern => externs.push(self.parse_extern_fn()?),
                TokenKind::Fn => functions.push(self.parse_function(None)?),
                TokenKind::Test => tests.push(self.parse_test()?),
                _ if self.at_strict_function() => functions.push(self.parse_function(None)?),
                _ if self.at_interface() => interfaces.push(self.parse_interface()?),
                _ => {
                    return Err(self
                        .error_here(
                            "E0200",
                            "expected 'import', 'const', 'let', 'enum', 'struct', 'interface', 'impl', 'extern', 'fn', or 'test' at top level",
                        )
                        .with_hint(
                            "top-level items must start with import, const, let, enum, struct, interface, impl, extern fn, extern struct, fn, or test",
                        ));
                }
            }
        }

        let mut module = ModuleAst { imports, consts, enums, interfaces, structs, impls, externs, functions, tests };
        self.prelude.import(&mut module);
        Ok(module)
    }

    fn parse_const(&mut self) -> Result<ConstDecl, CompileError> {
        let is_var = self.check(&TokenKind::Let);
        let span = self.advance().span;
        let name = self.expect_ident("E0222", "expected constant name")?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect_kind(&TokenKind::Eq, "E0222", "expected '=' in const declaration")?;
        let value = self.parse_expr()?;
        self.expect_kind(&TokenKind::Semicolon, "E0202", "expected ';' after const declaration")?;
        Ok(ConstDecl {
            is_var,
            at_start: false,
            name,
            ty,
            value,
            span,
        })
    }

    fn parse_enum(&mut self) -> Result<EnumDecl, CompileError> {
        let span = self.expect_kind(&TokenKind::Enum, "E0223", "expected 'enum'")?.span;
        let name = self.expect_ident("E0223", "expected enum name")?;
        let (type_params, bounds) = self.parse_type_params()?;
        self.expect_kind(&TokenKind::LBrace, "E0223", "expected '{' after enum name")?;

        let mut variants = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let v_span = self.peek().span;
            let v_name = self.expect_ident("E0223", "expected enum variant name")?;
            let payload = if self.eat(&TokenKind::LParen) {
                let ty = self.parse_type()?;
                self.expect_kind(
                    &TokenKind::RParen,
                    "E0223",
                    "expected ')' after enum variant payload type",
                )?;
                Some(ty)
            } else {
                None
            };
            let value = if payload.is_none() && self.eat(&TokenKind::Eq) {
                let neg = self.eat(&TokenKind::Minus);
                match self.peek_kind().clone() {
                    TokenKind::Int(n) => {
                        self.advance();
                        Some(if neg { n.wrapping_neg() } else { n })
                    }
                    TokenKind::BigInt(n) if neg && n == i64::MIN.unsigned_abs() => {
                        self.advance();
                        Some(i64::MIN)
                    }
                    _ => {
                        return Err(self.error_here(
                            "E0223",
                            "expected integer literal for enum variant value",
                        ));
                    }
                }
            } else {
                None
            };
            variants.push(EnumVariant {
                name: v_name,
                value,
                payload,
                span: v_span,
            });
            if !self.eat(&TokenKind::Comma) && !self.eat(&TokenKind::Semicolon) {
                if !self.check(&TokenKind::RBrace) {
                    return Err(self.error_here("E0223", "expected ',' or '}' after enum variant"));
                }
            }
        }
        self.expect_kind(&TokenKind::RBrace, "E0223", "expected '}' after enum body")?;
        Ok(EnumDecl {
            name,
            display_name: None,
            type_params,
            bounds,
            is_interface: false,
            variants,
            span,
        })
    }

    fn parse_import(&mut self) -> Result<ImportDecl, CompileError> {
        let start_span = self.expect_kind(&TokenKind::Import, "E0201", "expected 'import'")?.span;
        let (target, is_string_path, default_alias) = match self.peek_kind().clone() {
            TokenKind::Str(path) => {
                self.advance();
                let stem = std::path::Path::new(&path)
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&path)
                    .to_string();
                (path, true, stem)
            }
            TokenKind::Ident(first) => {
                self.advance();
                let mut parts = vec![first];
                while self.eat(&TokenKind::Slash) || self.eat(&TokenKind::Dot) {
                    let seg = self.expect_ident(
                        "E0201",
                        "expected module path segment after '/' or '.'",
                    )?;
                    parts.push(seg);
                }
                let last = parts.last().unwrap().clone();
                (parts.join("/"), false, last)
            }
            _ => {
                return Err(self.error_here(
                    "E0201",
                    "expected module name or file path string after 'import'",
                ));
            }
        };

        let explicit_alias = if self.eat(&TokenKind::As) {
            Some(self.expect_ident("E0201", "expected alias name after 'as'")?)
        } else {
            None
        };

        let mut symbols = Vec::new();
        if self.eat(&TokenKind::LBrace) {
            while !self.check(&TokenKind::RBrace) && !self.is_eof() {
                let sym_span = self.peek().span;
                let sym_name = self.expect_ident("E0201", "expected symbol name in import list")?;
                symbols.push((sym_name, sym_span));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            if symbols.is_empty() {
                return Err(self.error_here(
                    "E0201",
                    "expected at least one symbol name inside '{ ... }'",
                ));
            }
            self.expect_kind(
                &TokenKind::RBrace,
                "E0201",
                "expected '}' after import symbol list",
            )?;
        }

        let alias = if let Some(a) = explicit_alias {
            Some(a)
        } else if symbols.is_empty() {
            Some(default_alias)
        } else {
            None
        };

        self.expect_kind(
            &TokenKind::Semicolon,
            "E0202",
            "expected ';' after import statement",
        )?;

        Ok(ImportDecl {
            target,
            is_string_path,
            alias,
            symbols,
            span: start_span,
        })
    }

    fn parse_struct(&mut self, is_extern: bool) -> Result<StructDecl, CompileError> {
        let span = self.expect_kind(&TokenKind::Struct, "E0203", "expected 'struct'")?.span;
        let name = self.expect_ident("E0203", "expected struct name")?;
        let (type_params, bounds) = self.parse_type_params()?;
        self.expect_kind(&TokenKind::LBrace, "E0203", "expected '{' after struct name")?;

        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            let f_span = self.peek().span;
            let is_owned = self.eat(&TokenKind::Own);
            let f_name = self.expect_ident("E0203", "expected field name")?;
            self.expect_kind(&TokenKind::Colon, "E0203", "expected ':' after field name")?;
            let f_ty = self.parse_declared_type(is_extern)?;
            if !self.eat(&TokenKind::Semicolon)
                && !self.eat(&TokenKind::Comma)
                && !self.check(&TokenKind::RBrace)
            {
                return Err(self
                    .error_here("E0202", "expected ';' after struct field")
                    .with_hint("end struct fields with ';'"));
            }
            fields.push(StructField {
                name: f_name,
                ty: f_ty,
                is_owned,
                is_buffer: false,
                span: f_span,
            });
        }
        self.expect_kind(&TokenKind::RBrace, "E0203", "expected '}' after struct body")?;
        Ok(StructDecl {
            name,
            type_params,
            bounds,
            fields,
            is_extern,
            span,
            used_at: None,
        })
    }

    fn parse_impl(&mut self) -> Result<ImplDecl, CompileError> {
        let span = self.expect_kind(&TokenKind::Impl, "E0227", "expected 'impl'")?.span;
        let (type_params, bounds) = self.parse_type_params()?;
        if let Some(bound) = bounds.first() {
            let span = bound.interface.span;
            return Err(CompileError::with_span("E0233", self.file, self.src, span, "an 'impl' takes its bounds from the type")
                .with_hint("write the bound where the type is declared: `struct Box<T: Shape> { ... }`"));
        }
        let mut struct_name = self.expect_ident("E0227", "expected struct name after 'impl'")?;
        let interface = self.parse_impl_interface(&mut struct_name, span)?;
        let struct_type_args = if self.check(&TokenKind::Lt) {
            self.parse_type_args()?
        } else {
            Vec::new()
        };
        let self_ty = if struct_type_args.is_empty() {
            Type::Pointer(Box::new(Type::Struct(None, struct_name.clone())))
        } else {
            Type::Pointer(Box::new(Type::Generic(
                None,
                struct_name.clone(),
                struct_type_args.clone(),
            )))
        };

        self.expect_kind(&TokenKind::LBrace, "E0227", "expected '{' after impl target")?;
        let mut methods = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_eof() {
            methods.push(self.parse_function(Some(&self_ty))?);
        }
        self.expect_kind(&TokenKind::RBrace, "E0227", "expected '}' after impl block")?;
        Ok(ImplDecl {
            interface,
            type_params,
            struct_name,
            struct_type_args,
            methods,
            span,
        })
    }

    fn parse_type_params(&mut self) -> Result<(Vec<String>, Vec<Bound>), CompileError> {
        if !self.eat(&TokenKind::Lt) {
            return Ok(Default::default());
        }
        let mut params = Vec::new();
        let mut bounds = Vec::new();
        loop {
            let param = self.expect_ident("E0228", "expected generic type parameter name")?;
            self.parse_bounds(&param, &mut bounds)?;
            params.push(param);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect_type_gt()?;
        Ok((params, bounds))
    }

    pub(super) fn parse_type_args(&mut self) -> Result<Vec<Type>, CompileError> {
        self.expect_kind(&TokenKind::Lt, "E0228", "expected '<' for generic type arguments")?;
        let mut args = Vec::new();
        loop {
            args.push(self.parse_type()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect_type_gt()?;
        Ok(args)
    }

    pub(super) fn expect_type_gt(&mut self) -> Result<(), CompileError> {
        if self.pending_gt {
            self.pending_gt = false;
            return Ok(());
        }
        if self.eat(&TokenKind::Gt) {
            return Ok(());
        }
        if self.eat(&TokenKind::Shr) {
            self.pending_gt = true;
            return Ok(());
        }
        Err(self.error_here("E0228", "expected '>' to close generic type arguments"))
    }

    fn parse_extern_fn(&mut self) -> Result<ExternFnDecl, CompileError> {
        let span = self.expect_kind(&TokenKind::Extern, "E0204", "expected 'extern'")?.span;
        let link_name = if let TokenKind::Str(s) = self.peek_kind().clone() {
            self.advance();
            Some(s)
        } else {
            None
        };
        self.expect_kind(&TokenKind::Fn, "E0204", "expected 'fn' or 'struct' after 'extern'")?;
        let name = self.expect_ident("E0204", "expected extern function name")?;
        let (params, variadic) = self.parse_param_list(None, true)?;
        let return_type = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            Type::Void
        };
        let (requires, ensures) = self.parse_fn_contracts()?;
        self.expect_kind(
            &TokenKind::Semicolon,
            "E0202",
            "expected ';' after extern function declaration",
        )?;

        Ok(ExternFnDecl {
            name,
            link_name,
            params,
            variadic,
            return_type,
            requires,
            ensures,
            span,
        })
    }

    /// `strict` is a name like any other everywhere else.
    fn at_strict_function(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(word) if word == "strict")
            && self.peek_next_kind() == Some(&TokenKind::Fn)
    }

    fn parse_function(&mut self, self_ty: Option<&Type>) -> Result<FunctionDecl, CompileError> {
        let strict = self.at_strict_function();
        if strict {
            self.advance();
        }
        let fn_span = self.expect_kind(&TokenKind::Fn, "E0205", "expected 'fn'")?.span;
        let name = match self_ty {
            Some(_) => self.expect_member("E0205", "expected method name")?,
            None => self.expect_ident("E0205", "expected function name")?,
        };
        let (type_params, bounds) = self.parse_type_params()?;
        let params = self.parse_params(self_ty)?;
        let return_type = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            Type::Void
        };
        let (requires, ensures) = self.parse_fn_contracts()?;
        self.strict = strict;
        let body = self.parse_block()?;
        self.strict = false;

        Ok(FunctionDecl {
            strict,
            name,
            type_params,
            bounds,
            params,
            return_type,
            requires,
            ensures,
            body,
            span: fn_span,
        })
    }

    fn parse_test(&mut self) -> Result<TestDecl, CompileError> {
        let span = self.expect_kind(&TokenKind::Test, "E0206", "expected 'test'")?.span;
        let name = match self.peek_kind().clone() {
            TokenKind::Str(s) => {
                self.advance();
                s
            }
            _ => {
                return Err(self
                    .error_here("E0206", "expected test name string after 'test'")
                    .with_hint("write: test \"my test\" { ... }"));
            }
        };
        let body = self.parse_block()?;
        Ok(TestDecl { name, body, span })
    }

    pub(super) fn parse_params(&mut self, self_ty: Option<&Type>) -> Result<Vec<Param>, CompileError> {
        Ok(self.parse_param_list(self_ty, false)?.0)
    }

    /// `= value` after a parameter.
    fn parse_default(&mut self, is_extern: bool) -> Result<Option<Expr>, CompileError> {
        if is_extern && self.check(&TokenKind::Eq) {
            return Err(self.error_here("E0205", "an 'extern fn' has no default arguments"));
        }
        if !self.eat(&TokenKind::Eq) {
            return Ok(None);
        }
        self.parse_expr().map(Some)
    }

    /// A trailing `...` marks a C variadic function.
    fn parse_param_list(&mut self, self_ty: Option<&Type>, is_extern: bool) -> Result<(Vec<Param>, bool), CompileError> {
        self.expect_kind(&TokenKind::LParen, "E0205", "expected '(' after function name")?;
        let mut params = Vec::new();
        let mut variadic = false;
        if !self.check(&TokenKind::RParen) {
            loop {
                if self.check(&TokenKind::Ellipsis) {
                    if !is_extern {
                        return Err(self.error_here("E0205", "'...' is only allowed in 'extern fn'"));
                    }
                    if params.is_empty() {
                        return Err(self.error_here("E0205", "C needs a named parameter before '...'"));
                    }
                    self.advance();
                    variadic = true;
                    break;
                }
                let p_span = self.peek().span;
                let is_owned = self.eat(&TokenKind::Own);
                let p_name = self.expect_ident("E0205", "expected parameter name")?;
                let p_ty = if p_name == "self" && !self.check(&TokenKind::Colon) {
                    if let Some(sty) = self_ty {
                        sty.clone()
                    } else {
                        return Err(self.error_here(
                            "E0205",
                            "'self' without type annotation is only valid inside an 'impl' block",
                        ));
                    }
                } else {
                    self.expect_kind(&TokenKind::Colon, "E0205", "expected ':' after parameter name")?;
                    self.parse_declared_type(false)?
                };
                let default = self.parse_default(is_extern)?;
                if default.is_none() && params.last().is_some_and(|p: &Param| p.default.is_some()) {
                    let message = format!("'{p_name}' needs a default value too, because the parameter before it has one");
                    return Err(CompileError::with_span("E0205", self.file, self.src, p_span, message));
                }
                params.push(Param {
                    name: p_name,
                    ty: p_ty,
                    is_owned,
                    default,
                    span: p_span,
                });
                if !self.eat(&TokenKind::Comma) || self.check(&TokenKind::RParen) {
                    break;
                }
            }
        }
        self.expect_kind(&TokenKind::RParen, "E0205", "expected ')' after parameters")?;
        Ok((params, variadic))
    }

    pub(super) fn parse_type(&mut self) -> Result<Type, CompileError> {
        self.nested(Self::parse_type_inner)
    }

    fn parse_type_inner(&mut self) -> Result<Type, CompileError> {
        let ty = if self.eat(&TokenKind::Star) {
            let inner = self.parse_type()?;
            return Ok(Type::Pointer(Box::new(inner)));
        } else if self.check(&TokenKind::Fn) || self.at_closure_type() {
            let is_closure = self.advance().kind != TokenKind::Fn;
            self.expect_kind(&TokenKind::LParen, "E0207", "expected '(' after 'fn' in function type")?;
            let mut params = Vec::new();
            if !self.check(&TokenKind::RParen) {
                loop {
                    params.push(self.parse_type()?);
                    if !self.eat(&TokenKind::Comma) || self.check(&TokenKind::RParen) {
                        break;
                    }
                }
            }
            self.expect_kind(&TokenKind::RParen, "E0207", "expected ')' in function type")?;
            self.expect_kind(&TokenKind::Arrow, "E0207", "expected '->' in function type")?;
            let ret = self.parse_type()?;
            let ret = Box::new(ret);
            return Ok(if is_closure { Type::Closure { params, ret } } else { Type::Fn { params, ret } });
        } else if self.eat(&TokenKind::LParen) {
            // `(fn(int) -> int)[]`: the brackets belong to the whole type.
            self.parse_paren_type()?
        } else {
            let name = self.expect_ident(
                "E0207",
                "expected type name (int, u64, i8 to i32, u8 to u32, float, f32, bool, str, ptr, void, *T, T[], or struct/enum name)",
            )?;
            match name.as_str() {
                "int" | "i64" => Type::Int,
                "u8" | "byte" => Type::U8,
                "float" | "f64" => Type::Float,
                "bool" => Type::Bool,
                "str" => Type::Str,
                "ptr" => Type::Ptr,
                "void" => Type::Void,
                other => {
                    let number = self.prelude.number(other);
                    if let Some(number) = number.filter(|_| !self.check(&TokenKind::Dot)) {
                        return self.slices_of(number);
                    }
                    let (mod_opt, base_name) = if self.eat(&TokenKind::Dot) {
                        let sname = self.expect_ident("E0207", "expected type name after '.'")?;
                        (Some(other.to_string()), sname)
                    } else {
                        (None, other.to_string())
                    };
                    if self.check(&TokenKind::Lt) {
                        let targs = self.parse_type_args()?;
                        Type::Generic(mod_opt, base_name, targs)
                    } else {
                        Type::Struct(mod_opt, base_name)
                    }
                }
            }
        };

        self.slices_of(ty)
    }

    fn slices_of(&mut self, mut ty: Type) -> Result<Type, CompileError> {
        // Slice suffix `T[]` (only when `[` is immediately followed by `]`)
        while self.check(&TokenKind::LBracket) && self.peek_next_kind() == Some(&TokenKind::RBracket)
        {
            self.advance();
            self.advance();
            self.wrap_node()?;
            ty = Type::Slice(Box::new(ty));
        }
        Ok(ty)
    }

    /// `closure(`: the word is an ordinary name everywhere else.
    fn at_closure_type(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(word) if word == "closure")
            && self.peek_next_kind() == Some(&TokenKind::LParen)
    }

    // Shared cursor helpers
    pub(super) fn peek(&self) -> &Token {
        &self.tokens[self.pos]
    }

    pub(super) fn peek_next_kind(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos + 1).map(|t| &t.kind)
    }

    pub(super) fn prev_span(&self) -> Span {
        if self.pos > 0 {
            self.tokens[self.pos - 1].span
        } else {
            Span::dummy()
        }
    }

    pub(super) fn slice_raw(&self, start: usize, end: usize) -> String {
        if start <= end && end <= self.src.len() {
            self.src[start..end].trim().to_string()
        } else {
            String::new()
        }
    }

    pub(super) fn peek_kind(&self) -> &TokenKind {
        if self.pending_gt { &TokenKind::Gt } else { &self.tokens[self.pos].kind }
    }

    pub(super) fn is_eof(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Eof)
    }

    pub(super) fn check(&self, kind: &TokenKind) -> bool {
        self.peek_kind() == kind
    }

    pub(super) fn advance(&mut self) -> &Token {
        if self.pending_gt {
            self.pending_gt = false;
            return &self.tokens[self.pos - 1];
        }
        let current = self.pos;
        if !self.is_eof() {
            self.pos += 1;
        }
        &self.tokens[current]
    }

    pub(super) fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.check(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    pub(super) fn expect_kind(
        &mut self,
        kind: &TokenKind,
        code: &'static str,
        msg: &str,
    ) -> Result<Token, CompileError> {
        if self.check(kind) {
            Ok(self.advance().clone())
        } else {
            Err(self.error_here(code, msg))
        }
    }

    /// The name of a field or method, which may be `new`: `Queue.new()`.
    pub(super) fn expect_member(&mut self, code: &'static str, msg: &str) -> Result<String, CompileError> {
        if self.eat(&TokenKind::New) {
            return Ok("new".to_string());
        }
        self.expect_ident(code, msg)
    }

    pub(super) fn expect_ident(
        &mut self,
        code: &'static str,
        msg: &str,
    ) -> Result<String, CompileError> {
        if let TokenKind::Ident(s) = self.peek_kind().clone() {
            self.advance();
            Ok(s)
        } else {
            Err(self.error_here(code, msg))
        }
    }

    pub(super) fn error_here(&self, code: &'static str, msg: &str) -> CompileError {
        if self.pending_gt {
            let s = self.prev_span();
            let extra = Span::new(s.start + 1, s.end, s.line, s.col + 1);
            return CompileError::with_span("E0228", self.file, self.src, extra, "unexpected '>'");
        }
        CompileError::with_span(code, self.file, self.src, self.peek().span, msg)
    }
}
