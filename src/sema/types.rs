use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{Param, Type, TUPLE};
use crate::syntax::loader::LoadedModule;

use super::ir::EnumDef;

pub fn canonical_struct_key(mod_id: usize, name: &str) -> String {
    format!("m{}::{}", mod_id, name)
}

pub fn check_param_count(
    module: &LoadedModule,
    name: &str,
    params: &[Param],
    span: Span,
) -> Result<(), CompileError> {
    let mut int_count = 0;
    let mut flt_count = 0;
    for p in params {
        if p.ty == Type::Float {
            flt_count += 1;
        } else {
            int_count += 1;
        }
    }
    if int_count > 8 || flt_count > 8 {
        return Err(CompileError::with_span(
            "E0306",
            &module.display_name,
            &module.source,
            span,
            format!(
                "function '{}' exceeds ARM64 register argument limit (max 8 int/ptr and 8 float params)",
                name
            ),
        ));
    }
    Ok(())
}

pub fn validate_value_type(
    module: &LoadedModule,
    ty: &Type,
    span: Span,
    allow_i32: bool,
) -> Result<(), CompileError> {
    if *ty == Type::Void {
        return Err(CompileError::with_span(
            "E0301",
            &module.display_name,
            &module.source,
            span,
            "value cannot have type 'void'",
        ));
    }
    if *ty == Type::CInt32 && !allow_i32 {
        return Err(CompileError::with_span(
            "E0301",
            &module.display_name,
            &module.source,
            span,
            "'i32' is only allowed in 'extern fn' FFI signatures",
        )
        .with_hint(
            "use 'int' in QED code; 'i32' converts automatically when calling extern functions",
        ));
    }
    if let Type::Struct(_, name) = ty {
        if allow_i32 {
            return Err(CompileError::with_span(
                "E0301",
                &module.display_name,
                &module.source,
                span,
                format!(
                    "extern fn cannot pass or return aggregate struct '{}' by value",
                    name
                ),
            )
            .with_hint(format!("use a pointer '*{}' in extern fn signatures", name)));
        }
    }
    Ok(())
}

pub fn resolve_type(
    module: &LoadedModule,
    ty: &Type,
    span: Span,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
    allow_i32: bool,
) -> Result<Type, CompileError> {
    match ty {
        Type::Int
        | Type::U8
        | Type::Float
        | Type::Bool
        | Type::Str
        | Type::Ptr
        | Type::Void
        | Type::Null
        | Type::Enum(_, _) => Ok(ty.clone()),
        Type::CInt32 => {
            if !allow_i32 {
                return Err(CompileError::with_span(
                    "E0301",
                    &module.display_name,
                    &module.source,
                    span,
                    "'i32' is only valid in 'extern fn' signatures",
                )
                .with_hint("use 'int' instead"));
            }
            Ok(Type::CInt32)
        }
        Type::Slice(inner) => {
            let resolved_inner = resolve_type(module, inner, span, struct_exists, enums, false)?;
            validate_value_type(module, &resolved_inner, span, false)?;
            Ok(Type::Slice(Box::new(resolved_inner)))
        }
        Type::Pointer(inner) => {
            let resolved_inner = match inner.as_ref() {
                Type::Struct(mod_alias, sname) => {
                    resolve_named_type(module, mod_alias, sname, span, struct_exists, enums)?
                }
                other => resolve_type(module, other, span, struct_exists, enums, false)?,
            };
            if resolved_inner == Type::Void {
                return Err(CompileError::with_span(
                    "E0301",
                    &module.display_name,
                    &module.source,
                    span,
                    "use 'ptr' instead of '*void'",
                ));
            }
            Ok(Type::Pointer(Box::new(resolved_inner)))
        }
        Type::Struct(mod_alias, sname) => {
            resolve_named_type(module, mod_alias, sname, span, struct_exists, enums)
        }
        Type::Fn { params, ret } => {
            let mut rp = Vec::with_capacity(params.len());
            for p in params {
                let t = resolve_type(module, p, span, struct_exists, enums, allow_i32)?;
                validate_value_type(module, &t, span, allow_i32)?;
                rp.push(t);
            }
            let rt = resolve_type(module, ret, span, struct_exists, enums, allow_i32)?;
            if rt != Type::Void {
                validate_value_type(module, &rt, span, allow_i32)?;
            }
            Ok(Type::Fn { params: rp, ret: Box::new(rt) })
        }
        Type::Generic(_, name, _) if name.starts_with(TUPLE) => Err(CompileError::with_span(
            "E0301",
            &module.display_name,
            &module.source,
            span,
            "a C function cannot take or return a tuple",
        )
        .with_hint("pass the members one by one")),
        Type::Generic(_, name, _) => Err(CompileError::with_span(
            "E0322",
            &module.display_name,
            &module.source,
            span,
            format!("unexpanded generic type '{}'", name),
        )),
    }
}

fn resolve_named_type(
    module: &LoadedModule,
    mod_alias: &Option<String>,
    sname: &str,
    span: Span,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
) -> Result<Type, CompileError> {
    let target_mod = resolve_named_module(module, mod_alias, span)?;
    if struct_exists.contains_key(&(target_mod, sname.to_string())) {
        return Ok(Type::Struct(
            Some(format!("m{}", target_mod)),
            sname.to_string(),
        ));
    }
    if let Some(edef) = enums.get(&(target_mod, sname.to_string())) {
        return Ok(Type::Enum(
            edef.canonical_key.clone(),
            edef.display_name.clone(),
        ));
    }
    if mod_alias.is_none() {
        if let Some(&(imp_mod, _)) = module.imported_symbols.get(sname) {
            if struct_exists.contains_key(&(imp_mod, sname.to_string())) {
                return Ok(Type::Struct(
                    Some(format!("m{}", imp_mod)),
                    sname.to_string(),
                ));
            }
            if let Some(edef) = enums.get(&(imp_mod, sname.to_string())) {
                return Ok(Type::Enum(
                    edef.canonical_key.clone(),
                    edef.display_name.clone(),
                ));
            }
        }
    }
    let written = mod_alias.as_ref().map_or(sname.to_string(), |alias| format!("{alias}.{sname}"));
    if module.ast.interfaces.iter().any(|interface| interface.name == written) {
        let written = if written.starts_with("__m") { sname } else { &written };
        let message = format!("the interface '{written}' can only be a bound, because one of its methods uses 'Self'");
        return Err(CompileError::with_span("E0327", &module.display_name, &module.source, span, message)
            .with_hint(format!("use it as `fn name<T: {written}>(value: T)`")));
    }
    Err(CompileError::with_span(
        "E0307",
        &module.display_name,
        &module.source,
        span,
        format!("unknown type '{}'", sname),
    )
    .with_hint("valid primitive types: int, u8, float, bool, str, ptr, void"))
}

fn resolve_named_module(
    module: &LoadedModule,
    mod_alias: &Option<String>,
    span: Span,
) -> Result<usize, CompileError> {
    match mod_alias {
        None => Ok(module.id),
        Some(alias) => {
            if let Some(id) = alias.strip_prefix("__m").and_then(|s| s.parse::<usize>().ok()) {
                return Ok(id);
            }
            module.imports.get(alias).copied().ok_or_else(|| {
                CompileError::with_span(
                    "E0307",
                    &module.display_name,
                    &module.source,
                    span,
                    format!("unknown imported module '{}'", alias),
                )
            })
        }
    }
}
