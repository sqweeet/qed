use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{Param, Type};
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
        return Err(CompileError::with_span(
            "E0301",
            &module.display_name,
            &module.source,
            span,
            format!(
                "structs must be passed by pointer '*{}', not by value '{}'",
                name, name
            ),
        )
        .with_hint(format!("change type to '*{}'", name)));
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
                    let target_mod = resolve_named_module(module, mod_alias, span)?;
                    if struct_exists.contains_key(&(target_mod, sname.clone())) {
                        Type::Struct(Some(format!("m{}", target_mod)), sname.clone())
                    } else if let Some(edef) = enums.get(&(target_mod, sname.clone())) {
                        Type::Enum(edef.canonical_key.clone(), edef.display_name.clone())
                    } else {
                        return Err(CompileError::with_span(
                            "E0307",
                            &module.display_name,
                            &module.source,
                            span,
                            format!("unknown type '{}'", sname),
                        ));
                    }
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
            let target_mod = resolve_named_module(module, mod_alias, span)?;
            if struct_exists.contains_key(&(target_mod, sname.clone())) {
                Ok(Type::Struct(Some(format!("m{}", target_mod)), sname.clone()))
            } else if let Some(edef) = enums.get(&(target_mod, sname.clone())) {
                Ok(Type::Enum(
                    edef.canonical_key.clone(),
                    edef.display_name.clone(),
                ))
            } else {
                Err(CompileError::with_span(
                    "E0307",
                    &module.display_name,
                    &module.source,
                    span,
                    format!("unknown type '{}'", sname),
                )
                .with_hint("valid primitive types: int, u8, float, bool, str, ptr, void"))
            }
        }
        Type::Generic(_, name, _) => Err(CompileError::with_span(
            "E0322",
            &module.display_name,
            &module.source,
            span,
            format!("unexpanded generic type '{}'", name),
        )),
    }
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
