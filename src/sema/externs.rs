//! Signatures of `extern fn` and the conversions their arguments need.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{ExternFnDecl, Narrow, Type};
use crate::syntax::loader::LoadedModule;

use super::ir::EnumDef;
use super::types::{check_param_count, resolve_type, validate_value_type};
use super::FuncSig;

/// C functions with `...` that people declare with a fixed list, and how many
/// named parameters they have. Apple ARM64 passes the rest on the stack, so a
/// fixed declaration compiles and sends garbage.
const C_VARIADICS: &[(&str, usize)] = &[
    ("printf", 1), ("fprintf", 2), ("sprintf", 2), ("snprintf", 3), ("dprintf", 2), ("asprintf", 2),
    ("scanf", 1), ("fscanf", 2), ("sscanf", 2), ("open", 2), ("openat", 3), ("fcntl", 2), ("ioctl", 2),
    ("execl", 2), ("execle", 2), ("execlp", 2), ("syslog", 2), ("sem_open", 2), ("semctl", 3),
    ("curl_easy_setopt", 2), ("curl_easy_getinfo", 2), ("curl_multi_setopt", 2),
];

pub(super) fn extern_sig(
    module: &LoadedModule,
    ext: &ExternFnDecl,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
    c_structs: &HashSet<String>,
) -> Result<FuncSig, CompileError> {
    let err = |code, span, msg: String| CompileError::with_span(code, &module.display_name, &module.source, span, msg);
    let validate = |ty: &Type, span: Span| {
        if let Type::Enum(key, name) = ty {
            if enums.values().any(|e| e.canonical_key == *key && e.is_data) {
                return Err(err("E0301", span, format!("extern fn cannot pass or return data enum '{name}' by value")));
            }
        }
        match ty {
            Type::Struct(Some(m), name) if c_structs.contains(&format!("{m}::{name}")) => Ok(()),
            _ => validate_value_type(module, ty, span, true),
        }
    };
    let symbol = ext.link_name.as_deref().unwrap_or(&ext.name);
    if let Some(&(_, named)) = C_VARIADICS.iter().find(|(name, _)| *name == symbol) {
        if ext.params.len() > named || ext.variadic && ext.params.len() != named {
            return Err(err("E0323", ext.span, format!("C function '{symbol}' takes variable arguments after the first {named}"))
                .with_hint(format!("declare the first {named} and end the list with `...`")));
        }
    }

    check_param_count(module, &ext.name, &ext.params, ext.span)?;
    let mut params = Vec::new();
    for p in &ext.params {
        let ty = resolve_type(module, &p.ty, p.span, struct_exists, enums, true)?;
        if let Type::Fn { params, ret } = &ty {
            for t in params.iter().chain((**ret != Type::Void).then_some(&**ret)) {
                if matches!(t, Type::Fn { .. } | Type::Slice(_)) {
                    return Err(err("E0301", p.span, format!("C cannot pass or return '{t}' in a callback"))
                        .with_hint("use 'ptr'"));
                }
                validate(t, p.span)?;
            }
        } else {
            validate(&ty, p.span)?;
        }
        params.push((p.name.clone(), ty));
    }
    let ret = resolve_type(module, &ext.return_type, ext.span, struct_exists, enums, true)?;
    if matches!(ret, Type::Fn { .. }) {
        return Err(err("E0301", ext.span, "extern fn cannot return a function type".into()).with_hint("use 'ptr'"));
    }
    if ret != Type::Void {
        validate(&ret, ext.span)?;
    }
    Ok(FuncSig {
        key: format!("m{}::{}", module.id, ext.name),
        sym_name: format!("_{symbol}"),
        display_name: ext.name.clone(),
        param_owned: ext.params.iter().map(|p| p.is_owned).collect(),
        param_inferred_consumed: vec![false; params.len()],
        params,
        ret_is_i32: ret == Type::Narrow(Narrow::I32),
        return_type: as_value(&ret),
        is_extern: true,
        variadic: ext.variadic,
        has_contracts: !ext.requires.is_empty() || !ext.ensures.is_empty(),
        defaults: Default::default(),
        has_place: false,
    })
}

/// The type of the arguments and the result of an extern function: an `i32`
/// in its signature takes and gives an `int`. Where the program has or wants an
/// `i32` instead, the checker converts it, see `checker/narrow.rs`.
pub(crate) fn as_value(ty: &Type) -> Type {
    match ty {
        Type::Narrow(Narrow::I32) => Type::Int,
        Type::Fn { params, ret } => {
            Type::Fn { params: params.iter().map(as_value).collect(), ret: Box::new(as_value(ret)) }
        }
        other => other.clone(),
    }
}

impl FuncSig {
    /// The type that a declared parameter has in a call and in a contract.
    pub(super) fn value_type(&self, declared: &Type) -> Type {
        if self.is_extern { as_value(declared) } else { declared.clone() }
    }
}

/// C leaves the upper bits of these parameters undefined, so a QED function
/// that receives them needs an adapter.
pub(crate) fn is_narrow(ty: &Type) -> bool {
    matches!(ty, Type::Narrow(_) | Type::U8 | Type::Bool) && !ty.is_u64()
}
