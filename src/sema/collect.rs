use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{BinOp, ContractClause, Expr, ExprKind, Stmt, Type, UnaryOp};
use crate::syntax::loader::{LoadedModule, Program};

use super::checker::FnChecker;
use super::ir::{ConstVal, EnumDef, StructLayout, TContract, TFuncRef};
use super::types::{canonical_struct_key, check_param_count, resolve_type, validate_value_type};
use super::FuncSig;

pub(crate) fn collect_enums(
    program: &Program,
    struct_exists: &HashMap<(usize, String), Span>,
) -> Result<HashMap<(usize, String), EnumDef>, CompileError> {
    let mut enums: HashMap<(usize, String), EnumDef> = HashMap::new();
    // First pass: register names/tags and keep raw payload type syntax.
    let mut raw_payloads: Vec<(usize, String, Vec<Option<Type>>)> = Vec::new();
    for module in &program.modules {
        for ed in &module.ast.enums {
            if enums.contains_key(&(module.id, ed.name.clone())) {
                return Err(CompileError::with_span(
                    "E0300",
                    &module.display_name,
                    &module.source,
                    ed.span,
                    format!("duplicate enum '{}'", ed.name),
                ));
            }
            if ed.variants.is_empty() {
                return Err(CompileError::with_span(
                    "E0300",
                    &module.display_name,
                    &module.source,
                    ed.span,
                    format!("enum '{}' must have at least one variant", ed.name),
                ));
            }
            let mut next_val = 0i64;
            let mut variants = Vec::new();
            let mut seen = HashMap::new();
            let mut is_data = false;
            let mut raw_ps = Vec::new();
            for v in &ed.variants {
                if seen.insert(v.name.clone(), ()).is_some() {
                    return Err(CompileError::with_span(
                        "E0300",
                        &module.display_name,
                        &module.source,
                        v.span,
                        format!("duplicate variant '{}' in enum '{}'", v.name, ed.name),
                    ));
                }
                let val = v.value.unwrap_or(next_val);
                next_val = val.wrapping_add(1);
                variants.push((v.name.clone(), val));
                if v.payload.is_some() {
                    is_data = true;
                }
                raw_ps.push(v.payload.clone());
            }
            let key = canonical_struct_key(module.id, &ed.name);
            let disp = ed.display_name.clone().unwrap_or_else(|| ed.name.clone());
            enums.insert(
                (module.id, ed.name.clone()),
                EnumDef {
                    canonical_key: key,
                    display_name: disp,
                    variants,
                    payloads: Vec::new(),
                    is_data,
                },
            );
            raw_payloads.push((module.id, ed.name.clone(), raw_ps));
        }
    }
    // Second pass: resolve payload types now that all enum names are visible.
    for module in &program.modules {
        for (mid, ename, raw_ps) in &raw_payloads {
            if *mid != module.id {
                continue;
            }
            let mut resolved = Vec::with_capacity(raw_ps.len());
            for (idx, raw) in raw_ps.iter().enumerate() {
                if let Some(ty) = raw {
                    let r = resolve_type(
                        module,
                        ty,
                        module.ast.enums.iter().find(|e| &e.name == ename).map(|e| e.variants[idx].span).unwrap_or(Span::dummy()),
                        struct_exists,
                        &enums,
                        false,
                    )?;
                    validate_value_type(module, &r, Span::dummy(), false)?;
                    resolved.push(Some(r));
                } else {
                    resolved.push(None);
                }
            }
            if let Some(edef) = enums.get_mut(&(*mid, ename.clone())) {
                edef.payloads = resolved;
            }
        }
    }
    Ok(enums)
}

pub(crate) fn collect_consts(
    program: &Program,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
) -> Result<HashMap<(usize, String), ConstVal>, CompileError> {
    let mut consts = HashMap::new();
    for module in program.modules.iter().rev() {
        for cd in &module.ast.consts {
            if consts.contains_key(&(module.id, cd.name.clone())) {
                return Err(CompileError::with_span(
                    "E0300",
                    &module.display_name,
                    &module.source,
                    cd.span,
                    format!("duplicate const '{}'", cd.name),
                ));
            }
            let mut val = eval_const_expr(module, &cd.value, &consts)?;
            if let Some(raw_ty) = &cd.ty {
                let expected = resolve_type(module, raw_ty, cd.span, struct_exists, enums, false)?;
                if expected == Type::U8 {
                    if let ConstVal::Int(n) = val {
                        val = ConstVal::U8((n & 0xFF) as u8);
                    }
                }
                if val.ty() != expected {
                    return Err(CompileError::with_span(
                        "E0301",
                        &module.display_name,
                        &module.source,
                        cd.value.span,
                        format!(
                            "const '{}' expects '{}', found '{}'",
                            cd.name,
                            expected,
                            val.ty()
                        ),
                    ));
                }
            }
            consts.insert((module.id, cd.name.clone()), val);
        }
    }
    Ok(consts)
}

fn eval_const_expr(
    module: &LoadedModule,
    expr: &Expr,
    consts: &HashMap<(usize, String), ConstVal>,
) -> Result<ConstVal, CompileError> {
    match &expr.kind {
        ExprKind::IntLit(v) => Ok(ConstVal::Int(*v)),
        ExprKind::FloatLit(v) => Ok(ConstVal::Float(*v)),
        ExprKind::BoolLit(b) => Ok(ConstVal::Bool(*b)),
        ExprKind::StrLit(s) => Ok(ConstVal::Str(s.clone())),
        ExprKind::Var(name) => {
            if let Some(cv) = consts.get(&(module.id, name.clone())) {
                return Ok(cv.clone());
            }
            if let Some(&(target_mod, _)) = module.imported_symbols.get(name) {
                if let Some(cv) = consts.get(&(target_mod, name.clone())) {
                    return Ok(cv.clone());
                }
            }
            Err(CompileError::with_span(
                "E0320",
                &module.display_name,
                &module.source,
                expr.span,
                format!("unknown constant '{}' in const expression", name),
            ))
        }
        ExprKind::FieldAccess { base, field } => {
            if let ExprKind::Var(alias) = &base.kind {
                if let Some(&target_mod) = module.imports.get(alias) {
                    if let Some(cv) = consts.get(&(target_mod, field.clone())) {
                        return Ok(cv.clone());
                    }
                }
            }
            Err(CompileError::with_span(
                "E0320",
                &module.display_name,
                &module.source,
                expr.span,
                "const value must be a compile-time constant expression",
            ))
        }
        ExprKind::Unary { op, expr: inner } => {
            let v = eval_const_expr(module, inner, consts)?;
            match (op, v) {
                (UnaryOp::Neg, ConstVal::Int(n)) => Ok(ConstVal::Int(n.wrapping_neg())),
                (UnaryOp::Neg, ConstVal::Float(f)) => Ok(ConstVal::Float(-f)),
                (UnaryOp::BitNot, ConstVal::Int(n)) => Ok(ConstVal::Int(!n)),
                (UnaryOp::Not, ConstVal::Bool(b)) => Ok(ConstVal::Bool(!b)),
                _ => Err(CompileError::with_span(
                    "E0320",
                    &module.display_name,
                    &module.source,
                    expr.span,
                    "invalid unary operator in const expression",
                )),
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let lv = eval_const_expr(module, lhs, consts)?;
            let rv = eval_const_expr(module, rhs, consts)?;
            match (lv, rv) {
                (ConstVal::Int(a), ConstVal::Int(b)) => match op {
                    BinOp::Add => Ok(ConstVal::Int(a.wrapping_add(b))),
                    BinOp::Sub => Ok(ConstVal::Int(a.wrapping_sub(b))),
                    BinOp::Mul => Ok(ConstVal::Int(a.wrapping_mul(b))),
                    BinOp::Div if b != 0 => Ok(ConstVal::Int(a.wrapping_div(b))),
                    BinOp::Mod if b != 0 => Ok(ConstVal::Int(a.wrapping_rem(b))),
                    BinOp::BitAnd => Ok(ConstVal::Int(a & b)),
                    BinOp::BitOr => Ok(ConstVal::Int(a | b)),
                    BinOp::BitXor => Ok(ConstVal::Int(a ^ b)),
                    BinOp::Shl => Ok(ConstVal::Int(a.wrapping_shl(b as u32))),
                    BinOp::Shr => Ok(ConstVal::Int(a.wrapping_shr(b as u32))),
                    _ => Err(CompileError::with_span(
                        "E0320",
                        &module.display_name,
                        &module.source,
                        expr.span,
                        "unsupported binary operator in const expression",
                    )),
                },
                (ConstVal::Float(a), ConstVal::Float(b)) => match op {
                    BinOp::Add => Ok(ConstVal::Float(a + b)),
                    BinOp::Sub => Ok(ConstVal::Float(a - b)),
                    BinOp::Mul => Ok(ConstVal::Float(a * b)),
                    BinOp::Div => Ok(ConstVal::Float(a / b)),
                    _ => Err(CompileError::with_span(
                        "E0320",
                        &module.display_name,
                        &module.source,
                        expr.span,
                        "unsupported float operator in const expression",
                    )),
                },
                _ => Err(CompileError::with_span(
                    "E0320",
                    &module.display_name,
                    &module.source,
                    expr.span,
                    "type mismatch in const expression",
                )),
            }
        }
        _ => Err(CompileError::with_span(
            "E0320",
            &module.display_name,
            &module.source,
            expr.span,
            "const value must be a compile-time constant expression",
        )),
    }
}

pub(crate) fn collect_struct_names(
    program: &Program,
) -> Result<HashMap<(usize, String), Span>, CompileError> {
    let mut struct_exists = HashMap::new();
    for module in &program.modules {
        for sd in &module.ast.structs {
            if struct_exists.contains_key(&(module.id, sd.name.clone())) {
                return Err(CompileError::with_span(
                    "E0300",
                    &module.display_name,
                    &module.source,
                    sd.span,
                    format!("duplicate struct '{}'", sd.name),
                ));
            }
            struct_exists.insert((module.id, sd.name.clone()), sd.span);
        }
    }
    Ok(struct_exists)
}

pub(crate) fn build_struct_layouts(
    program: &Program,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
) -> Result<HashMap<String, StructLayout>, CompileError> {
    struct RawStruct {
        display_name: String,
        source: String,
        struct_name: String,
        span: Span,
        fields: Vec<(String, Type, bool)>,
        is_std_vec: bool,
    }

    let mut raw: HashMap<String, RawStruct> = HashMap::new();
    for module in &program.modules {
        let path_str = module.path.to_string_lossy().replace('\\', "/");
        let is_std_vec_module = path_str.ends_with("/std/vec.qed") || path_str == "std/vec.qed";
        for sd in &module.ast.structs {
            let mut fields = Vec::new();
            let mut seen = HashMap::new();
            for f in sd.fields.iter() {
                if seen.insert(f.name.clone(), ()).is_some() {
                    return Err(CompileError::with_span(
                        "E0300",
                        &module.display_name,
                        &module.source,
                        f.span,
                        format!("duplicate field '{}' in struct '{}'", f.name, sd.name),
                    ));
                }
                let resolved = resolve_type(module, &f.ty, f.span, struct_exists, enums, false)?;
                if resolved == Type::Void {
                    return Err(CompileError::with_span(
                        "E0301",
                        &module.display_name,
                        &module.source,
                        f.span,
                        format!("invalid field type 'void' in struct '{}'", sd.name),
                    )
                    .with_hint("field cannot have type 'void'"));
                }
                fields.push((f.name.clone(), resolved, f.is_owned));
            }
            let key = canonical_struct_key(module.id, &sd.name);
            raw.insert(
                key,
                RawStruct {
                    display_name: module.display_name.clone(),
                    source: module.source.clone(),
                    struct_name: sd.name.clone(),
                    span: sd.span,
                    fields,
                    is_std_vec: is_std_vec_module,
                },
            );
        }
    }

    struct Computed {
        size_bytes: usize,
        fields: Vec<(String, Type, usize)>,
        owned_fields: Vec<(usize, Type)>,
        live_elems: Option<(usize, usize, Type)>,
    }

    fn resolve_one(
        key: &str,
        raw: &HashMap<String, RawStruct>,
        memo: &mut HashMap<String, Computed>,
        visiting: &mut Vec<String>,
    ) -> Result<usize, CompileError> {
        if let Some(v) = memo.get(key) {
            return Ok(v.size_bytes);
        }
        if visiting.iter().any(|k| k == key) {
            let r = &raw[key];
            return Err(CompileError::with_span(
                "E0301",
                &r.display_name,
                &r.source,
                r.span,
                format!(
                    "recursive by-value struct '{}' has infinite size",
                    r.struct_name
                ),
            )
            .with_hint("break the cycle with a pointer field (`*T`) instead of an inline value"));
        }
        let r = &raw[key];
        visiting.push(key.to_string());
        let mut offset = 0usize;
        let mut fields_out = Vec::new();
        let mut owned_out = Vec::new();
        for (name, ty, is_owned) in &r.fields {
            let sz = match ty {
                Type::Struct(Some(m), sname) => {
                    let fkey = format!("{}::{}", m, sname);
                    if raw.contains_key(&fkey) {
                        resolve_one(&fkey, raw, memo, visiting)?
                    } else {
                        8
                    }
                }
                _ => 8,
            };
            fields_out.push((name.clone(), ty.clone(), offset));
            if *is_owned || matches!(ty, Type::Slice(_)) {
                owned_out.push((offset, ty.clone()));
            }
            offset = offset.checked_add(sz).ok_or_else(|| {
                CompileError::with_span(
                    "E0301",
                    &r.display_name,
                    &r.source,
                    r.span,
                    format!("struct '{}' size overflows", r.struct_name),
                )
            })?;
        }
        visiting.pop();
        let size_bytes = offset.max(8);
        let live_elems = if r.is_std_vec {
            let data_off = fields_out
                .iter()
                .find(|(n, _, _)| n == "data")
                .and_then(|(_, ty, off)| match ty {
                    Type::Pointer(elem) => Some((*off, (**elem).clone())),
                    _ => None,
                });
            let len_off = fields_out
                .iter()
                .find(|(n, _, _)| n == "len")
                .map(|(_, _, off)| *off);
            match (data_off, len_off) {
                (Some((d, elem)), Some(l)) => Some((d, l, elem)),
                _ => None,
            }
        } else {
            None
        };
        memo.insert(
            key.to_string(),
            Computed {
                size_bytes,
                fields: fields_out,
                owned_fields: owned_out,
                live_elems,
            },
        );
        Ok(size_bytes)
    }

    let keys: Vec<String> = raw.keys().cloned().collect();
    let mut computed: HashMap<String, Computed> = HashMap::new();
    for key in &keys {
        let mut visiting = Vec::new();
        resolve_one(key, &raw, &mut computed, &mut visiting)?;
    }

    let mut layouts: HashMap<String, StructLayout> = HashMap::new();
    // Copyability: a value struct is copyable only if it has no owning fields and
    // all inline struct fields are copyable.
    let mut copyable: HashMap<String, bool> = HashMap::new();
    fn is_copyable_key(
        key: &str,
        computed: &HashMap<String, Computed>,
        memo: &mut HashMap<String, bool>,
        visiting: &mut Vec<String>,
    ) -> bool {
        if let Some(v) = memo.get(key) {
            return *v;
        }
        if visiting.iter().any(|k| k == key) {
            return false;
        }
        let Some(c) = computed.get(key) else { return false };
        if !c.owned_fields.is_empty() {
            memo.insert(key.to_string(), false);
            return false;
        }
        visiting.push(key.to_string());
        let mut ok = true;
        for (_, ty, _) in &c.fields {
            if let Type::Struct(Some(m), sname) = ty {
                let fkey = format!("{}::{}", m, sname);
                if computed.contains_key(&fkey)
                    && !is_copyable_key(&fkey, computed, memo, visiting)
                {
                    ok = false;
                    break;
                }
            }
        }
        visiting.pop();
        memo.insert(key.to_string(), ok);
        ok
    }
    for key in &keys {
        let mut visiting = Vec::new();
        let ok = is_copyable_key(key, &computed, &mut copyable, &mut visiting);
        copyable.insert(key.clone(), ok);
    }

    for key in keys {
        let r = &raw[&key];
        let c = &computed[&key];
        let is_std_map_module = r.display_name.ends_with("map.qed")
            && (r.source.contains("hash_str_key") || r.struct_name.starts_with("Map"));
        let map_drop = if is_std_map_module && r.struct_name.starts_with("Map") {
            let off_of = |n: &str| c.fields.iter().find(|(fname, _, _)| fname == n).map(|(_, _, o)| *o);
            let ptr_inner = |n: &str| c.fields.iter().find(|(fname, _, _)| fname == n).and_then(|(_, ty, _)| match ty {
                Type::Pointer(inner) => Some((**inner).clone()),
                _ => None,
            });
            match (off_of("keys"), off_of("vals"), off_of("states"), off_of("cap"), ptr_inner("keys"), ptr_inner("vals")) {
                (Some(k), Some(v), Some(st), Some(cap), Some(kt), Some(vt)) => Some((k, v, st, cap, kt, vt)),
                _ => None,
            }
        } else {
            None
        };
        layouts.insert(
            key.clone(),
            StructLayout {
                canonical_key: key.clone(),
                display_name: r.struct_name.clone(),
                fields: c.fields.clone(),
                owned_fields: c.owned_fields.clone(),
                size_bytes: c.size_bytes,
                live_elems: c.live_elems.clone(),
                is_copyable: copyable.get(&key).copied().unwrap_or(false),
                is_data_enum: false,
                enum_variants: Vec::new(),
                map_drop,
            },
        );
    }
    // Synthetic layout entries for data-carrying enums: tag at offset 0,
    // payload storage at offset 8 sized for the largest variant.
    let enum_by_key: HashMap<String, EnumDef> = enums
        .values()
        .map(|e| (e.canonical_key.clone(), e.clone()))
        .collect();
    fn enum_size(
        key: &str,
        enum_by_key: &HashMap<String, EnumDef>,
        layouts: &HashMap<String, StructLayout>,
        memo: &mut HashMap<String, usize>,
        visiting: &mut Vec<String>,
    ) -> Result<usize, CompileError> {
        if let Some(v) = memo.get(key) {
            return Ok(*v);
        }
        if visiting.iter().any(|k| k == key) {
            return Err(CompileError::new(
                "E0301",
                key,
                format!("recursive data enum '{}' has infinite size", key),
            ));
        }
        let Some(edef) = enum_by_key.get(key) else {
            return Ok(8);
        };
        if !edef.is_data {
            return Ok(8);
        }
        visiting.push(key.to_string());
        let mut max_payload = 0usize;
        for p in &edef.payloads {
            if let Some(ty) = p {
                let sz = match ty {
                    Type::Struct(Some(m), name) => layouts
                        .get(&format!("{}::{}", m, name))
                        .map(|l| l.size_bytes)
                        .unwrap_or(8),
                    Type::Enum(k, _) => enum_size(k, enum_by_key, layouts, memo, visiting)?,
                    _ => 8,
                };
                max_payload = max_payload.max(sz);
            }
        }
        visiting.pop();
        let size = 8 + max_payload;
        memo.insert(key.to_string(), size);
        Ok(size)
    }
    let mut enum_sizes: HashMap<String, usize> = HashMap::new();
    for edef in enum_by_key.values() {
        if edef.is_data {
            let mut visiting = Vec::new();
            let size = enum_size(
                &edef.canonical_key,
                &enum_by_key,
                &layouts,
                &mut enum_sizes,
                &mut visiting,
            )?;
            layouts.insert(
                edef.canonical_key.clone(),
                StructLayout {
                    canonical_key: edef.canonical_key.clone(),
                    display_name: edef.display_name.clone(),
                    fields: vec![
                        ("__tag".to_string(), Type::Int, 0),
                        ("__payload".to_string(), Type::Int, 8),
                    ],
                    owned_fields: Vec::new(),
                    size_bytes: size,
                    live_elems: None,
                    is_copyable: true,
                    is_data_enum: true,
                    enum_variants: edef
                        .variants
                        .iter()
                        .enumerate()
                        .map(|(i, (_, tag))| (*tag, edef.payloads.get(i).cloned().flatten()))
                        .collect(),
                    map_drop: None,
                },
            );
        }
    }
    Ok(layouts)
}

fn ast_block_frees_var(block: &crate::syntax::ast::Block, pname: &str) -> bool {
    fn expr_frees_var(e: &Expr, pname: &str) -> bool {
        match &e.kind {
            ExprKind::Call { module: None, name, args, .. } => {
                (name == "free"
                    && args.len() == 1
                    && matches!(&args[0].kind, ExprKind::Var(v) if v == pname))
                    || args.iter().any(|a| expr_frees_var(a, pname))
            }
            ExprKind::MethodCall { base, args, .. } => {
                expr_frees_var(base, pname) || args.iter().any(|a| expr_frees_var(a, pname))
            }
            ExprKind::Unary { expr: i, .. } | ExprKind::Cast { expr: i, .. } | ExprKind::Move(i) => {
                expr_frees_var(i, pname)
            }
            ExprKind::Binary { lhs, rhs, .. } => {
                expr_frees_var(lhs, pname) || expr_frees_var(rhs, pname)
            }
            ExprKind::Index { base, index } => {
                expr_frees_var(base, pname) || expr_frees_var(index, pname)
            }
            ExprKind::ArrayLit { elems } => elems.iter().any(|e| expr_frees_var(e, pname)),
            ExprKind::NewStruct { fields, .. } => fields.iter().any(|(_, e, _)| expr_frees_var(e, pname)),
            ExprKind::FormatStr { parts } => parts.iter().any(|p| match p {
                crate::syntax::ast::FmtPart::Expr(e) => expr_frees_var(e, pname),
                _ => false,
            }),
            _ => false,
        }
    }
    fn stmt_frees_var(s: &Stmt, pname: &str) -> bool {
        match s {
            Stmt::Let { init, .. } => expr_frees_var(init, pname),
            Stmt::Assign { value, .. } => expr_frees_var(value, pname),
            Stmt::Expr { expr, .. } => expr_frees_var(expr, pname),
            Stmt::Return { value: Some(v), .. } => expr_frees_var(v, pname),
            Stmt::If { cond, then_block, else_branch, .. } => {
                expr_frees_var(cond, pname)
                    || ast_block_frees_var(then_block, pname)
                    || match else_branch {
                        Some(crate::syntax::ast::ElseBranch::Else(b)) => ast_block_frees_var(b, pname),
                        Some(crate::syntax::ast::ElseBranch::ElseIf(st)) => stmt_frees_var(st, pname),
                        None => false,
                    }
            }
            Stmt::While { cond, body, .. } => {
                expr_frees_var(cond, pname) || ast_block_frees_var(body, pname)
            }
            Stmt::For { init, cond, step, body, .. } => {
                init.as_deref().map(|s| stmt_frees_var(s, pname)).unwrap_or(false)
                    || cond.as_ref().map(|c| expr_frees_var(c, pname)).unwrap_or(false)
                    || step.as_deref().map(|s| stmt_frees_var(s, pname)).unwrap_or(false)
                    || ast_block_frees_var(body, pname)
            }
            Stmt::ForRange { start, end, body, .. } => {
                expr_frees_var(start, pname)
                    || expr_frees_var(end, pname)
                    || ast_block_frees_var(body, pname)
            }
            Stmt::ForIn { iter, body, .. } => {
                expr_frees_var(iter, pname) || ast_block_frees_var(body, pname)
            }
            Stmt::Block(b) => ast_block_frees_var(b, pname),
            Stmt::Arena { body, .. } => ast_block_frees_var(body, pname),
            Stmt::Defer { stmt: inner, .. } => stmt_frees_var(inner, pname),
            Stmt::Match { scrutinee, arms, .. } => {
                expr_frees_var(scrutinee, pname)
                    || arms.iter().any(|a| ast_block_frees_var(&a.body, pname))
            }
            Stmt::Prove { cond, .. } => expr_frees_var(cond, pname),
            _ => false,
        }
    }
    block.stmts.iter().any(|s| stmt_frees_var(s, pname))
}

pub(crate) fn collect_function_sigs(
    program: &Program,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
) -> Result<Vec<HashMap<String, FuncSig>>, CompileError> {
    let mut sigs = Vec::with_capacity(program.modules.len());
    for module in &program.modules {
        let mut mod_sigs = HashMap::new();

        for ext in &module.ast.externs {
            if mod_sigs.contains_key(&ext.name) {
                return Err(CompileError::with_span(
                    "E0302",
                    &module.display_name,
                    &module.source,
                    ext.span,
                    format!("duplicate function '{}'", ext.name),
                ));
            }
            check_param_count(module, &ext.name, &ext.params, ext.span)?;
            let mut params = Vec::new();
            let mut param_owned = Vec::new();
            for p in &ext.params {
                let ty = resolve_type(module, &p.ty, p.span, struct_exists, enums, true)?;
                validate_value_type(module, &ty, p.span, true)?;
                params.push((p.name.clone(), ty));
                param_owned.push(p.is_owned);
            }
            let ret_raw =
                resolve_type(module, &ext.return_type, ext.span, struct_exists, enums, true)?;
            let (return_type, ret_is_i32) = if ret_raw == Type::CInt32 {
                (Type::Int, true)
            } else {
                if ret_raw != Type::Void {
                    validate_value_type(module, &ret_raw, ext.span, true)?;
                }
                (ret_raw, false)
            };
            let raw_sym = ext.link_name.as_deref().unwrap_or(&ext.name);
            let inferred_consumed = vec![false; ext.params.len()];
            mod_sigs.insert(
                ext.name.clone(),
                FuncSig {
                    key: format!("m{}::{}", module.id, ext.name),
                    sym_name: format!("_{}", raw_sym),
                    display_name: ext.name.clone(),
                    params,
                    param_owned,
                    return_type,
                    ret_is_i32,
                    has_contracts: !ext.requires.is_empty() || !ext.ensures.is_empty(),
                    param_inferred_consumed: inferred_consumed,
                },
            );
        }

        for func in &module.ast.functions {
            if mod_sigs.contains_key(&func.name) {
                return Err(CompileError::with_span(
                    "E0302",
                    &module.display_name,
                    &module.source,
                    func.span,
                    format!("duplicate function '{}'", func.name),
                ));
            }
            check_param_count(module, &func.name, &func.params, func.span)?;
            let mut params = Vec::new();
            let mut param_owned = Vec::new();
            let mut seen_p = HashMap::new();
            for p in &func.params {
                if seen_p.insert(p.name.clone(), ()).is_some() {
                    return Err(CompileError::with_span(
                        "E0302",
                        &module.display_name,
                        &module.source,
                        p.span,
                        format!("duplicate parameter name '{}'", p.name),
                    ));
                }
                let ty = resolve_type(module, &p.ty, p.span, struct_exists, enums, false)?;
                validate_value_type(module, &ty, p.span, false)?;
                params.push((p.name.clone(), ty));
                param_owned.push(p.is_owned);
            }
            let return_type =
                resolve_type(module, &func.return_type, func.span, struct_exists, enums, false)?;
            if return_type != Type::Void {
                validate_value_type(module, &return_type, func.span, false)?;
            }

            let is_entry_main = module.id == 0 && func.name == "main";
            if is_entry_main {
                let valid_params = params.is_empty()
                    || (params.len() == 2
                        && params[0].1 == Type::Int
                        && params[1].1 == Type::Pointer(Box::new(Type::Str)));
                if !valid_params {
                    return Err(CompileError::with_span(
                        "E0303",
                        &module.display_name,
                        &module.source,
                        func.span,
                        "'main' must take either () or (argc: int, argv: *str)",
                    ));
                }
                if return_type != Type::Int && return_type != Type::Void {
                    return Err(CompileError::with_span(
                        "E0303",
                        &module.display_name,
                        &module.source,
                        func.span,
                        "'main' function must return 'int' or 'void'",
                    ));
                }
            }

            let sym_name = if is_entry_main {
                "_main".to_string()
            } else {
                format!("_{}__{}", module.sym_prefix, func.name)
            };
            let pretty_fn = demangle_impl_name(&func.name);
            let display_name = if module.id == 0 {
                pretty_fn
            } else {
                format!(
                    "{}.{}",
                    module.display_name.trim_end_matches(".qed"),
                    pretty_fn
                )
            };
            let inferred_consumed: Vec<bool> = func
                .params
                .iter()
                .map(|p| ast_block_frees_var(&func.body, &p.name))
                .collect();
            mod_sigs.insert(
                func.name.clone(),
                FuncSig {
                    key: format!("m{}::{}", module.id, func.name),
                    sym_name,
                    display_name,
                    params,
                    param_owned,
                    return_type,
                    ret_is_i32: false,
                    has_contracts: !func.requires.is_empty() || !func.ensures.is_empty(),
                    param_inferred_consumed: inferred_consumed,
                },
            );
        }
        sigs.push(mod_sigs);
    }
    Ok(sigs)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_func_registry(
    program: &Program,
    sigs: &[HashMap<String, FuncSig>],
    struct_exists: &HashMap<(usize, String), Span>,
    struct_layouts: &HashMap<String, StructLayout>,
    enums: &HashMap<(usize, String), EnumDef>,
    consts: &HashMap<(usize, String), ConstVal>,
) -> Result<HashMap<String, TFuncRef>, CompileError> {
    let mut registry = HashMap::new();
    for module in &program.modules {
        for ext in &module.ast.externs {
            let sig = &sigs[module.id][&ext.name];
            let (req, ens, res_slot) = check_contracts(
                module,
                sigs,
                struct_exists,
                struct_layouts,
                enums,
                consts,
                &sig.params,
                &sig.return_type,
                &ext.requires,
                &ext.ensures,
            )?;
            registry.insert(
                sig.key.clone(),
                TFuncRef {
                    is_extern: true,
                    target_sym: sig.sym_name.clone(),
                    display_name: sig.display_name.clone(),
                    param_types: sig.params.iter().map(|(_, t)| t.clone()).collect(),
                    param_names: sig.params.iter().map(|(n, _)| n.clone()).collect(),
                    param_owned: sig.param_owned.clone(),
                    return_type: sig.return_type.clone(),
                    ret_is_i32: sig.ret_is_i32,
                    requires: req,
                    ensures: ens,
                    result_slot: res_slot,
                },
            );
        }
        for func in &module.ast.functions {
            let sig = &sigs[module.id][&func.name];
            let (req, ens, res_slot) = check_contracts(
                module,
                sigs,
                struct_exists,
                struct_layouts,
                enums,
                consts,
                &sig.params,
                &sig.return_type,
                &func.requires,
                &func.ensures,
            )?;
            registry.insert(
                sig.key.clone(),
                TFuncRef {
                    is_extern: false,
                    target_sym: sig.sym_name.clone(),
                    display_name: sig.display_name.clone(),
                    param_types: sig.params.iter().map(|(_, t)| t.clone()).collect(),
                    param_names: sig.params.iter().map(|(n, _)| n.clone()).collect(),
                    param_owned: sig.param_owned.clone(),
                    return_type: sig.return_type.clone(),
                    ret_is_i32: false,
                    requires: req,
                    ensures: ens,
                    result_slot: res_slot,
                },
            );
        }
    }
    Ok(registry)
}

#[allow(clippy::too_many_arguments)]
fn check_contracts(
    module: &LoadedModule,
    sigs: &[HashMap<String, FuncSig>],
    struct_exists: &HashMap<(usize, String), Span>,
    struct_layouts: &HashMap<String, StructLayout>,
    enums: &HashMap<(usize, String), EnumDef>,
    consts: &HashMap<(usize, String), ConstVal>,
    params: &[(String, Type)],
    return_type: &Type,
    requires: &[ContractClause],
    ensures: &[ContractClause],
) -> Result<(Vec<TContract>, Vec<TContract>, Option<usize>), CompileError> {
    let mut checker = FnChecker::new(
        module,
        sigs,
        struct_exists,
        struct_layouts,
        enums,
        consts,
        return_type.clone(),
    );
    for (pname, pty) in params {
        let pty_norm = if *pty == Type::CInt32 {
            Type::Int
        } else {
            pty.clone()
        };
        checker.declare_var(pname, pty_norm, Span::dummy())?;
    }

    let mut treq = Vec::new();
    for c in requires {
        let te = checker.check_expr(&c.expr)?;
        if te.ty != Type::Bool {
            return Err(CompileError::with_span(
                "E0310",
                &module.display_name,
                &module.source,
                c.span,
                format!("'requires' clause must be 'bool', found '{}'", te.ty),
            ));
        }
        treq.push(TContract {
            expr: te,
            raw_text: c.raw_text.clone(),
            span: c.span,
            runtime_check: false,
        });
    }

    let mut result_slot = None;
    let mut tens = Vec::new();
    if !ensures.is_empty() {
        if *return_type != Type::Void {
            result_slot = Some(checker.declare_var("result", return_type.clone(), Span::dummy())?);
        }
        for c in ensures {
            let te = checker.check_expr(&c.expr)?;
            if te.ty != Type::Bool {
                return Err(CompileError::with_span(
                    "E0310",
                    &module.display_name,
                    &module.source,
                    c.span,
                    format!("'ensures' clause must be 'bool', found '{}'", te.ty),
                ));
            }
            tens.push(TContract {
                expr: te,
                raw_text: c.raw_text.clone(),
                span: c.span,
                runtime_check: false,
            });
        }
    }

    Ok((treq, tens, result_slot))
}

fn demangle_impl_name(name: &str) -> String {
    let Some(rest) = name.strip_prefix("__impl_") else {
        return name.to_string();
    };
    let parts: Vec<&str> = rest.split("__").collect();
    if parts.len() == 2 {
        format!("{}.{}", parts[0], parts[1])
    } else if parts.len() > 2 {
        let base = parts[0];
        let method = parts[parts.len() - 1];
        let targs = parts[1..parts.len() - 1].join(", ");
        format!("{}<{}>.{}", base, targs, method)
    } else {
        name.to_string()
    }
}
