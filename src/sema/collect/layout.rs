//! Inline structs and enum payloads share one dependency graph. Resolve a
//! complete child layout before assigning offsets or sizing the parent.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::sema::closures::{CLOSURE, ENV};
use crate::sema::ir::{EnumDef, Container, Sealed, StructLayout};
use crate::sema::types::{canonical_struct_key, resolve_type, validate_value_type};
use crate::syntax::array::array_len;
use crate::syntax::ast::{StructField, Type};
use crate::syntax::loader::{LoadedModule, Program};

struct Pending<'a> {
    module: &'a LoadedModule,
    span: Span,
    name: &'a str,
    fields: Vec<&'a StructField>,
    /// The resolved types of the fields.
    types: Vec<Type>,
    is_extern: bool,
    data_enum: Option<&'a EnumDef>,
}

fn inline_key(ty: &Type) -> Option<String> {
    match ty {
        Type::Struct(Some(m), name) => Some(format!("{m}::{name}")),
        Type::Enum(key, _) => Some(key.clone()),
        _ => None,
    }
}

/// The type of the elements, if this is an inline array.
fn array_elem<'a>(ty: &Type, layouts: &'a HashMap<String, StructLayout>) -> Option<&'a Type> {
    let Type::Struct(Some(_), name) = ty else { return None };
    array_len(name)?;
    ty.struct_layout(layouts)?.fields.first().map(|(_, elem, _)| elem)
}

/// Elements are reached by an address that is computed while the program runs.
/// The memory analysis cannot follow addresses that such elements hold.
fn array_problem(elem: &Type, layouts: &HashMap<String, StructLayout>) -> Option<&'static str> {
    match elem {
        Type::Int | Type::U8 | Type::Narrow(_) | Type::Float | Type::F32 => None,
        Type::Bool => Some("use `u8`: C stores a bool in one byte, and `x != 0` reads it"),
        Type::Enum(..) => Some("use `i32` and convert with `as`"),
        Type::Struct(..) => {
            let Some(layout) = elem.struct_layout(layouts).filter(|layout| layout.c_align.is_some()) else {
                return Some("declare the type of the elements as `extern struct`");
            };
            let holds = |ty: &Type| match array_elem(ty, layouts) {
                Some(_) => false,
                None => matches!(ty, Type::Struct(..)) && array_problem(ty, layouts).is_some() || is_address(ty),
            };
            layout.fields.iter().any(|(_, ty, _)| holds(ty)).then_some(ADDRESS)
        }
        _ => Some(ADDRESS),
    }
}

const ADDRESS: &str = "an address in an array cannot be checked: declare a field for each one, or use a pointer to them";

fn is_address(ty: &Type) -> bool {
    matches!(ty, Type::Str | Type::Ptr | Type::Pointer(_) | Type::Slice(_))
}

pub(crate) fn build_struct_layouts(
    program: &Program,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
) -> Result<HashMap<String, StructLayout>, CompileError> {
    let mut pending = HashMap::new();
    let mut order = Vec::new();
    for module in &program.modules {
        for sd in &module.ast.structs {
            let mut types = Vec::new();
            let mut seen = HashSet::new();
            for field in &sd.fields {
                if !seen.insert(&field.name) {
                    return Err(CompileError::with_span(
                        "E0300",
                        &module.display_name,
                        &module.source,
                        field.span,
                        format!("duplicate field '{}' in struct '{}'", field.name, sd.name),
                    ));
                }
                let ty = resolve_type(module, &field.ty, field.span, struct_exists, enums, false)?;
                validate_value_type(module, &ty, field.span, false)?;
                types.push(ty);
            }
            let key = canonical_struct_key(module.id, &sd.name);
            order.push(key.clone());
            pending.insert(key, Pending {
                module, span: sd.span, name: &sd.name, fields: sd.fields.iter().collect(), types,
                is_extern: sd.is_extern, data_enum: None,
            });
        }
        for ed in &module.ast.enums {
            let def = &enums[&(module.id, ed.name.clone())];
            if def.is_data {
                order.push(def.canonical_key.clone());
                pending.insert(def.canonical_key.clone(), Pending {
                    module, span: ed.span, name: &def.display_name, fields: Vec::new(), types: Vec::new(),
                    is_extern: false, data_enum: Some(def),
                });
            }
        }
    }

    let mut layouts = HashMap::new();
    let mut active = HashSet::new();
    // An explicit postorder stack avoids consuming the compiler's call stack
    // on long chains of inline types. Pointers and slices break size cycles.
    for root in order {
        let mut stack = vec![(root, false)];
        while let Some((key, finish)) = stack.pop() {
            if layouts.contains_key(&key) {
                continue;
            }
            let node = &pending[&key];
            if finish {
                active.remove(&key);
                layouts.insert(key.clone(), node.layout(&key, &layouts)?);
                continue;
            }
            if !active.insert(key.clone()) {
                let kind = if node.data_enum.is_some() { "data enum" } else { "by-value struct" };
                return Err(node.error(format!("recursive {kind} '{}' has infinite size", node.name))
                    .with_hint("break the cycle with a pointer field (`*T`) instead of an inline value"));
            }
            stack.push((key, true));
            let fields = node.types.iter();
            let payloads = node.data_enum.into_iter().flat_map(|e| e.payloads.iter().flatten());
            for dep in fields.chain(payloads).filter_map(inline_key) {
                // A plain tag-only enum uses a scalar slot, with no layout.
                if pending.contains_key(&dep) {
                    stack.push((dep, false));
                }
            }
        }
    }
    Ok(layouts)
}

impl Pending<'_> {
    fn error(&self, message: String) -> CompileError {
        CompileError::with_span("E0301", &self.module.display_name, &self.module.source, self.span, message)
    }

    fn layout(&self, key: &str, layouts: &HashMap<String, StructLayout>) -> Result<StructLayout, CompileError> {
        let mut result = StructLayout {
            canonical_key: key.to_string(),
            display_name: self.name.to_string(),
            fields: Vec::new(),
            owned_fields: Vec::new(),
            plain_fields: Vec::new(),
            buffers: Vec::new(),
            size_bytes: 0,
            c_align: None,
            live_elems: None,
            is_copyable: true,
            is_data_enum: self.data_enum.is_some(),
            is_interface: self.data_enum.is_some_and(|def| def.is_interface),
            enum_variants: Vec::new(),
            map_drop: None,
            release: None,
            sealed: None,
        };
        // Generated addresses and byte lengths use signed machine offsets.
        let add_size = |size: usize, extra: usize| {
            size.checked_add(extra)
                .filter(|n| *n <= isize::MAX as usize)
                .ok_or_else(|| self.error(format!("type '{}' size overflows", self.name)))
        };
        if self.is_extern {
            return self.c_layout(result, layouts);
        }
        // Even u8 fields occupy a whole word inside QED aggregates.
        let width = |ty: &Type| ty.slot_bytes_with(layouts).max(8);
        if let Some(def) = self.data_enum {
            // Match the payloads requiring a destructor in memory::state.
            // An enum can move on its own, but a plain field copy cannot
            // transfer its active payload or invalidate the previous owner.
            result.is_copyable = !self.name.starts_with(CLOSURE) && def.payloads.iter().flatten().all(|ty| {
                !matches!(ty, Type::Pointer(_) | Type::Slice(_) | Type::Str)
                    && inline_key(ty).and_then(|k| layouts.get(&k)).is_none_or(|l| l.is_copyable)
            });
            let payload = def.payloads.iter().flatten().map(width).max().unwrap_or(0);
            result.size_bytes = add_size(8, payload)?;
            result.fields = vec![
                ("__tag".to_string(), Type::Int, 0),
                ("__payload".to_string(), Type::Int, 8),
            ];
            result.enum_variants = def.variants.iter().zip(&def.payloads)
                .map(|((_, tag), ty)| (*tag, ty.clone())).collect();
            return Ok(result);
        }
        // The captures of a closure that only looks at them.
        let borrows = self.name.starts_with(ENV);
        for (StructField { name, is_owned, is_buffer, span, .. }, ty) in self.fields.iter().zip(&self.types) {
            let child = inline_key(ty).and_then(|k| layouts.get(&k));
            if let Some(child) = child {
                if child.is_data_enum && !child.is_copyable && !*is_owned && !borrows {
                    return Err(CompileError::with_span(
                        "E0301", &self.module.display_name, &self.module.source, *span,
                        format!("field '{}.{name}' of type '{}' holds memory, so the object has to own it",
                            self.name, child.display_name),
                    ).with_hint(format!("write `own {name}: ...;`")));
                }
            }
            let offset = result.size_bytes;
            result.size_bytes = add_size(offset, width(ty))?;
            result.fields.push((name.clone(), ty.clone(), offset));
            // A struct inside of another one goes where that one goes.
            let is_part = child.is_some_and(|l| !l.is_copyable);
            // `own v: T` with a plain struct or a `ptr` for `T`: what that one leads to has
            // other owners, and the borrows have to stay known.
            let is_plain = matches!(ty, Type::Struct(..) | Type::Ptr) && !is_part;
            if *is_owned && !is_plain || !borrows && (is_part || matches!(ty, Type::Slice(_))) {
                result.owned_fields.push((offset, ty.clone()));
                result.is_copyable &= !is_part && !matches!(ty, Type::Pointer(_) | Type::Slice(_) | Type::Str);
            }
            if *is_owned && is_plain {
                result.plain_fields.push(offset);
            }
            if *is_buffer {
                result.buffers.push(offset);
            }
        }
        result.size_bytes = result.size_bytes.max(8);
        self.container_metadata(&mut result);
        Ok(result)
    }

    /// Offsets, padding and size as the C compilers of all targets choose them.
    fn c_layout(
        &self, mut result: StructLayout, layouts: &HashMap<String, StructLayout>,
    ) -> Result<StructLayout, CompileError> {
        let problem = |span, message: String, hint: &str| {
            Err(CompileError::with_span("E0301", &self.module.display_name, &self.module.source, span, message)
                .with_hint(hint))
        };
        if array_len(self.name).is_some() && array_problem(&self.types[0], layouts).is_some() {
            // The field with this array reports it: it is in the program.
            result.fields.push((self.fields[0].name.clone(), self.types[0].clone(), 0));
            result.size_bytes = 8;
            return Ok(result);
        }
        let mut align = 1;
        for (StructField { name, is_owned, span, .. }, ty) in self.fields.iter().zip(&self.types) {
            let field = format!("field '{}.{name}'", self.name);
            if *is_owned {
                return problem(*span, format!("{field} of an extern struct cannot own memory"),
                    "C does not follow the ownership rules: free the memory by hand, or keep it in a plain struct");
            }
            if let Some((elem, hint)) = array_elem(ty, layouts).and_then(|e| Some((e, array_problem(e, layouts)?))) {
                return problem(*span, format!("{field}: an inline array cannot hold '{elem}'"), hint);
            }
            let field_align = match ty {
                Type::Int | Type::Float | Type::Str | Type::Ptr | Type::Pointer(_) => 8,
                Type::Bool => 1,
                Type::U8 | Type::Narrow(_) | Type::F32 => ty.elem_size_bytes(),
                Type::Struct(..) => match ty.struct_layout(layouts).and_then(|l| l.c_align) {
                    Some(align) => align,
                    None => return problem(*span, format!("{field} has the type '{ty}', which has no C layout"),
                        "declare that type as `extern struct` too, or use a pointer to it"),
                },
                Type::Enum(..) => return problem(*span, format!("{field} has the type '{ty}', but a C enum is an 'i32'"),
                    "declare the field as `i32` and convert with `as`"),
                Type::Slice(_) => return problem(*span, format!("{field} has the type '{ty}', which C does not know"),
                    "use a pointer and a length: `data: *T; len: int;`"),
                _ => return problem(*span, format!("{field} has the type '{ty}', which has no C layout"), "use `ptr`"),
            };
            let size = if *ty == Type::Bool { 1 } else { ty.size_bytes_with(layouts) };
            let offset = result.size_bytes.next_multiple_of(field_align);
            result.fields.push((name.clone(), ty.clone(), offset));
            result.size_bytes = offset.checked_add(size).filter(|n| *n <= isize::MAX as usize)
                .ok_or_else(|| self.error(format!("type '{}' size overflows", self.name)))?;
            align = align.max(field_align);
        }
        if result.fields.is_empty() {
            return problem(self.span, format!("extern struct '{}' has no fields", self.name),
                "C has no empty structs: use `ptr` for a type that C keeps to itself");
        }
        result.size_bytes = result.size_bytes.next_multiple_of(align);
        result.c_align = Some(align);
        Ok(result)
    }

    fn container_metadata(&self, layout: &mut StructLayout) {
        let field = |n: &str| layout.fields.iter().find(|(name, _, _)| name == n);
        let offset = |n: &str| field(n).map(|(_, _, off)| *off);
        let pointee = |n: &str| match field(n) {
            Some((_, Type::Pointer(inner), _)) => Some((**inner).clone()),
            _ => None,
        };
        layout.sealed = self.sealed();
        let path = self.module.path.to_string_lossy().replace('\\', "/");
        if path.ends_with("/std/vec.qed") || path == "std/vec.qed" {
            if let (Some(data), Some(len), Some(elem)) = (offset("data"), offset("len"), pointee("data")) {
                layout.live_elems = Some((data, len, elem));
            }
        }
        if ["std/thread.qed", "std/tcp.qed", "std/tls.qed"].iter().any(|std| path == *std || path.ends_with(&format!("/{std}"))) {
            layout.release = offset("release");
            layout.is_copyable &= layout.release.is_none();
        }
        if layout.sealed.as_ref().is_some_and(|sealed| sealed.kind == Container::Map) {
            if let (Some(k), Some(v), Some(st), Some(cap), Some(kt), Some(vt)) = (
                offset("keys"), offset("vals"), offset("states"), offset("cap"),
                pointee("keys"), pointee("vals"),
            ) {
                layout.map_drop = Some((k, v, st, cap, kt, vt));
            }
        }
    }
    fn sealed(&self) -> Option<Sealed> {
        let library = self.module.path.parent().filter(|dir| dir.ends_with("std"))?;
        let kind = match (self.module.path.file_name()?.to_str()?, self.name) {
            ("vec.qed", name) if name.starts_with("Vec") => Container::Vec,
            ("map.qed", name) if name.starts_with("Map") => Container::Map,
            ("set.qed", name) if name.starts_with("Set") => Container::Set,
            ("strbuf.qed", "StrBuf") => Container::Text,
            _ => return None,
        };
        Some(Sealed { kind, library: library.to_path_buf() })
    }
}
