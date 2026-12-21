use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{ImportDecl, ModuleAst};
use crate::syntax::lexer::Lexer;
use crate::syntax::parser::Parser;

#[derive(Debug, Clone)]
pub struct LoadedModule {
    pub id: usize,
    pub path: PathBuf,
    pub display_name: String,
    pub sym_prefix: String,
    pub source: String,
    pub ast: ModuleAst,
    pub imports: HashMap<String, usize>,
}

#[derive(Debug, Clone)]
pub struct Program {
    pub modules: Vec<LoadedModule>,
}

pub fn load_program(entry_path: &Path) -> Result<Program, CompileError> {
    let mut loader = Loader {
        modules: Vec::new(),
        path_to_id: HashMap::new(),
    };
    loader.load_module(entry_path, None)?;
    Ok(Program {
        modules: loader.modules,
    })
}

struct Loader {
    modules: Vec<LoadedModule>,
    path_to_id: HashMap<PathBuf, usize>,
}

impl Loader {
    fn load_module(
        &mut self,
        path: &Path,
        from_err: Option<(&str, &str, Span)>,
    ) -> Result<usize, CompileError> {
        let canonical = fs::canonicalize(path).map_err(|_| {
            let msg = format!("cannot find module file '{}'", path.display());
            if let Some((file, src, span)) = from_err {
                CompileError::with_span("E0250", file, src, span, msg)
                    .with_hint("check the relative path, std/ module name, and '.qed' extension")
            } else {
                CompileError::new("E0250", path.display().to_string(), msg)
            }
        })?;

        if let Some(&existing_id) = self.path_to_id.get(&canonical) {
            return Ok(existing_id);
        }

        let display_name = canonical
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("module")
            .to_string();

        let source = fs::read_to_string(&canonical).map_err(|e| {
            CompileError::new(
                "E0251",
                canonical.display().to_string(),
                format!("failed to read file: {}", e),
            )
        })?;

        let tokens = Lexer::new(&display_name, &source).tokenize()?;
        let ast = Parser::new(&display_name, &source, tokens).parse_module()?;

        let id = self.modules.len();
        let stem = canonical
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("mod");
        let safe_stem: String = stem
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        let sym_prefix = format!("qed_m{}_{}", id, safe_stem);

        self.path_to_id.insert(canonical.clone(), id);
        let import_decls = ast.imports.clone();
        self.modules.push(LoadedModule {
            id,
            path: canonical.clone(),
            display_name: display_name.clone(),
            sym_prefix,
            source: source.clone(),
            ast,
            imports: HashMap::new(),
        });

        let base_dir = canonical.parent().unwrap_or_else(|| Path::new("."));
        let mut resolved_imports = HashMap::new();

        for imp in &import_decls {
            if resolved_imports.contains_key(&imp.alias) {
                return Err(CompileError::with_span(
                    "E0252",
                    &display_name,
                    &source,
                    imp.span,
                    format!("duplicate import alias '{}'", imp.alias),
                )
                .with_hint("use `import path as unique_name;` to rename one of the imports"));
            }
            let target_path = resolve_import_path(base_dir, imp);
            let target_id =
                self.load_module(&target_path, Some((&display_name, &source, imp.span)))?;
            resolved_imports.insert(imp.alias.clone(), target_id);
        }

        self.modules[id].imports = resolved_imports;
        Ok(id)
    }
}

fn resolve_import_path(base_dir: &Path, imp: &ImportDecl) -> PathBuf {
    if !imp.is_string_path && imp.target.starts_with("std/") {
        let rel = format!("{}.qed", imp.target);
        if let Some(found) = find_std_file(&rel) {
            return found;
        }
    }

    if imp.is_string_path {
        let p = base_dir.join(&imp.target);
        if p.exists() {
            return p;
        }
        if p.extension().is_none() {
            return p.with_extension("qed");
        }
        p
    } else {
        let mut p = base_dir.join(&imp.target);
        p.set_extension("qed");
        p
    }
}

fn find_std_file(rel_with_std_prefix: &str) -> Option<PathBuf> {
    let sub = rel_with_std_prefix.strip_prefix("std/").unwrap_or(rel_with_std_prefix);

    // 1. QED_STD_PATH environment variable
    if let Ok(env_dir) = std::env::var("QED_STD_PATH") {
        let cand = PathBuf::from(env_dir).join(sub);
        if cand.exists() {
            return Some(cand);
        }
    }

    // 2. Current working directory `./std/...`
    let cwd_cand = PathBuf::from(rel_with_std_prefix);
    if cwd_cand.exists() {
        return Some(cwd_cand);
    }

    // 3. Walk up from `current_exe()` (finds repo `std/` when running `target/release/qedc` or `cargo test`)
    if let Ok(exe) = std::env::current_exe() {
        let mut cur = exe.parent();
        while let Some(dir) = cur {
            let cand = dir.join(rel_with_std_prefix);
            if cand.exists() {
                return Some(cand);
            }
            cur = dir.parent();
        }
    }

    // 4. Compile-time CARGO_MANIFEST_DIR fallback
    let manifest_cand = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel_with_std_prefix);
    if manifest_cand.exists() {
        return Some(manifest_cand);
    }

    None
}
