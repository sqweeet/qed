use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use crate::diagnostics::{CompileError, Span};
use crate::pkg::ResolvedProject;
use crate::syntax::array;
use crate::syntax::ast::{ImportDecl, ModuleAst};
use crate::syntax::lexer::Lexer;
use crate::syntax::parser::Parser;

#[derive(Debug, Clone)]
pub struct LoadedModule {
    pub id: usize,
    pub path: PathBuf,
    pub display_name: String,
    /// A part of the standard library that some module of the program uses.
    pub is_library: bool,
    pub sym_prefix: String,
    pub source: String,
    pub ast: ModuleAst,
    pub imports: HashMap<String, usize>,
    /// Selectively imported symbols (`import mod { foo, Bar };`): symbol name -> (target_mod_id, import_span)
    pub imported_symbols: HashMap<String, (usize, Span)>,
}

#[derive(Debug, Default, Clone, Copy)]
pub struct NativeModules {
    pub net: bool,
    pub fs: bool,
    pub time: bool,
    pub random: bool,
    pub fmt: bool,
    pub os: bool,
    pub thread: bool,
    pub tcp: bool,
    pub tls: bool,
    /// The program declares C functions of its own.
    pub foreign: bool,
}

impl NativeModules {
    /// Can code of the program run in more than one thread? C functions of its
    /// own may start some.
    pub fn may_run_threads(&self) -> bool {
        self.thread || self.tcp || self.tls || self.net || self.foreign
    }

    fn include(&mut self, target: &str) {
        match target.strip_prefix("std/").unwrap_or(target) {
            "net" => self.net = true,
            "fs" | "io" => self.fs = true,
            "time" => self.time = true,
            "random" => self.random = true,
            "fmt" => self.fmt = true,
            "os" => self.os = true,
            "thread" => self.thread = true,
            "tcp" => self.tcp = true,
            "tls" => self.tls = true,
            _ => {}
        }
    }
}

/// Modules whose functions are methods of built-in types. A program that calls
/// such a method gets the module without an import.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Library {
    /// `std.str` for `str`.
    Text,
    /// `std.sort` for slices and `Vec`.
    Lists,
    /// `std.list` for slices and `Vec`.
    Each,
}

impl Library {
    const ALL: [Self; 3] = [Self::Text, Self::Lists, Self::Each];

    fn path(self) -> Option<PathBuf> {
        let file = match self {
            Self::Text => "std/str.qed",
            Self::Lists => "std/sort.qed",
            Self::Each => "std/list.qed",
        };
        fs::canonicalize(find_std_file(file)?).ok()
    }
}

#[derive(Debug, Clone)]
pub struct Program {
    pub modules: Vec<LoadedModule>,
    /// The numbers of the modules in `Library::ALL` that the program has.
    pub library: [Option<usize>; 3],
    /// True iff any module (transitively, including aliases/selective imports)
    /// resolved `net` from the canonical standard library rather than a local
    /// or project module.
    pub uses_std_net: bool,
    pub native: NativeModules,
}

pub fn load_program(entry_path: &Path) -> Result<Program, CompileError> {
    let project = ResolvedProject::default();
    load_program_with_project(entry_path, &project)
}

pub fn load_program_with_project(
    entry_path: &Path,
    project: &ResolvedProject,
) -> Result<Program, CompileError> {
    let mut loader = Loader {
        modules: Vec::new(),
        path_to_id: HashMap::new(),
        project,
        native: NativeModules::default(),
    };
    loader.load_module(entry_path, None, 0)?;
    loader.fill_arrays();
    let library = Library::ALL.map(|module| loader.path_to_id.get(&module.path()?).copied());
    let mut native = loader.native;
    native.foreign = has_foreign_code(&loader.modules);
    Ok(Program { modules: loader.modules, library, uses_std_net: native.net, native })
}

/// Does a module outside of the standard library declare C functions?
fn has_foreign_code(modules: &[LoadedModule]) -> bool {
    let library = find_std_file("std/thread.qed").and_then(|file| fs::canonicalize(file).ok());
    let library = library.as_deref().and_then(Path::parent);
    modules.iter().any(|m| !m.ast.externs.is_empty() && m.path.parent() != library)
}

/// The program together with modules whose methods it calls without an import.
/// `None` without a standard library.
pub fn with_library(program: &Program, wanted: &BTreeSet<Library>) -> Result<Option<Program>, CompileError> {
    let project = ResolvedProject::default();
    let mut loader = Loader {
        modules: program.modules.clone(),
        path_to_id: program.modules.iter().map(|module| (module.path.clone(), module.id)).collect(),
        project: &project,
        native: program.native,
    };
    let mut library = program.library;
    for &module in wanted {
        let Some(path) = module.path() else { return Ok(None) };
        library[module as usize] = Some(loader.load_module(&path, None, 0)?);
    }
    loader.fill_arrays();
    // One of them may have loaded another one.
    for module in Library::ALL {
        let path = module.path();
        library[module as usize] = path.and_then(|path| loader.path_to_id.get(&path).copied());
    }
    Ok(Some(Program { modules: loader.modules, library, ..*program }))
}

struct Loader<'a> {
    modules: Vec<LoadedModule>,
    path_to_id: HashMap<PathBuf, usize>,
    project: &'a ResolvedProject,
    native: NativeModules,
}

impl<'a> Loader<'a> {
    fn load_module(
        &mut self,
        path: &Path,
        from_err: Option<(&str, &str, Span)>,
        depth: usize,
    ) -> Result<usize, CompileError> {
        let canonical = fs::canonicalize(path).map_err(|_| {
            let msg = format!("cannot find module file '{}'", path.display());
            if let Some((file, src, span)) = from_err {
                CompileError::with_span("E0250", file, src, span, msg)
                    .with_hint("check the relative path, std/ module name, qed.toml [dependencies], and '.qed' extension")
            } else {
                CompileError::new("E0250", path.display().to_string(), msg)
            }
        })?;

        if let Some(&existing_id) = self.path_to_id.get(&canonical) {
            return Ok(existing_id);
        }

        // Already-loaded modules (including back edges) do not recurse.
        if let Some((file, src, span)) = from_err {
            if depth >= 256 {
                return Err(CompileError::with_span(
                    "E0254", file, src, span, "import chain exceeds the limit of 256 modules",
                ));
            }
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
        let mut parser = Parser::new(&display_name, &source, tokens);
        if !is_library_file(&canonical) {
            parser.refuse_reserved_names()?;
        }
        let ast = parser.parse_module()?;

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
            // The first module is the program, wherever its file is.
            is_library: id > 0 && in_library(&canonical),
            sym_prefix,
            source: source.clone(),
            ast,
            imports: HashMap::new(),
            imported_symbols: HashMap::new(),
        });

        let base_dir = canonical.parent().unwrap_or_else(|| Path::new("."));
        let mut resolved_imports = HashMap::new();
        let mut resolved_symbols: HashMap<String, (usize, Span)> = HashMap::new();

        for imp in &import_decls {
            if let Some(ref alias) = imp.alias {
                if resolved_imports.contains_key(alias) {
                    return Err(CompileError::with_span(
                        "E0252",
                        &display_name,
                        &source,
                        imp.span,
                        format!("duplicate import alias '{}'", alias),
                    )
                    .with_hint("use `import path as unique_name;` to rename one of the imports"));
                }
            }
            if imp.target == array::MODULE {
                let target = self.array_module();
                resolved_symbols.extend(imp.symbols.iter().map(|(name, span)| (name.clone(), (target, *span))));
                continue;
            }
            let (target_path, is_standard) = resolve_import_path(base_dir, imp, self.project);
            if is_standard {
                self.native.include(&imp.target);
            }
            let target_id =
                self.load_module(&target_path, Some((&display_name, &source, imp.span)), depth + 1)?;
            if let Some(ref alias) = imp.alias {
                resolved_imports.insert(alias.clone(), target_id);
            }
            for (sym_name, sym_span) in &imp.symbols {
                if resolved_symbols.contains_key(sym_name) {
                    return Err(CompileError::with_span(
                        "E0252",
                        &display_name,
                        &source,
                        *sym_span,
                        format!("duplicate selectively imported symbol '{}'", sym_name),
                    )
                    .with_hint("remove the duplicate symbol or import the module with an alias"));
                }
                resolved_symbols.insert(sym_name.clone(), (target_id, *sym_span));
            }
        }

        self.modules[id].imports = resolved_imports;
        self.modules[id].imported_symbols = resolved_symbols;
        Ok(id)
    }

    /// The module of the inline arrays. It stays empty until all lengths are
    /// known.
    fn array_module(&mut self) -> usize {
        let next = self.modules.len();
        let id = *self.path_to_id.entry(PathBuf::from(array::PATH)).or_insert(next);
        if id == next {
            self.modules.push(LoadedModule {
                id,
                path: PathBuf::from(array::PATH),
                display_name: array::PATH.to_string(),
                is_library: true,
                sym_prefix: format!("qed_m{id}_array"),
                source: String::new(),
                ast: ModuleAst::default(),
                imports: HashMap::new(),
                imported_symbols: HashMap::new(),
            });
        }
        id
    }

    fn fill_arrays(&mut self) {
        let Some(&id) = self.path_to_id.get(Path::new(array::PATH)) else { return };
        let lengths = array::lengths(self.modules.iter().flat_map(|module| &module.ast.imports));
        (self.modules[id].source, self.modules[id].ast) = array::module(&lengths);
    }
}

fn resolve_import_path(
    base_dir: &Path,
    imp: &ImportDecl,
    project: &ResolvedProject,
) -> (PathBuf, bool) {
    if !imp.is_string_path {
        // 1. Standard library (`std/...`)
        if imp.target.starts_with("std/") {
            let rel = format!("{}.qed", imp.target);
            if let Some(found) = find_std_file(&rel) {
                return (found, true);
            }
        }

        // 2. Named package dependency from `qed.toml` `[dependencies]`
        let (first, rest) = match imp.target.split_once('/') {
            Some((f, r)) => (f, Some(r)),
            None => (imp.target.as_str(), None),
        };
        if let Some(dep_root) = project.dep_roots.get(first) {
            return (
                crate::pkg::resolve_package_entry(first, dep_root, rest),
                false,
            );
        }

        // 3. Relative to the importing module's directory
        let rel_cand = base_dir.join(format!("{}.qed", imp.target));
        if rel_cand.exists() {
            return (rel_cand, false);
        }

        // 4. Relative to the owning dependency's `src/` (if this module lives inside a dep)
        for dep_root in project.dep_roots.values() {
            if base_dir.starts_with(dep_root) {
                let dep_src = dep_root.join("src").join(format!("{}.qed", imp.target));
                if dep_src.exists() {
                    return (dep_src, false);
                }
            }
        }

        // 5. Relative to `<project_root>/src/` or `<project_root>/`
        if let Some(ref root) = project.project_root {
            let in_src = root.join("src").join(format!("{}.qed", imp.target));
            if in_src.exists() {
                return (in_src, false);
            }
            let in_root = root.join(format!("{}.qed", imp.target));
            if in_root.exists() {
                return (in_root, false);
            }
        }

        // 6. Bare standard-library fallback (`import math;`) only for a
        // single-segment name and only after project/local candidates missed.
        if !imp.target.contains('/') {
            if let Some(found) = find_std_file(&format!("std/{}.qed", imp.target)) {
                return (found, true);
            }
        }

        return (rel_cand, false);
    }

    // String-path import: `import "path/to/file.qed";`
    let p = base_dir.join(&imp.target);
    if p.exists() {
        return (p, false);
    }
    if p.extension().is_none() {
        let with_ext = p.with_extension("qed");
        if with_ext.exists() {
            return (with_ext, false);
        }
    }
    if let Some(ref root) = project.project_root {
        let rp = root.join(&imp.target);
        if rp.exists() {
            return (rp, false);
        }
        if rp.extension().is_none() {
            let with_ext = rp.with_extension("qed");
            if with_ext.exists() {
                return (with_ext, false);
            }
        }
    }
    if p.extension().is_none() {
        (p.with_extension("qed"), false)
    } else {
        (p, false)
    }
}

/// Only the directory that the compiler uses counts, not any directory `std`.
fn in_library(canonical: &Path) -> bool {
    let known = find_std_file("std/option.qed").and_then(|file| fs::canonicalize(file).ok());
    known.is_some_and(|file| file.parent() == canonical.parent())
}

/// The standard library, or a copy of it, uses names of the compiler.
fn is_library_file(path: &Path) -> bool {
    let name = path.file_name().and_then(|name| name.to_str());
    path.parent().is_some_and(|dir| dir.ends_with("std"))
        && name.is_some_and(|name| find_std_file(&format!("std/{name}")).is_some())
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

    // 3. Walk up from the installed executable. On macOS current_exe()
    // can return the launcher symlink instead of the binary next to std/.
    if let Ok(exe) = std::env::current_exe() {
        let exe = exe.canonicalize().unwrap_or(exe);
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
