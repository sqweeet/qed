pub mod deps;
pub mod toml;

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::backend::Target;
use crate::diagnostics::CompileError;

pub use self::deps::{resolve_dependencies, resolve_package_entry, ResolvedProject};

// Git for Windows and MinGW misinterpret the verbatim paths returned by
// fs::canonicalize. Keep canonical absolute paths in a form both tools accept.
fn canonicalize_package_path(path: &Path) -> std::io::Result<PathBuf> {
    let canonical = fs::canonicalize(path)?;
    #[cfg(windows)]
    if let Some(rest) = canonical.to_str().and_then(|s| s.strip_prefix(r"\\?\")) {
        if let Some(share) = rest.strip_prefix(r"UNC\") {
            return Ok(PathBuf::from(format!(r"\\{share}")));
        }
        // Only remove the prefix for rooted drive paths, never device names.
        if Path::new(rest).is_absolute() {
            return Ok(PathBuf::from(rest));
        }
    }
    Ok(canonical)
}

#[derive(Debug, Clone)]
pub enum DepSpec {
    Path(PathBuf),
    Git { url: String, rev: Option<String> },
}

#[derive(Debug, Clone, Default)]
pub struct BuildSection {
    pub strict: bool,
    pub safe: bool,
    pub target: Option<Target>,
    pub c_files: Vec<PathBuf>,
    pub libs: Vec<String>,
    pub frameworks: Vec<String>,
}

impl BuildSection {
    pub fn to_link_flags(&self) -> Vec<String> {
        let mut flags = Vec::new();
        for lib in &self.libs {
            if lib.starts_with("-l") || lib.starts_with("-L") || lib.starts_with("-Wl,") {
                flags.push(lib.clone());
            } else {
                flags.push(format!("-l{}", lib));
            }
        }
        #[cfg(target_os = "macos")]
        for fw in &self.frameworks {
            flags.push("-framework".to_string());
            flags.push(fw.clone());
        }
        flags
    }
}

#[derive(Debug, Clone)]
pub struct ProjectManifest {
    pub manifest_path: PathBuf,
    pub root_dir: PathBuf,
    pub name: String,
    pub version: String,
    pub entry: PathBuf,
    pub build: BuildSection,
    pub dependencies: HashMap<String, DepSpec>,
}

impl ProjectManifest {
    pub fn load(path: &Path) -> Result<Self, CompileError> {
        let canonical = canonicalize_package_path(path).map_err(|e| {
            CompileError::new(
                "E0260",
                path.display().to_string(),
                format!("failed to open qed.toml: {}", e),
            )
        })?;
        let root_dir = canonical
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        let src = fs::read_to_string(&canonical).map_err(|e| {
            CompileError::new(
                "E0260",
                canonical.display().to_string(),
                format!("failed to read qed.toml: {}", e),
            )
        })?;
        let doc = toml::parse_toml(&canonical, &src)?;

        let pkg = doc.get("package");
        let default_name = root_dir
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("qed_app")
            .to_string();
        let name = pkg
            .and_then(|t| t.get("name"))
            .and_then(|v| v.as_str())
            .map(|s| s.to_string())
            .unwrap_or(default_name);
        let version = pkg
            .and_then(|t| t.get("version"))
            .and_then(|v| v.as_str())
            .unwrap_or("0.1.0")
            .to_string();
        let entry = PathBuf::from(
            pkg.and_then(|t| t.get("entry"))
                .and_then(|v| v.as_str())
                .unwrap_or("src/main.qed"),
        );

        let mut build = BuildSection::default();
        if let Some(bt) = doc.get("build") {
            if let Some(b) = bt.get("strict").and_then(|v| v.as_bool()) {
                build.strict = b;
            }
            if let Some(b) = bt.get("safe").and_then(|v| v.as_bool()) {
                build.safe = b;
            }
            if let Some(t) = bt.get("target").and_then(|v| v.as_str()) {
                build.target = Some(Target::parse(t).map_err(|msg| {
                    CompileError::new("E0260", canonical.display().to_string(), msg)
                })?);
            }
            if let Some(arr) = bt.get("c_files").and_then(|v| v.as_str_array()) {
                build.c_files = arr.into_iter().map(PathBuf::from).collect();
            }
            if let Some(arr) = bt.get("libs").and_then(|v| v.as_str_array()) {
                build.libs = arr;
            }
            if let Some(arr) = bt.get("frameworks").and_then(|v| v.as_str_array()) {
                build.frameworks = arr;
            }
        }

        let mut dependencies = HashMap::new();
        if let Some(dt) = doc.get("dependencies") {
            for (dep_name, val) in dt {
                if let Some(path_str) = val.as_str() {
                    dependencies.insert(dep_name.clone(), DepSpec::Path(PathBuf::from(path_str)));
                } else if let Some(tbl) = val.as_table() {
                    if let Some(p) = tbl.get("path").and_then(|v| v.as_str()) {
                        dependencies.insert(dep_name.clone(), DepSpec::Path(PathBuf::from(p)));
                    } else if let Some(url) = tbl.get("git").and_then(|v| v.as_str()) {
                        let rev = tbl
                            .get("rev")
                            .or_else(|| tbl.get("branch"))
                            .or_else(|| tbl.get("tag"))
                            .and_then(|v| v.as_str())
                            .map(|s| s.to_string());
                        dependencies.insert(
                            dep_name.clone(),
                            DepSpec::Git {
                                url: url.to_string(),
                                rev,
                            },
                        );
                    } else {
                        return Err(CompileError::new(
                            "E0260",
                            canonical.display().to_string(),
                            format!(
                                "dependency '{}' must specify either `path = \"...\"` or `git = \"...\"`",
                                dep_name
                            ),
                        ));
                    }
                } else {
                    return Err(CompileError::new(
                        "E0260",
                        canonical.display().to_string(),
                        format!("invalid dependency specification for '{}'", dep_name),
                    ));
                }
            }
        }

        Ok(ProjectManifest {
            manifest_path: canonical,
            root_dir,
            name,
            version,
            entry,
            build,
            dependencies,
        })
    }

    pub fn entry_path(&self) -> PathBuf {
        self.root_dir.join(&self.entry)
    }

    pub fn default_output_bin(&self, target: Target) -> PathBuf {
        let bin_name = if target == Target::X86_64Windows {
            format!("{}.exe", self.name)
        } else {
            self.name.clone()
        };
        self.root_dir.join("build").join(bin_name)
    }
}

/// Walks upward from `start_dir` searching for `qed.toml`.
pub fn find_manifest_from(start_dir: &Path) -> Option<PathBuf> {
    let mut cur = Some(start_dir);
    while let Some(dir) = cur {
        let cand = dir.join("qed.toml");
        if cand.exists() {
            return Some(cand);
        }
        cur = dir.parent();
    }
    None
}

/// Scaffolds a new QED project directory (`qedc new <name>` or `qedc init`).
pub fn scaffold_project(dir: &Path, name: &str, is_lib: bool) -> Result<(), CompileError> {
    let src_dir = dir.join("src");
    fs::create_dir_all(&src_dir).map_err(|e| {
        CompileError::new(
            "E0263",
            dir.display().to_string(),
            format!("failed to create project directory: {}", e),
        )
    })?;

    let manifest_path = dir.join("qed.toml");
    if manifest_path.exists() {
        return Err(CompileError::new(
            "E0263",
            manifest_path.display().to_string(),
            "qed.toml already exists in this directory",
        ));
    }

    let entry = if is_lib { "src/lib.qed" } else { "src/main.qed" };
    let toml_content = format!(
        "[package]\nname = \"{}\"\nversion = \"0.1.0\"\nentry = \"{}\"\n\n[build]\nstrict = false\nsafe = false\n# c_files = []\n# libs = [\"m\"]\n\n[dependencies]\n# utils = {{ path = \"../utils\" }}\n",
        name, entry
    );
    fs::write(&manifest_path, toml_content).map_err(|e| {
        CompileError::new(
            "E0263",
            manifest_path.display().to_string(),
            format!("failed to write qed.toml: {}", e),
        )
    })?;

    let entry_file = dir.join(entry);
    if !entry_file.exists() {
        let starter = if is_lib {
            format!(
                "// {} library module\n\nfn add(a: int, b: int) -> int\n    ensures result == a + b\n{{\n    return a + b;\n}}\n",
                name
            )
        } else {
            format!(
                "import std/vec;\n\nfn main() -> int {{\n    let nums = vec.new_vec<int>();\n    for i in 1..6 {{\n        nums.push(i * 10);\n    }}\n    println(f\"Hello from {}! count={{nums.len}}, first={{nums.get(0)}}\");\n    return 0;\n}}\n\ntest \"sanity\" {{\n    assert(2 + 2 == 4, \"math works\");\n}}\n",
                name
            )
        };
        fs::write(&entry_file, starter).map_err(|e| {
            CompileError::new(
                "E0263",
                entry_file.display().to_string(),
                format!("failed to write starter file: {}", e),
            )
        })?;
    }

    let gitignore_path = dir.join(".gitignore");
    if !gitignore_path.exists() {
        let _ = fs::write(&gitignore_path, "/build\n/.qed\n*.s\n*.o\n");
    }

    Ok(())
}
