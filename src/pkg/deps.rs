use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::diagnostics::CompileError;

use super::{canonicalize_package_path, DepSpec, ProjectManifest};

#[derive(Debug, Clone, Default)]
pub struct ResolvedProject {
    /// Root directory containing `qed.toml`
    pub project_root: Option<PathBuf>,
    /// Map from dependency package name -> root directory of that dependency
    pub dep_roots: HashMap<String, PathBuf>,
    /// Additional `.c` files contributed by dependencies
    pub dep_c_files: Vec<PathBuf>,
    /// Additional link flags contributed by dependencies (`-lm`, `-framework ...`)
    pub dep_link_flags: Vec<String>,
}

/// Resolves all `[dependencies]` declared in `manifest` (local `path` and `git` repos),
/// cloning git deps into `<root>/.qed/deps/<name>` and recording commit hashes in `qed.lock`.
pub fn resolve_dependencies(manifest: &ProjectManifest) -> Result<ResolvedProject, CompileError> {
    let mut resolved = ResolvedProject {
        project_root: Some(manifest.root_dir.clone()),
        dep_roots: HashMap::new(),
        dep_c_files: Vec::new(),
        dep_link_flags: Vec::new(),
    };

    let mut lock_entries: Vec<(String, String, String)> = Vec::new();
    let mut dep_names: Vec<String> = manifest.dependencies.keys().cloned().collect();
    dep_names.sort();

    for name in dep_names {
        let spec = &manifest.dependencies[&name];
        let dep_dir = match spec {
            DepSpec::Path(rel) => {
                let raw = manifest.root_dir.join(rel);
                canonicalize_package_path(&raw).map_err(|_| {
                    CompileError::new(
                        "E0261",
                        manifest.manifest_path.display().to_string(),
                        format!(
                            "dependency '{}' path '{}' does not exist",
                            name,
                            raw.display()
                        ),
                    )
                })?
            }
            DepSpec::Git { url, rev } => {
                let dir = fetch_git_dep(&manifest.root_dir, &name, url, rev.as_deref())?;
                if let Some(sha) = git_head_sha(&dir) {
                    lock_entries.push((name.clone(), url.clone(), sha));
                }
                dir
            }
        };

        // If the dependency itself has a `qed.toml`, pick up its C files & link flags!
        let sub_manifest_path = dep_dir.join("qed.toml");
        if sub_manifest_path.exists() {
            let sub = ProjectManifest::load(&sub_manifest_path)?;
            for cf in &sub.build.c_files {
                resolved.dep_c_files.push(dep_dir.join(cf));
            }
            for flag in sub.build.to_link_flags() {
                resolved.dep_link_flags.push(flag);
            }
        }

        resolved.dep_roots.insert(name, dep_dir);
    }

    if !lock_entries.is_empty() {
        write_lockfile(&manifest.root_dir.join("qed.lock"), &lock_entries);
    }

    Ok(resolved)
}

/// Resolves an entry `.qed` file for a dependency package directory.
pub fn resolve_package_entry(dep_name: &str, dep_root: &Path, sub_module: Option<&str>) -> PathBuf {
    if let Some(sub) = sub_module {
        let in_src = dep_root.join("src").join(format!("{}.qed", sub));
        if in_src.exists() {
            return in_src;
        }
        return dep_root.join(format!("{}.qed", sub));
    }

    // Check dependency's own qed.toml `[package].entry` first
    let toml_path = dep_root.join("qed.toml");
    if toml_path.exists() {
        if let Ok(m) = ProjectManifest::load(&toml_path) {
            let cand = dep_root.join(&m.entry);
            if cand.exists() {
                return cand;
            }
        }
    }

    for rel in [
        "src/lib.qed".to_string(),
        "lib.qed".to_string(),
        format!("src/{}.qed", dep_name),
        format!("{}.qed", dep_name),
        "src/main.qed".to_string(),
    ] {
        let cand = dep_root.join(rel);
        if cand.exists() {
            return cand;
        }
    }

    dep_root.join("src/lib.qed")
}

fn fetch_git_dep(
    project_root: &Path,
    name: &str,
    url: &str,
    rev: Option<&str>,
) -> Result<PathBuf, CompileError> {
    let deps_dir = project_root.join(".qed").join("deps");
    fs::create_dir_all(&deps_dir).map_err(|e| {
        CompileError::new(
            "E0262",
            "qed.toml",
            format!("failed to create .qed/deps directory: {}", e),
        )
    })?;

    let target_dir = deps_dir.join(name);
    if !target_dir.exists() {
        eprintln!("Fetching dependency '{}' from {}...", name, url);
        let status = Command::new("git")
            .args(["clone", "--quiet", url])
            .arg(&target_dir)
            .status()
            .map_err(|e| {
                CompileError::new(
                    "E0262",
                    "qed.toml",
                    format!("failed to invoke git to fetch '{}': {}", name, e),
                )
            })?;
        if !status.success() {
            return Err(CompileError::new(
                "E0262",
                "qed.toml",
                format!("git clone failed for dependency '{}' ({})", name, url),
            ));
        }
    }

    if let Some(r) = rev {
        let status = Command::new("git")
            .arg("-C")
            .arg(&target_dir)
            .args(["checkout", "--quiet", r])
            .status()
            .map_err(|e| {
                CompileError::new(
                    "E0262",
                    "qed.toml",
                    format!("failed to checkout '{}' for '{}': {}", r, name, e),
                )
            })?;
        if !status.success() {
            return Err(CompileError::new(
                "E0262",
                "qed.toml",
                format!("git checkout '{}' failed for dependency '{}'", r, name),
            ));
        }
    }

    canonicalize_package_path(&target_dir).map_err(|e| {
        CompileError::new(
            "E0262",
            "qed.toml",
            format!("failed to resolve cloned dependency '{}': {}", name, e),
        )
    })
}

fn git_head_sha(repo: &Path) -> Option<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()?;
    if out.status.success() {
        Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
    } else {
        None
    }
}

fn write_lockfile(path: &Path, entries: &[(String, String, String)]) {
    let mut content = String::from("# Auto-generated by qedc — do not edit manually\n");
    for (name, url, sha) in entries {
        content.push_str(&format!(
            "\n[package.{}]\ngit = \"{}\"\nrev = \"{}\"\n",
            name, url, sha
        ));
    }
    let _ = fs::write(path, content);
}
