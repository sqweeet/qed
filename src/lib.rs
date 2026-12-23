pub mod backend;
pub mod cli;
pub mod diagnostics;
pub mod memory;
pub mod opt;
pub mod pkg;
pub mod protect;
pub mod prover;
pub mod sema;
pub mod syntax;

use std::path::{Path, PathBuf};

use crate::backend::Target;
use crate::diagnostics::CompileError;
use crate::memory::MemoryConfig;
use crate::opt::OptConfig;
use crate::protect::ProtectConfig;
use crate::prover::{VerificationReport, VerifyMode};

#[derive(Debug, Clone, Default)]
pub struct BuildOptions {
    pub target: Option<Target>,
    pub verify_mode: Option<VerifyMode>,
    pub test_mode: bool,
    pub opt: OptConfig,
    pub protect: ProtectConfig,
    pub extra_c_files: Vec<PathBuf>,
    pub link_flags: Vec<String>,
    pub keep_asm_path: Option<PathBuf>,
}

fn load_project_for_entry(entry_path: &Path) -> Result<pkg::ResolvedProject, CompileError> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let abs_entry = if entry_path.is_absolute() {
        entry_path.to_path_buf()
    } else {
        cwd.join(entry_path)
    };
    let start_dir = abs_entry.parent().unwrap_or(&cwd);
    if let Some(manifest_path) = pkg::find_manifest_from(start_dir) {
        let manifest = pkg::ProjectManifest::load(&manifest_path)?;
        return pkg::resolve_dependencies(&manifest);
    }
    Ok(pkg::ResolvedProject::default())
}

pub fn verify_file(
    entry_path: &Path,
    mode: VerifyMode,
    require_main: bool,
) -> Result<VerificationReport, CompileError> {
    let project = load_project_for_entry(entry_path)?;
    let program = syntax::loader::load_program_with_project(entry_path, &project)?;
    let mut checked = sema::check_program(&program, require_main)?;
    let report = prover::verify_program(&mut checked, mode)?;
    memory::analyze_and_lower(&mut checked, &MemoryConfig::default())?;
    Ok(report)
}

pub fn compile_to_asm(
    entry_path: &Path,
    mode: VerifyMode,
    test_mode: bool,
    protect_cfg: &ProtectConfig,
) -> Result<(String, VerificationReport), CompileError> {
    compile_to_asm_for_target(entry_path, Target::host(), mode, test_mode, protect_cfg)
}

pub fn compile_to_asm_for_target(
    entry_path: &Path,
    target: Target,
    mode: VerifyMode,
    test_mode: bool,
    protect_cfg: &ProtectConfig,
) -> Result<(String, VerificationReport), CompileError> {
    compile_to_asm_with_opt(
        entry_path,
        target,
        mode,
        test_mode,
        &OptConfig::default(),
        protect_cfg,
    )
}

pub fn compile_to_asm_with_opt(
    entry_path: &Path,
    target: Target,
    mode: VerifyMode,
    test_mode: bool,
    opt_cfg: &OptConfig,
    protect_cfg: &ProtectConfig,
) -> Result<(String, VerificationReport), CompileError> {
    let project = load_project_for_entry(entry_path)?;
    compile_to_asm_with_project(
        entry_path,
        &project,
        target,
        mode,
        test_mode,
        opt_cfg,
        protect_cfg,
    )
}

fn compile_to_asm_with_project(
    entry_path: &Path,
    project: &pkg::ResolvedProject,
    target: Target,
    mode: VerifyMode,
    test_mode: bool,
    opt_cfg: &OptConfig,
    protect_cfg: &ProtectConfig,
) -> Result<(String, VerificationReport), CompileError> {
    let (asm, report, _) = compile_to_asm_with_project_meta(
        entry_path,
        project,
        target,
        mode,
        test_mode,
        opt_cfg,
        protect_cfg,
    )?;
    Ok((asm, report))
}

fn compile_to_asm_with_project_meta(
    entry_path: &Path,
    project: &pkg::ResolvedProject,
    target: Target,
    mode: VerifyMode,
    test_mode: bool,
    opt_cfg: &OptConfig,
    protect_cfg: &ProtectConfig,
) -> Result<(String, VerificationReport, bool), CompileError> {
    let program = syntax::loader::load_program_with_project(entry_path, project)?;
    let uses_std_net = program.uses_std_net;
    let mut checked = sema::check_program(&program, !test_mode)?;
    let report = prover::verify_program(&mut checked, mode)?;
    memory::analyze_and_lower(
        &mut checked,
        &MemoryConfig {
            zeroize: protect_cfg.enabled,
        },
    )?;
    opt::optimize_program(&mut checked, opt_cfg);
    protect::apply_protection(&mut checked, protect_cfg);
    let backend_opt = opt_cfg.enabled && !protect_cfg.enabled;
    let mut asm = backend::emit_asm(&checked, target, test_mode, backend_opt);
    if backend_opt {
        asm = opt::peephole::peephole_asm(asm, target);
    }
    Ok((asm, report, uses_std_net))
}

pub fn compile_to_binary(
    entry_path: &Path,
    output_bin: &Path,
    opts: &BuildOptions,
) -> Result<VerificationReport, CompileError> {
    let project = load_project_for_entry(entry_path)?;
    let target = opts.target.unwrap_or_else(Target::host);
    let mode = opts.verify_mode.unwrap_or(VerifyMode::Hybrid);
    let (asm, report, uses_std_net) = compile_to_asm_with_project_meta(
        entry_path,
        &project,
        target,
        mode,
        opts.test_mode,
        &opts.opt,
        &opts.protect,
    )?;

    let mut all_c_files = opts.extra_c_files.clone();
    for cf in &project.dep_c_files {
        if !all_c_files.contains(cf) {
            all_c_files.push(cf.clone());
        }
    }
    let mut all_link_flags = opts.link_flags.clone();
    all_link_flags.extend(project.dep_link_flags.iter().cloned());

    backend::link_binary(
        entry_path,
        &asm,
        target,
        output_bin,
        &all_c_files,
        &all_link_flags,
        opts.keep_asm_path.as_deref(),
        opts.protect.enabled,
        uses_std_net,
    )?;
    Ok(report)
}
