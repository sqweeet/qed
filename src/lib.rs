pub mod backend;
pub mod cli;
pub mod diagnostics;
pub mod memory;
pub mod opt;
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

pub fn verify_file(
    entry_path: &Path,
    mode: VerifyMode,
    require_main: bool,
) -> Result<VerificationReport, CompileError> {
    let program = syntax::loader::load_program(entry_path)?;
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
    let program = syntax::loader::load_program(entry_path)?;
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
    Ok((asm, report))
}

pub fn compile_to_binary(
    entry_path: &Path,
    output_bin: &Path,
    opts: &BuildOptions,
) -> Result<VerificationReport, CompileError> {
    let target = opts.target.unwrap_or_else(Target::host);
    let mode = opts.verify_mode.unwrap_or(VerifyMode::Hybrid);
    let (asm, report) = compile_to_asm_with_opt(
        entry_path,
        target,
        mode,
        opts.test_mode,
        &opts.opt,
        &opts.protect,
    )?;
    backend::link_binary(
        entry_path,
        &asm,
        target,
        output_bin,
        &opts.extra_c_files,
        &opts.link_flags,
        opts.keep_asm_path.as_deref(),
        opts.protect.enabled,
    )?;
    Ok(report)
}
