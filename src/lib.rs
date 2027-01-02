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
pub mod threads;

use std::path::{Path, PathBuf};

use crate::backend::link::{Generated, LinkJob};
use crate::backend::{Codegen, Target};
use crate::diagnostics::CompileError;
use crate::memory::MemoryConfig;
use crate::opt::OptConfig;
use crate::protect::ProtectConfig;
use crate::prover::{VerificationReport, VerifyMode};
use crate::sema::ir::CheckedProgram;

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
    pub codegen: Codegen,
    /// Line numbers and variable names for a debugger (`-g`).
    pub debug: bool,
    /// Leave the runtime checks of proven facts in the program as well.
    pub keep_checks: bool,
    /// Compile the C of each module on its own. An edit then compiles only what
    /// it changed, and the program may be a few percent slower.
    pub quick: bool,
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

// Recursive syntax, checking and lowering passes need a predictable stack,
// including when called from an editor or a small cargo test thread.
fn on_compiler_stack<T: Send>(
    work: impl FnOnce() -> Result<T, CompileError> + Send,
) -> Result<T, CompileError> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name("qed-compiler".into())
            .stack_size(32 * 1024 * 1024)
            .spawn_scoped(scope, work)
            .map_err(|e| CompileError::new("E0002", "compiler", format!("cannot start compiler thread: {e}")))?;
        worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

pub fn verify_file(
    entry_path: &Path,
    mode: VerifyMode,
    require_main: bool,
) -> Result<VerificationReport, CompileError> {
    on_compiler_stack(|| {
        let project = load_project_for_entry(entry_path)?;
        let program = syntax::loader::load_program_with_project(entry_path, &project)?;
        check_program(&program, mode, require_main, false, &ProtectConfig::default()).map(|(_, report)| report)
    })
}

/// What the prover knows in front of a line, in each function that has it.
/// `file` is a name as reports show it. Without one it is the entry file.
pub fn known_facts(entry_path: &Path, file: Option<&str>, line: usize) -> Result<Vec<prover::Facts>, CompileError> {
    on_compiler_stack(|| {
        let project = load_project_for_entry(entry_path)?;
        let program = syntax::loader::load_program_with_project(entry_path, &project)?;
        let mut checked = sema::check_program(&program, false)?;
        let main = program.modules.first().map_or(String::new(), |module| module.display_name.clone());
        let file = file.unwrap_or(&main);
        prover::facts_at(&mut checked, file, line).ok_or_else(|| {
            CompileError::new("E0004", file, format!("no statement starts at line {line}"))
                .with_hint("name the first line of a statement inside of a function that the program uses")
        })
    })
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
    on_compiler_stack(|| {
        let project = load_project_for_entry(entry_path)?;
        let program = syntax::loader::load_program_with_project(entry_path, &project)?;
        emit_asm(&program, target, mode, test_mode, false, opt_cfg, protect_cfg)
    })
}

/// The text the C backend hands to the system C compiler.
pub fn compile_to_c(entry_path: &Path, opts: &BuildOptions) -> Result<(String, VerificationReport), CompileError> {
    on_compiler_stack(|| {
        let project = load_project_for_entry(entry_path)?;
        let program = syntax::loader::load_program_with_project(entry_path, &project)?;
        with_c(&program, opts, |checked, files, pooled| backend::c::emit_c(checked, opts.test_mode, files, pooled))
    })
}

fn check_program(
    program: &syntax::loader::Program,
    mode: VerifyMode,
    require_main: bool,
    keep_checks: bool,
    protect_cfg: &ProtectConfig,
) -> Result<(CheckedProgram, VerificationReport), CompileError> {
    let mut checked = sema::check_program(program, require_main)?;
    let memory = MemoryConfig { zeroize: protect_cfg.enabled };
    let mut report = sema::border::check(&checked)
        .and_then(|()| threads::check(&checked))
        .and_then(|()| prover::verify_program(&mut checked, mode, keep_checks))
        .and_then(|report| {
            let unchecked_frees = memory::analyze_and_lower(&mut checked, &memory)?;
            Ok(VerificationReport { unchecked_frees, ..report })
        })
        .map_err(|error| checked.names.fix(error))?;
    report.tests = checked.tests.iter().map(|test| prover::TestCase {
        name: test.test_title.as_ref().unwrap_or(&test.name).clone(),
        file: test.file.clone(),
        line: test.span.line,
    }).collect();
    Ok((checked, report))
}

/// What every backend expects: the border to C, and `u64` as an `int`.
fn meet_c(checked: &mut CheckedProgram) {
    backend::adapters::add_adapters(checked);
    backend::clayout::pack_fields(checked);
    sema::unsigned::lower(&mut checked.functions);
    sema::unsigned::lower(&mut checked.tests);
}

fn emit_asm(
    program: &syntax::loader::Program,
    target: Target,
    mode: VerifyMode,
    test_mode: bool,
    keep_checks: bool,
    opt_cfg: &OptConfig,
    protect_cfg: &ProtectConfig,
) -> Result<(String, VerificationReport), CompileError> {
    let (mut checked, report) = check_program(program, mode, !test_mode, keep_checks, protect_cfg)?;
    backend::clayout::reject_by_value(&mut checked).map_err(|error| checked.names.fix(error))?;
    meet_c(&mut checked);
    opt::optimize_program(&mut checked, opt_cfg);
    backend::widen::widen_numbers(&mut checked);
    protect::apply_protection(&mut checked, protect_cfg);
    let backend_opt = opt_cfg.enabled && !protect_cfg.enabled;
    let mut asm = backend::emit_asm(&checked, target, test_mode, backend_opt);
    if backend_opt {
        asm = opt::peephole::peephole_asm(asm, target);
    }
    Ok((asm, report))
}

fn with_c<T>(
    program: &syntax::loader::Program,
    opts: &BuildOptions,
    emit: impl FnOnce(&CheckedProgram, Option<Vec<&Path>>, backend::c::Pooled) -> T,
) -> Result<(T, VerificationReport), CompileError> {
    let mode = opts.verify_mode.unwrap_or(VerifyMode::Hybrid);
    let (mut checked, report) = check_program(program, mode, !opts.test_mode, opts.keep_checks, &opts.protect)?;
    // Looks at the casts of the program, without those that the next steps add.
    let pooled = backend::c::Pooled::find(&checked, opts.opt.enabled && !opts.debug && !program.native.may_run_threads());
    meet_c(&mut checked);
    if opts.opt.enabled {
        opt::optimize_for_c(&mut checked);
    }
    let files = opts.debug.then(|| program.modules.iter().map(|m| m.path.as_path()).collect());
    Ok((emit(&checked, files, pooled), report))
}

pub fn compile_to_binary(
    entry_path: &Path,
    output_bin: &Path,
    opts: &BuildOptions,
) -> Result<VerificationReport, CompileError> {
    let target = opts.target.unwrap_or_else(Target::host);
    let mode = opts.verify_mode.unwrap_or(VerifyMode::Hybrid);
    let usage = |message: String| CompileError::new("E0001", "command line", message);
    let use_c = opts.codegen.uses_c(target, opts.protect.enabled).map_err(usage)?;
    if opts.debug && !use_c {
        return Err(usage("-g needs the C backend: it cannot be combined with --safe, --backend asm or another target".into()));
    }
    let (code, report, modules, project, compiler) = on_compiler_stack(|| {
        let project = load_project_for_entry(entry_path)?;
        let program = syntax::loader::load_program_with_project(entry_path, &project)?;
        backend::output::check_paths(&program, &project, output_bin, opts)?;
        let compiler = backend::native::identify(target);
        let (code, report) = if use_c {
            with_c(&program, opts, |checked, files, pooled| {
                // One text for debuggers and for people who read the assembly.
                if opts.debug || opts.keep_asm_path.is_some() {
                    Generated::C(backend::c::emit_c(checked, opts.test_mode, files, pooled))
                } else if !opts.quick {
                    Generated::Units(vec![backend::c::emit_c(checked, opts.test_mode, files, pooled)])
                } else {
                    Generated::Units(backend::c::emit_units(checked, opts.test_mode, pooled))
                }
            })?
        } else {
            let (text, report) = emit_asm(&program, target, mode, opts.test_mode, opts.keep_checks, &opts.opt, &opts.protect)?;
            (Generated::Assembly(text), report)
        };
        Ok((code, report, program.native, project, compiler))
    })?;

    let mut extra_files = opts.extra_c_files.clone();
    for cf in &project.dep_c_files {
        if !extra_files.contains(cf) {
            extra_files.push(cf.clone());
        }
    }
    let mut link_flags = opts.link_flags.clone();
    link_flags.extend(project.dep_link_flags.iter().cloned());

    backend::link::link_with(&LinkJob {
        entry: entry_path,
        code: &code,
        target,
        output: output_bin,
        extra_files: &extra_files,
        link_flags: &link_flags,
        emit_asm: opts.keep_asm_path.as_deref(),
        strip: opts.protect.enabled,
        debug: opts.debug,
        optimize: opts.opt.enabled,
        modules,
    }, compiler)?;
    Ok(report)
}
