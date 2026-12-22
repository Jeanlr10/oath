pub mod ast;
pub mod backend_x86;
pub mod codegen;
pub mod elf64;
pub mod interp;
pub mod lexer;
pub mod loader;
pub mod mir;
pub mod parser;
pub mod solver;
pub mod span;
pub mod typecheck;
pub mod verifier;
pub mod x86_64;

use span::Diagnostic;
use std::path::Path;

pub fn compile_and_verify(
    src: &str,
) -> Result<(ast::Program, verifier::VerificationReport), Vec<Diagnostic>> {
    let prog = parser::parse_program(src).map_err(|d| vec![d])?;
    let checked = typecheck::check_program(&prog)?;
    let report = verifier::verify_program(&prog, &checked)?;
    Ok((prog, report))
}

pub fn compile_and_verify_file(
    path: &Path,
) -> Result<(ast::Program, verifier::VerificationReport), Vec<Diagnostic>> {
    let prog = loader::load_program_from_file(path)?;
    let checked = typecheck::check_program(&prog)?;
    let report = verifier::verify_program(&prog, &checked)?;
    Ok((prog, report))
}

pub fn compile_to_elf64_src(src: &str) -> Result<(Vec<u8>, verifier::VerificationReport), Vec<Diagnostic>> {
    let prog = parser::parse_program(src).map_err(|d| vec![d])?;
    let checked = typecheck::check_program(&prog)?;
    let report = verifier::verify_program(&prog, &checked)?;
    let mir = mir::lower_program(&prog, &checked);
    let elf = backend_x86::compile_to_elf64(&mir);
    Ok((elf, report))
}

pub fn compile_to_elf64_file(path: &Path) -> Result<(Vec<u8>, verifier::VerificationReport), Vec<Diagnostic>> {
    let prog = loader::load_program_from_file(path)?;
    let checked = typecheck::check_program(&prog)?;
    let report = verifier::verify_program(&prog, &checked)?;
    let mir = mir::lower_program(&prog, &checked);
    let elf = backend_x86::compile_to_elf64(&mir);
    Ok((elf, report))
}
