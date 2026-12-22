pub mod ast;
pub mod codegen;
pub mod interp;
pub mod lexer;
pub mod parser;
pub mod solver;
pub mod span;
pub mod typecheck;
pub mod verifier;

use span::Diagnostic;

pub fn compile_and_verify(
    src: &str,
) -> Result<(ast::Program, verifier::VerificationReport), Vec<Diagnostic>> {
    let prog = parser::parse_program(src).map_err(|d| vec![d])?;
    let checked = typecheck::check_program(&prog)?;
    let report = verifier::verify_program(&prog, &checked)?;
    Ok((prog, report))
}
