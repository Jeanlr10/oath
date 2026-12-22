use crate::ast::Program;
use crate::parser::{parse_program, resolve_enum_types};
use crate::span::{DiagKind, Diagnostic, Span};
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

pub fn load_program_from_file(path: &Path) -> Result<Program, Vec<Diagnostic>> {
    let mut visited = HashSet::new();
    let mut merged = Program {
        mods: Vec::new(),
        structs: Vec::new(),
        enums: Vec::new(),
        functions: Vec::new(),
    };
    let mut diags = Vec::new();
    load_module(path, &mut visited, &mut merged, &mut diags);
    if !diags.is_empty() {
        return Err(diags);
    }
    resolve_enum_types(&mut merged);
    Ok(merged)
}

fn load_module(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    merged: &mut Program,
    diags: &mut Vec<Diagnostic>,
) {
    let canonical = match fs::canonicalize(path) {
        Ok(c) => c,
        Err(e) => {
            diags.push(Diagnostic::new(
                DiagKind::ParseError,
                Span::default(),
                format!("failed to resolve module `{}`: {}", path.display(), e),
            ));
            return;
        }
    };
    if !visited.insert(canonical.clone()) {
        return;
    }
    let src = match fs::read_to_string(&canonical) {
        Ok(s) => s,
        Err(e) => {
            diags.push(Diagnostic::new(
                DiagKind::ParseError,
                Span::default(),
                format!("failed to read module `{}`: {}", canonical.display(), e),
            ));
            return;
        }
    };
    let prog = match parse_program(&src) {
        Ok(p) => p,
        Err(d) => {
            diags.push(Diagnostic::new(
                d.kind,
                d.span,
                format!("in `{}`: {}", path.display(), d.message),
            ));
            return;
        }
    };

    let base_dir = canonical.parent().unwrap_or_else(|| Path::new("."));
    for (mod_name, mspan) in &prog.mods {
        let file_candidate = base_dir.join(format!("{}.oath", mod_name));
        let dir_candidate = base_dir.join(mod_name).join("mod.oath");
        if file_candidate.exists() {
            load_module(&file_candidate, visited, merged, diags);
        } else if dir_candidate.exists() {
            load_module(&dir_candidate, visited, merged, diags);
        } else {
            diags.push(Diagnostic::new(
                DiagKind::ParseError,
                *mspan,
                format!(
                    "module `{}` not found (expected `{}` or `{}`)",
                    mod_name,
                    file_candidate.display(),
                    dir_candidate.display()
                ),
            ));
        }
    }

    merged.structs.extend(prog.structs);
    merged.enums.extend(prog.enums);
    merged.functions.extend(prog.functions);
}
