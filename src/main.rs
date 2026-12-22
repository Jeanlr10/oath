use oath::codegen::emit_rust;
use oath::compile_and_verify_file;
use oath::elf64;
use oath::interp::run_program;
use oath::loader;
use oath::mir;
use oath::typecheck;
use oath::verifier::VerificationReport;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

fn print_usage() {
    eprintln!("oathc — Oath Verified Language Compiler");
    eprintln!();
    eprintln!("USAGE:");
    eprintln!("  oathc verify [--json] <file.oath>   Verify safety, effects, and anti-underpromising contracts");
    eprintln!("  oathc run <file.oath>               Verify and execute main()");
    eprintln!("  oathc emit-rust <file.oath> [out]   Verify and emit verified Rust source");
    eprintln!("  oathc emit-mir <file.oath>          Verify and print Oath MIR");
    eprintln!("  oathc build <file.oath> [-o <bin>]  Verify and compile via rustc -O");
    eprintln!("  oathc build-elf <file.oath> [-o <bin>]  Verify and emit standalone x86-64 ELF64 (zero rustc/libc)");
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn print_json_report(path: &str, report: &VerificationReport) {
    let total_ob: usize = report.certificates.iter().map(|c| c.obligations_proved).sum();
    println!("{{");
    println!("  \"file\": \"{}\",", json_escape(path));
    println!("  \"verified\": true,");
    println!("  \"total_obligations\": {},", total_ob);
    println!("  \"functions\": [");
    for (i, cert) in report.certificates.iter().enumerate() {
        let effs: Vec<String> = cert
            .effects
            .iter()
            .map(|e| format!("\"{}\"", json_escape(&e.to_string())))
            .collect();
        let comma = if i + 1 < report.certificates.len() { "," } else { "" };
        println!(
            "    {{\"name\": \"{}\", \"obligations_proved\": {}, \"total\": {}, \"non_vacuous_requires\": {}, \"non_trivial_ensures\": {}, \"effects\": [{}]}}{}",
            json_escape(&cert.name),
            cert.obligations_proved,
            cert.total,
            cert.non_vacuous_requires,
            cert.non_trivial_ensures,
            effs.join(", "),
            comma
        );
    }
    println!("  ]");
    println!("}}");
}

fn default_bin_name(path: &str) -> PathBuf {
    let pb = PathBuf::from(path);
    let stem = pb
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("oath_out");
    PathBuf::from(stem)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        print_usage();
        process::exit(1);
    }

    let cmd = args[1].as_str();
    let mut json_mode = false;
    let path: &str;
    let extra_args: &[String];

    if cmd == "verify" && args[2] == "--json" {
        if args.len() < 4 {
            print_usage();
            process::exit(1);
        }
        json_mode = true;
        path = &args[3];
        extra_args = &args[4..];
    } else {
        path = &args[2];
        extra_args = &args[3..];
    }

    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read `{}`: {}", path, e);
            process::exit(1);
        }
    };

    let (prog, report) = match compile_and_verify_file(Path::new(path)) {
        Ok(ok) => ok,
        Err(diags) => {
            eprintln!(
                "Verification FAILED for `{}` ({} error{}):\n",
                path,
                diags.len(),
                if diags.len() == 1 { "" } else { "s" }
            );
            for d in diags {
                eprintln!("{}", d.render_with_source(path, &src));
            }
            process::exit(1);
        }
    };

    match cmd {
        "verify" => {
            if json_mode {
                print_json_report(path, &report);
                return;
            }
            println!("VERIFIED: `{}`", path);
            println!("------------------------------------------------------------");
            for cert in &report.certificates {
                let eff_str = if cert.effects.is_empty() {
                    "pure, total, panic-free".to_string()
                } else {
                    cert.effects
                        .iter()
                        .map(|e| e.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                println!(
                    "  fn {:<20} | obligations: {:>2} | effects: [{}]",
                    cert.name, cert.obligations_proved, eff_str
                );
            }
            println!("------------------------------------------------------------");
            let total_ob: usize = report.certificates.iter().map(|c| c.obligations_proved).sum();
            println!(
                "All {} function(s) passed: {} proof obligation(s) discharged, zero underpromising.",
                report.certificates.len(),
                total_ob
            );
        }
        "run" => match run_program(&prog) {
            Ok(_) => {}
            Err(e) => {
                eprintln!("runtime error: {}", e);
                process::exit(1);
            }
        },
        "emit-rust" => {
            let rust_src = emit_rust(&prog);
            if let Some(out_path) = extra_args.first() {
                if let Err(e) = fs::write(out_path, &rust_src) {
                    eprintln!("error: failed to write `{}`: {}", out_path, e);
                    process::exit(1);
                }
                println!("Emitted verified Rust to `{}`", out_path);
            } else {
                print!("{}", rust_src);
            }
        }
        "emit-mir" => {
            let loaded = loader::load_program_from_file(Path::new(path)).unwrap_or_else(|diags| {
                for d in diags {
                    eprintln!("{}", d.render_with_source(path, &src));
                }
                process::exit(1);
            });
            let checked = typecheck::check_program(&loaded).unwrap_or_else(|diags| {
                for d in diags {
                    eprintln!("{}", d.render_with_source(path, &src));
                }
                process::exit(1);
            });
            let m = mir::lower_program(&loaded, &checked);
            print!("{}", mir::format_mir(&m));
        }
        "build-elf" => {
            let out_bin = if extra_args.len() >= 2 && extra_args[0] == "-o" {
                PathBuf::from(&extra_args[1])
            } else if extra_args.is_empty() {
                default_bin_name(path)
            } else {
                eprintln!("error: unexpected arguments to `build-elf`; expected `oathc build-elf <file.oath> [-o <bin>]`");
                process::exit(1);
            };

            let (elf, _report) = oath::compile_to_elf64_file(Path::new(path)).unwrap_or_else(|diags| {
                for d in diags {
                    eprintln!("{}", d.render_with_source(path, &src));
                }
                process::exit(1);
            });
            if let Err(e) = elf64::write_executable(&out_bin, &elf) {
                eprintln!("error: failed to write ELF64 `{}`: {}", out_bin.display(), e);
                process::exit(1);
            }
            println!(
                "Built standalone verified x86-64 ELF64: `{}` ({} bytes, zero rustc/libc)",
                out_bin.display(),
                elf.len()
            );
        }
        "build" => {
            let out_bin = if extra_args.len() >= 2 && extra_args[0] == "-o" {
                PathBuf::from(&extra_args[1])
            } else if extra_args.is_empty() {
                default_bin_name(path)
            } else {
                eprintln!("error: unexpected arguments to `build`; expected `oathc build <file.oath> [-o <bin>]`");
                process::exit(1);
            };

            let rust_src = emit_rust(&prog);
            let tmp_rs = env::temp_dir().join(format!("oath_build_{}.rs", process::id()));
            if let Err(e) = fs::write(&tmp_rs, &rust_src) {
                eprintln!("error: failed to write temporary file `{}`: {}", tmp_rs.display(), e);
                process::exit(1);
            }

            let status = Command::new("rustc")
                .arg("-O")
                .arg(&tmp_rs)
                .arg("-o")
                .arg(&out_bin)
                .status();

            let _ = fs::remove_file(&tmp_rs);

            match status {
                Ok(st) if st.success() => {
                    println!("Built verified native binary: `{}`", out_bin.display());
                }
                Ok(st) => {
                    eprintln!("error: `rustc` failed with status {}", st);
                    process::exit(1);
                }
                Err(e) => {
                    eprintln!("error: failed to invoke `rustc`: {}", e);
                    process::exit(1);
                }
            }
        }
        _ => {
            eprintln!("unknown command `{}`", cmd);
            print_usage();
            process::exit(1);
        }
    }
}
