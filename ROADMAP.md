# Oath 1.0 Roadmap — Self-Hosting Verified Compiler

Oath 1.0 targets a **fixed-point bootstrapped, self-hosting compiler** written in Oath itself, compiling directly to **x86-64 Linux ELF executables** with zero runtime or external compiler dependency (`rustc`, `gcc`, or `libc`).

```text
stage0 (Rust oathc) ──► compiles compiler/*.oath ──► stage1 (ELF64)
stage1              ──► compiles compiler/*.oath ──► stage2 (ELF64)
stage2              ──► compiles compiler/*.oath ──► stage3 (ELF64)
Assert: sha256(stage2) == sha256(stage3)
```

Every compiler front-end and verification pass (`lexer`, `parser`, `typecheck`, `solver`, `verifier`, `backend`) will carry **zero `io::*` effects**, statically proving no out-of-bounds panics, integer overflows, or hidden side effects inside the compiler itself.

---

## Milestones

### Milestone 1 — Core Language for Compilers *(Complete)*
- [x] Algebraic data types (`enum Name { Unit, Payload(T1, T2) }`)
- [x] Exhaustive pattern matching (`match` with wildcards, literals, and variant bindings)
- [x] Heap-allocated `String` (`String::new`, `String::from`, `.push_byte`, `.push_str`, `.as_str`, `.byte_at`, `.len`, `.is_empty`) tracked with `does [alloc]`
- [x] Compile-time bounds-checked `as` integer casts (narrowing casts require SMT proof)
- [x] Loop control flow (`break` and `continue` with invariant & termination checks)
- [x] Multi-file module loading (`mod name;`)
- [x] `result.field` reasoning in `ensures` clauses for struct-returning functions

### Milestone 2 — System Effects & Standard Collections *(Complete)*
- [x] Real `io::fs` (`fs::read_to_string`, `fs::write`), `io::stderr` (`eprintln`), `env` (`env::args`), and `exit` (`process::exit`)
- [x] Standard `Option<T>` and `Result<T, E>` (with verified `.unwrap()` / `.unwrap_err()` proving `is_some`/`is_ok`/`is_err` and exhaustive `match`)
- [x] Verified arena allocator (`Arena<T>` with bounds-checked `.get(id)`) and deterministic map (`Map<V>` tracking key presence)
- [x] Shrunk debug stack frames (`#[inline(never)]` helpers) so plain `cargo test` passes on default 2 MB threads

### Milestone 3 — Verifier Upgrades for Self-Verification *(Complete)*
- [x] `spec fn` pure specification helpers callable inside `requires`/`ensures`/`invariant` (inlined logically, erased at runtime)
- [x] Bounded quantifiers (`forall i in lo..hi { P }`) for array, slice, and `Vec` invariants (with Skolemization and write-aware loop preservation)
- [x] Bitwise & shift operators (`&`, `|`, `^`, `<<`, `>>`) plus hex (`0x...`) and binary (`0b...`) literals with sound SMT bounds, shift-range, and left-shift overflow proofs
- [x] Nested generic closing angle bracket splitting (`Vec<Option<T>>`)

### Milestone 4 — Direct x86-64 Linux ELF Backend *(Complete)*
- [x] Oath MIR lowering (`src/mir.rs`) with uniform 64-bit slots, short-circuiting control flow, `match`, structs, enums, `Option`/`Result`, `Vec`, `Arena`, `String`, `Map`, and `oathc emit-mir`
- [x] Pure x86-64 machine code encoder (`src/x86_64.rs`) with label binding and `rel32` jump/call patching
- [x] Minimal ELF64 executable writer (`src/elf64.rs`) emitting standalone static binaries (zero `rustc`/`gcc`/`ld`/`libc` dependency)
- [x] Raw Linux syscall runtime (`src/backend_x86.rs`): `mmap` bump allocator with refill, `read`, `write`, `openat`, `close`, `exit_group`, `env::args`, integer/bool/string printing, `Vec`/`Arena`/`String`/`Map`
- [x] `oathc build-elf <file.oath> [-o <bin>]` — all 9 examples verified & executed directly as standalone ELF64 binaries

### Milestone 5 — Self-Hosting Compiler & Fixed-Point Bootstrap *(Complete)*
- [x] Port compiler passes to `compiler/*.oath` (all 227 functions / 6,538 proof obligations verified by Stage 0 with zero underpromising):
  - `compiler/lexer.oath` *(pure + alloc, zero I/O)*
  - `compiler/parser.oath` *(alloc + diverge, zero I/O)*
  - `compiler/checker.oath` *(pure + alloc, zero I/O)*
  - `compiler/backend_x86.oath` *(alloc + diverge, zero I/O)*
  - `compiler/main.oath` *(only module with `io::fs`, `io::stdout`, `io::stderr`, `env`, `exit`)*
- [x] Reproducible fixed-point bootstrap script (`./scripts/bootstrap.sh`) and CI check asserting `sha256(stage2) == sha256(stage3)`
