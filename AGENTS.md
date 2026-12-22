# AGENTS.md — Writing Verified Oath Code

When writing `.oath` programs, **you cannot underpromise** what a function needs or does. Follow these rules so `oathc verify` passes on the first try:

## Rules Enforced by `oathc`

1. **Exact Effects (`does [...]`)**
   - Functions are **pure, total, and panic-free** by default.
   - Declare **every** effect used (and **no** unused effects):
     - `io::stdout` — `println(...)`
     - `io::stderr` — `eprintln(...)`
     - `io::fs` — `fs::read_to_string(...)`, `fs::write(...)`
     - `alloc` — `Vec::push(...)`, `String::from/push_byte/push_str`, `Arena::alloc`, `Map::insert`, `fs::read_to_string`, `env::args`
     - `env` — `env::args()`
     - `exit` — `process::exit(code)`
     - `diverge` — `while` loops or recursion without `decreases { ... }`
     - `panic` — `panic(...)`
     - `io::stdin` — reserved I/O effect

2. **Mandatory, Non-Trivial Contracts**
   - Any function returning a non-unit type (`-> T`) **must** have an `ensures { ... }` clause referencing `result`.
   - Any function taking `&mut T` **must** actually mutate it and constrain its post-state in `ensures { ... }` (outside `old(...)`).
   - `requires { ... }` must be **satisfiable** (no `requires { false }` or contradictory bounds).
   - `ensures { ... }` must be **non-tautological** (not already implied by types and `requires`, e.g., `ensures { true }` or `ensures { result >= 0 }` on `u64` will be rejected).

3. **Safety & Termination Proofs**
   - Guard integer arithmetic (`+`, `-`, `*`, unary `-`) via `requires` or branch conditions so values stay in `[MIN..=MAX]`.
   - Prove divisors are `!= 0` (and exclude `MIN / -1` for signed types).
   - Prove slice/array/`Vec` indices satisfy `0 <= idx && idx < x.len()`.
   - Prove `Vec::pop()` is only called when `v.len() > 0`.
   - Add `invariant { ... }` and `decreases { ... }` to `while` loops (or declare `does [diverge]`).
   - Add `decreases { ... }` to direct or mutually recursive functions (or declare `does [diverge]`).
   - Use `spec fn` for reusable pure predicates in contracts (erased at runtime, cannot be recursive or called in runtime code).
   - Use `forall i in lo..hi { ... }` for quantified slice/`Vec`/`Arena` preconditions and loop invariants.
   - Keep shift amounts in `[0..bit_width)` and guard left shifts (`<<`) against integer overflow.

## Commands

```bash
oathc verify <file.oath>
oathc verify --json <file.oath>
oathc run <file.oath>
oathc emit-rust <file.oath> [out.rs]
oathc build <file.oath> [-o <binary>]
```
