# Oath

**Oath** is a Rust-like, formally verified programming language built around a single principle: **an agent can promise no less than what a function needs and does.**

## Rust vs. Rattle vs. Oath

| Guarantee | Rust | Rattle | **Oath** |
|---|---|---|---|
| Memory safety / no mutable aliasing | Yes | Yes | **Yes** |
| Pure, total, panic-free by default | No | Opt-in (`#[total]`) | **Yes (default; no `#[unconfined]`)** |
| Exact effect declarations (`does [...]`) | No | Partial | **Yes (no undeclared *or* unused effects)** |
| Mandatory `ensures` on outputs / `&mut` | No | Opt-in | **Yes** |
| Rejects vacuous `requires { false }` | No | No | **Yes (SMT satisfiability check)** |
| Rejects tautological `ensures { true }` | No | No | **Yes (SMT non-tautology check)** |
| Rejects unused `&mut` parameters | Warning | Allowed | **Hard error (`UnderpromiseError`)** |
| Compile-time overflow / div-0 / bounds proofs | No (runtime panic) | With proofs | **Yes (built-in linear-arithmetic SMT)** |
| Growable `Vec<T>` tracked with `does [alloc]` | Implicit heap | Stdlib | **Yes (`push` requires `alloc`, `pop` proves `len > 0`)** |
| Native executable output | `rustc` | Verified backend | **`oathc build-elf` (standalone x86-64 ELF64, zero `rustc`/`libc`) & `oathc build` (via `rustc -O`)** |

## What Oath Guarantees

1. **Pure, Total, Panic-Free by Default (No `#[unconfined]`)**
   Every function is statically guaranteed to perform no IO, allocate no heap memory, never panic, and always terminate unless it explicitly declares the exact effects it uses in `does [...]` (`io::stdout`, `io::stdin`, `io::fs`, `alloc`, `diverge`, `panic`).
   - **No underpromising**: performing an undeclared effect is a compile error.
   - **No overclaiming**: declaring an effect in `does [...]` that is never actually performed is also a compile error.

2. **Anti-Underpromising Contract Completeness**
   - **Mandatory postconditions**: every function returning a non-unit value (`-> T`) or taking `&mut` parameters **must** have an `ensures` clause constraining `result` and every `&mut` parameter's post-state.
   - **Non-vacuous `requires`**: the built-in linear-arithmetic SMT solver proves that every function's `requires` clause is satisfiable (rejecting cheats like `requires { false }` or `requires { x > 10 && x < 5 }`).
   - **Non-tautological `ensures`**: the solver rejects postconditions already implied by types and `requires` alone (e.g., `ensures { true }` or `ensures { result >= 0 }` on `u64`).
   - **Tight `&mut` capabilities**: requesting `&mut T` without mutating it is rejected; use `&T` instead.

3. **Compile-Time Safety & Termination Proofs**
   - **Integer overflow & underflow**: every `+`, `-`, `*`, and unary `-` on fixed-width integers (`u8`, `u32`, `u64`, `i32`, `i64`, `usize`) must be proved to stay within `[MIN..=MAX]`.
   - **Division & modulo**: divisor `!= 0` (and signed `MIN / -1` exclusion) must be proved statically.
   - **Array, slice, and `Vec<T>` bounds**: indexing `arr[i]` must be proved `0 <= i && i < arr.len()`, and `v.pop()` must be proved `v.len() > 0`.
   - **Struct invariants**: `invariant { ... }` clauses on structs are enforced on construction and on `&mut` function exits.
   - **Termination**: every `while` loop and direct or mutually recursive function requires a `decreases { ... }` measure proved to stay `>= 0` and strictly decrease (unless `does [diverge]` is explicitly declared).
   - **Ownership & aliasing**: move semantics for structs and `Vec<T>`, immutability by default, and no mutable aliasing in function calls.

## Quick Start

```bash
cargo build --release

# Verify a program and print its Verification Certificate
cargo run -- verify examples/bank_account.oath
cargo run -- verify examples/verified_algorithms.oath
cargo run -- verify examples/binary_search.oath
cargo run -- verify examples/verified_stack.oath
cargo run -- verify examples/collatz_divergent.oath

# Emit a machine-readable JSON verification certificate
cargo run -- verify --json examples/verified_stack.oath

# Verify and execute main() in the built-in interpreter
cargo run -- run examples/binary_search.oath

# Verify and transpile to clean Rust source
cargo run -- emit-rust examples/verified_stack.oath

# Verify and compile directly to a native executable via rustc -O
cargo run -- build examples/binary_search.oath -o bsearch && ./bsearch

# See Oath reject underpromising & unsafe shortcuts with source snippets
cargo run -- verify examples/rejected_underpromise.oath

# Run the test suite
cargo test
```

## Examples

### Struct Invariants & Exact `&mut` Contracts

```rust
struct Account {
    balance: u64,
    limit: u64,
    invariant { balance <= limit }
}

fn deposit(acc: &mut Account, amount: u64)
    requires { amount > 0 && acc.balance + amount <= acc.limit }
    ensures { acc.balance == old(acc.balance) + amount && acc.limit == old(acc.limit) }
{
    acc.balance = acc.balance + amount;
}
```

### Growable `Vec<T>` with Explicit `does [alloc]`

```rust
fn stack_demo() -> u64
    does [alloc]
    ensures { result == 30 }
{
    let mut stack: Vec<u64> = Vec::new();
    assert(stack.is_empty());
    stack.push(10);
    stack.push(20);
    stack.push(30);
    assert(stack.len() == 3);
    let top: u64 = stack.pop();
    assert(stack.len() == 2);
    top
}
```

### Explicit Non-Termination (`does [diverge]`) Still Proves Safety

```rust
fn collatz_bounded_steps(start: u64) -> u64
    does [diverge]
    requires { start >= 1 && start <= 1000000 }
    ensures { result <= 10000 }
{
    let mut n: u64 = start;
    let mut steps: u64 = 0;
    while n > 1 && steps < 10000 && n <= 1000000000
        invariant { n >= 1 && steps <= 10000 }
    {
        if n % 2 == 0 {
            n = n / 2;
        } else {
            n = 3 * n + 1;
        }
        steps = steps + 1;
    }
    steps
}
```

## Oath 1.0 — Self-Hosting Fixed-Point Compiler

Oath 1.0 includes a self-hosting compiler written in Oath itself (`compiler/*.oath`), targeting a direct x86-64 Linux ELF64 backend with zero `rustc`, `gcc`, `ld`, or `libc` dependency:

```text
stage0 (Rust oathc) ──► compiles compiler/main.oath ──► stage1 (ELF64)
stage1              ──► compiles compiler/main.oath ──► stage2 (ELF64)
stage2              ──► compiles compiler/main.oath ──► stage3 (ELF64)
Assert: sha256(stage2) == sha256(stage3)
```

All 227 functions (6,538 proof obligations) pass Stage 0 verification with zero underpromising, and only `compiler/main.oath` declares OS I/O effects:

- `compiler/lexer.oath` — *pure + `alloc`, zero I/O*
- `compiler/parser.oath` — *`alloc` + `diverge`, zero I/O*
- `compiler/checker.oath` — *pure + `alloc`, zero I/O*
- `compiler/backend_x86.oath` — *`alloc` + `diverge`, zero I/O*
- `compiler/main.oath` — *only module with `io::fs`, `io::stdout`, `io::stderr`, `env`, `exit`*

Run the reproducible fixed-point bootstrap (builds Stage 0 → 1 → 2 → 3, checks `sha256(stage2) == sha256(stage3)`, executes examples with Stage 2, and verifies `examples/rejected_underpromise.oath` is rejected):

```bash
./scripts/bootstrap.sh
```

## Oath 1.0 Roadmap

All five milestones toward the **fixed-point self-hosting Oath compiler** are complete — see [ROADMAP.md](ROADMAP.md).
- **Milestone 1** *(Complete)*: `enum`, exhaustive `match`, `String`/byte ops, verified `as` casts, `break`/`continue`, multi-file `mod`, and `result.field` in `ensures`.
- **Milestone 2** *(Complete)*: `io::fs`, `io::stderr`, `env`, `exit`, verified `Option<T>`/`Result<T, E>` (with compile-time checked `.unwrap()`), `Arena<T>`, and deterministic `Map<V>`.
- **Milestone 3** *(Complete)*: `spec fn` pure specification helpers, bounded `forall i in lo..hi { P }` quantifiers, bitwise/shift operators (`&`, `|`, `^`, `<<`, `>>`), and hex/binary literals with sound SMT proofs.
- **Milestone 4** *(Complete)*: Direct x86-64 Linux ELF64 backend (`oathc build-elf` & `oathc emit-mir`) with zero `rustc`/`gcc`/`ld`/`libc` dependency.
- **Milestone 5** *(Complete)*: Self-hosting compiler (`compiler/{lexer,parser,checker,backend_x86,main}.oath`) with reproducible fixed-point bootstrap (`sha256(stage2) == sha256(stage3)`).

## For AI Agents

See [AGENTS.md](AGENTS.md) for a concise guide to writing Oath programs that pass verification without underpromising.

## License

This project is licensed under the **MIT / Apache-2.0 Dual License with Radical AI Copyleft Condition (Version 1.0)** — see [LICENSE](LICENSE) for full terms.
