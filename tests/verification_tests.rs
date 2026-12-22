use oath::codegen::emit_rust;
use oath::compile_and_verify;
use oath::interp::run_program;
use oath::span::DiagKind;

#[test]
fn verifies_and_runs_bank_account() {
    let src = include_str!("../examples/bank_account.oath");
    let (prog, report) = compile_and_verify(src).expect("bank_account.oath must verify");
    assert_eq!(report.certificates.len(), 4);
    assert!(report.certificates.iter().all(|c| c.total));
    run_program(&prog).expect("bank_account.oath must execute cleanly");
    let rust = emit_rust(&prog);
    assert!(rust.contains("struct Account"));
    assert!(rust.contains("fn deposit"));
}

#[test]
fn verifies_and_runs_verified_algorithms() {
    let src = include_str!("../examples/verified_algorithms.oath");
    let (prog, report) = compile_and_verify(src).expect("verified_algorithms.oath must verify");
    assert_eq!(report.certificates.len(), 6);
    assert!(report.certificates.iter().all(|c| c.total));
    run_program(&prog).expect("verified_algorithms.oath must execute cleanly");
}

#[test]
fn rejects_missing_ensures_underpromise() {
    let src = r#"
        fn inc(x: u64) -> u64
            requires { x < 100 }
        {
            x + 1
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::UnderpromiseError));
}

#[test]
fn rejects_tautological_ensures_true() {
    let src = r#"
        fn inc(x: u64) -> u64
            requires { x < 100 }
            ensures { true }
        {
            x + 1
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::UnderpromiseError));
}

#[test]
fn rejects_tautological_ensures_u64_non_negative() {
    let src = r#"
        fn inc(x: u64) -> u64
            requires { x < 100 }
            ensures { result >= 0 }
        {
            x + 1
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::UnderpromiseError));
}

#[test]
fn rejects_unsatisfiable_requires() {
    let src = r#"
        fn cheat(x: u64) -> u64
            requires { x > 10 && x < 5 }
            ensures { result == 999 }
        {
            x
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::UnderpromiseError));
}

#[test]
fn rejects_undeclared_io_effect() {
    let src = r#"
        fn sneaky(x: u64) {
            println(x);
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn rejects_unused_declared_effect() {
    let src = r#"
        fn overclaim(x: u64) -> u64
            does [io::stdout]
            requires { x < 100 }
            ensures { result == x + 1 }
        {
            x + 1
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn rejects_unused_mut_param() {
    let src = r#"
        fn fake_mut(x: &mut u64)
            ensures { *x == old(*x) }
        {
            let y = *x;
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::UnderpromiseError));
}

#[test]
fn rejects_potential_integer_overflow() {
    let src = r#"
        fn bad_add(a: u8, b: u8) -> u8
            ensures { result == a + b }
        {
            a + b
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn rejects_division_by_zero() {
    let src = r#"
        fn bad_div(a: u64, b: u64) -> u64
            ensures { result <= a }
        {
            a / b
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn rejects_out_of_bounds_index() {
    let src = r#"
        fn bad_get(arr: &[u64], idx: usize) -> u64
            requires { idx <= arr.len() }
            ensures { result == arr[idx] }
        {
            arr[idx]
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn rejects_loop_without_decreases_or_diverge() {
    let src = r#"
        fn maybe_forever(n: u64) -> u64
            requires { n <= 10 }
            ensures { result == n }
        {
            let mut i: u64 = 0;
            while i < n
                invariant { i <= n }
            {
                i = i + 1;
            }
            i
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn rejects_mutable_aliasing() {
    let src = r#"
        struct Pair { x: u64 }
        fn bump(a: &mut Pair, b: &Pair)
            requires { a.x < 100 && b.x < 100 }
            ensures { a.x == old(a.x) + 1 }
        {
            a.x = a.x + 1;
        }
        fn caller()
            ensures { true }
        {
            let mut p = Pair { x: 1 };
            bump(&mut p, &p);
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::BorrowError));
}

#[test]
fn rejects_struct_invariant_violation() {
    let src = r#"
        struct Account {
            balance: u64,
            limit: u64,
            invariant { balance <= limit }
        }
        fn bad_deposit(acc: &mut Account, amount: u64)
            requires { amount > 0 && acc.balance + amount <= 1000000 }
            ensures { acc.balance == old(acc.balance) + amount }
        {
            acc.balance = acc.balance + amount;
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn verifies_and_runs_binary_search() {
    let src = include_str!("../examples/binary_search.oath");
    let (prog, report) = compile_and_verify(src).expect("binary_search.oath must verify");
    assert_eq!(report.certificates.len(), 2);
    assert!(report.certificates.iter().all(|c| c.total));
    run_program(&prog).expect("binary_search.oath must execute cleanly");
    let rust = emit_rust(&prog);
    assert!(rust.contains("fn binary_search"));
}

#[test]
fn verifies_and_runs_verified_stack() {
    let src = include_str!("../examples/verified_stack.oath");
    let (prog, report) = compile_and_verify(src).expect("verified_stack.oath must verify");
    assert_eq!(report.certificates.len(), 2);
    assert!(report
        .certificates
        .iter()
        .all(|c| c.effects.contains(&oath::ast::Effect::Alloc)));
    run_program(&prog).expect("verified_stack.oath must execute cleanly");
    let rust = emit_rust(&prog);
    assert!(rust.contains("Vec<u64>"));
    assert!(rust.contains("Vec::new()"));
    assert!(rust.contains("statically proved non-empty by oathc"));
}

#[test]
fn verifies_and_runs_collatz_divergent() {
    let src = include_str!("../examples/collatz_divergent.oath");
    let (prog, report) = compile_and_verify(src).expect("collatz_divergent.oath must verify");
    assert_eq!(report.certificates.len(), 2);
    assert!(report
        .certificates
        .iter()
        .all(|c| c.effects.contains(&oath::ast::Effect::Diverge)));
    run_program(&prog).expect("collatz_divergent.oath must execute cleanly");
}

#[test]
fn rejects_vec_push_without_alloc_effect() {
    let src = r#"
        fn sneaky_alloc() -> u64
            ensures { result == 1 }
        {
            let mut v: Vec<u64> = Vec::new();
            v.push(42);
            v.len()
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn rejects_unused_alloc_effect() {
    let src = r#"
        fn fake_alloc(x: u64) -> u64
            does [alloc]
            requires { x < 100 }
            ensures { result == x + 1 }
        {
            x + 1
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn rejects_vec_pop_when_potentially_empty() {
    let src = r#"
        fn bad_pop() -> u64
            ensures { result < 100 }
        {
            let mut v: Vec<u64> = Vec::new();
            v.pop()
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn verifies_mutual_recursion_with_decreases() {
    let src = r#"
        fn ping(n: u64) -> u64
            requires { n <= 100 }
            ensures { result <= n }
            decreases { n }
        {
            if n == 0 {
                0
            } else {
                pong(n - 1)
            }
        }
        fn pong(n: u64) -> u64
            requires { n <= 100 }
            ensures { result <= n }
            decreases { n }
        {
            if n == 0 {
                0
            } else {
                ping(n - 1)
            }
        }
    "#;
    let (_, report) = compile_and_verify(src).expect("mutual recursion with valid decreases must verify");
    assert_eq!(report.certificates.len(), 2);
    assert!(report.certificates.iter().all(|c| c.total));
}

#[test]
fn rejects_mutual_recursion_non_decreasing() {
    let src = r#"
        fn ping(n: u64) -> u64
            requires { n <= 100 }
            ensures { result <= n }
            decreases { n }
        {
            if n == 0 {
                0
            } else {
                pong(n)
            }
        }
        fn pong(n: u64) -> u64
            requires { n <= 100 }
            ensures { result <= n }
            decreases { n }
        {
            if n == 0 {
                0
            } else {
                ping(n - 1)
            }
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn renders_source_snippet_diagnostic() {
    let src = "fn f(x: u64) -> u64 {\n    x\n}\n";
    let err = compile_and_verify(src).unwrap_err();
    let rendered = err[0].render_with_source("test.oath", src);
    assert!(rendered.contains("error[underpromise error]"));
    assert!(rendered.contains("--> test.oath:1:1"));
    assert!(rendered.contains("fn f(x: u64) -> u64 {"));
    assert!(rendered.contains("^"));
}
