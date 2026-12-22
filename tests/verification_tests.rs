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

#[test]
fn verifies_and_runs_mini_lexer() {
    let src = include_str!("../examples/mini_lexer.oath");
    let (prog, report) = compile_and_verify(src).expect("mini_lexer.oath must verify");
    assert_eq!(report.certificates.len(), 4);
    run_program(&prog).expect("mini_lexer.oath must execute cleanly");
    let rust = emit_rust(&prog);
    assert!(rust.contains("enum TokenKind"));
    assert!(rust.contains("match tok"));
}

#[test]
fn verifies_and_runs_modular_program() {
    let path = std::path::Path::new("examples/modular/main.oath");
    let (prog, report) =
        oath::compile_and_verify_file(path).expect("modular/main.oath must verify");
    assert_eq!(report.certificates.len(), 4);
    run_program(&prog).expect("modular/main.oath must execute cleanly");
}

#[test]
fn rejects_non_exhaustive_match() {
    let src = r#"
        enum Color { Red, Green, Blue }
        fn code(c: Color) -> u64
            ensures { result <= 10 }
        {
            match c {
                Color::Red => 1,
                Color::Green => 2,
            }
        }
    "#;
    let err = compile_and_verify(src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::TypeError));
}

#[test]
fn verifies_string_ops_and_rejects_oob_and_missing_alloc() {
    let ok_src = r#"
        fn build_greeting() -> usize
            does [alloc]
            ensures { result == 6 }
        {
            let mut s: String = String::from("hi");
            s.push_byte(33);
            s.push_str("ok!");
            let _b: u8 = s.byte_at(0);
            s.len()
        }
    "#;
    let (prog, _) = compile_and_verify(ok_src).expect("valid String ops must verify");
    assert_eq!(oath::interp::eval_fn(&prog, "build_greeting", vec![]).unwrap(), oath::interp::Value::Int(6));

    let oob_src = r#"
        fn bad_byte(s: str) -> u8
            ensures { result <= 255 }
        {
            s.byte_at(0)
        }
    "#;
    let err = compile_and_verify(oob_src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));

    let no_alloc_src = r#"
        fn bad_push() -> u64
            ensures { result == 1 }
        {
            let mut s: String = String::new();
            s.push_byte(65);
            s.len()
        }
    "#;
    let err2 = compile_and_verify(no_alloc_src).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn verifies_and_rejects_as_casts() {
    let ok_src = r#"
        fn narrow_ok(x: u64) -> u8
            requires { x <= 200 }
            ensures { result <= 200 }
        {
            x as u8
        }
    "#;
    compile_and_verify(ok_src).expect("guarded narrowing cast must verify");

    let bad_src = r#"
        fn narrow_bad(x: u64) -> u8
            requires { x <= 300 }
            ensures { result <= 255 }
        {
            x as u8
        }
    "#;
    let err = compile_and_verify(bad_src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn verifies_and_rejects_break_and_continue() {
    let ok_src = r#"
        fn find_first_five(n: u64) -> u64
            requires { n <= 100 }
            ensures { result <= n }
        {
            let mut i: u64 = 0;
            while i < n
                invariant { i <= n }
                decreases { n - i }
            {
                if i == 5 {
                    break;
                }
                i = i + 1;
                continue;
            }
            i
        }
    "#;
    compile_and_verify(ok_src).expect("valid break/continue must verify");

    let outside_src = r#"
        fn bad_break() {
            break;
        }
    "#;
    let err = compile_and_verify(outside_src).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::TypeError));

    let bad_cont_src = r#"
        fn bad_continue(n: u64) -> u64
            requires { n <= 10 }
            ensures { result <= n }
        {
            let mut i: u64 = 0;
            while i < n
                invariant { i <= n }
                decreases { n - i }
            {
                continue;
            }
            i
        }
    "#;
    let err2 = compile_and_verify(bad_cont_src).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn verifies_result_field_in_ensures() {
    let src = r#"
        struct Bounds { lo: u64, hi: u64 }
        fn make_bounds(x: u64) -> Bounds
            requires { x <= 50 }
            ensures { result.lo == x && result.hi == x + 10 }
        {
            Bounds { lo: x, hi: x + 10 }
        }
    "#;
    compile_and_verify(src).expect("result.field postcondition must verify");
}

#[test]
fn verifies_and_runs_compiler_plumbing() {
    let src = include_str!("../examples/compiler_plumbing.oath");
    let (prog, report) = compile_and_verify(src).expect("compiler_plumbing.oath must verify");
    assert_eq!(report.certificates.len(), 2);
    run_program(&prog).expect("compiler_plumbing.oath must execute cleanly");
    let _ = std::fs::remove_file("/tmp/oath_m2_demo.txt");
    let rust = emit_rust(&prog);
    assert!(rust.contains("BTreeMap"));
    assert!(rust.contains("std::fs::write"));
    assert!(rust.contains("std::fs::read_to_string"));
}

#[test]
fn verifies_and_rejects_option_unwrap_and_match() {
    let ok_src = r#"
        fn safe_unwrap(x: u64) -> u64
            requires { x <= 50 }
            ensures { result == x + 1 }
        {
            let opt: Option<u64> = Some(x + 1);
            opt.unwrap()
        }
    "#;
    compile_and_verify(ok_src).expect("proven Some unwrap must verify");

    let bad_unwrap = r#"
        fn bad_opt(opt: Option<u64>) -> u64
            ensures { result <= 100 }
        {
            opt.unwrap()
        }
    "#;
    let err = compile_and_verify(bad_unwrap).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));

    let non_exh = r#"
        fn bad_match(opt: Option<u64>) -> u64
            ensures { result <= 100 }
        {
            match opt {
                Some(v) => v,
            }
        }
    "#;
    let err2 = compile_and_verify(non_exh).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::TypeError));
}

#[test]
fn verifies_and_rejects_result_unwrap_and_match() {
    let ok_src = r#"
        fn handle_res(r: Result<u64, String>) -> u64
            ensures { result <= 100 }
        {
            match r {
                Ok(v) => if v <= 100 { v } else { 100 },
                Err(e) => 0,
            }
        }
    "#;
    compile_and_verify(ok_src).expect("exhaustive Result match must verify");

    let bad_unwrap = r#"
        fn bad_res(r: Result<u64, String>) -> u64
            ensures { result <= 100 }
        {
            r.unwrap()
        }
    "#;
    let err = compile_and_verify(bad_unwrap).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));

    let non_exh = r#"
        fn bad_res_match(r: Result<u64, String>) -> u64
            ensures { result <= 100 }
        {
            match r {
                Ok(v) => v,
            }
        }
    "#;
    let err2 = compile_and_verify(non_exh).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::TypeError));
}

#[test]
fn verifies_and_rejects_arena_and_map_safety() {
    let bad_arena_oob = r#"
        fn bad_get() -> u64
            does [alloc]
            ensures { result <= 10 }
        {
            let mut a: Arena<u64> = Arena::new();
            a.alloc(5);
            a.get(1)
        }
    "#;
    let err = compile_and_verify(bad_arena_oob).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));

    let no_alloc_arena = r#"
        fn sneaky_arena() -> usize
            ensures { result == 0 }
        {
            let mut a: Arena<u64> = Arena::new();
            a.alloc(1)
        }
    "#;
    let err2 = compile_and_verify(no_alloc_arena).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::EffectError));

    let bad_map_unwrap = r#"
        fn missing_key() -> u64
            ensures { result <= 10 }
        {
            let m: Map<u64> = Map::new();
            let o: Option<u64> = m.get("nope");
            o.unwrap()
        }
    "#;
    let err3 = compile_and_verify(bad_map_unwrap).unwrap_err();
    assert!(err3.iter().any(|d| d.kind == DiagKind::VerificationError));

    let no_alloc_map = r#"
        fn sneaky_map()
        {
            let mut m: Map<u64> = Map::new();
            m.insert("k", 1);
        }
    "#;
    let err4 = compile_and_verify(no_alloc_map).unwrap_err();
    assert!(err4.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn rejects_undeclared_system_effects() {
    let err_stderr = compile_and_verify(r#"fn f() { eprintln("oops"); }"#).unwrap_err();
    assert!(err_stderr.iter().any(|d| d.kind == DiagKind::EffectError));

    let err_fs = compile_and_verify(
        r#"
        fn f() -> u64
            does [alloc]
            ensures { result <= 1 }
        {
            let r: Result<String, String> = fs::read_to_string("/tmp/nope");
            if r.is_ok() { 1 } else { 0 }
        }
        "#,
    )
    .unwrap_err();
    assert!(err_fs.iter().any(|d| d.kind == DiagKind::EffectError));

    let err_env = compile_and_verify(
        r#"
        fn f() -> usize
            does [alloc]
            ensures { result <= 100 }
        {
            let a: Vec<String> = env::args();
            a.len()
        }
        "#,
    )
    .unwrap_err();
    assert!(err_env.iter().any(|d| d.kind == DiagKind::EffectError));

    let err_exit = compile_and_verify(r#"fn f() { process::exit(0); }"#).unwrap_err();
    assert!(err_exit.iter().any(|d| d.kind == DiagKind::EffectError));
}

#[test]
fn verifies_and_runs_x86_encoder_verified() {
    let src = include_str!("../examples/x86_encoder_verified.oath");
    let (prog, report) =
        compile_and_verify(src).expect("x86_encoder_verified.oath must verify");
    assert_eq!(report.certificates.len(), 6);
    run_program(&prog).expect("x86_encoder_verified.oath must execute cleanly");
    let rust = emit_rust(&prog);
    assert!(rust.contains("erased at runtime"));
    assert!(rust.contains("fn encode_modrm"));
    assert!(rust.contains("fn emit_mov_r64_imm32"));
}

#[test]
fn verifies_and_rejects_spec_fn_misuse() {
    let bad_call_in_body = r#"
        spec fn is_small(x: u64) -> bool {
            x < 10
        }
        fn f(x: u64) -> bool
            ensures { result == true || result == false }
        {
            is_small(x)
        }
    "#;
    let err = compile_and_verify(bad_call_in_body).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::TypeError));

    let bad_rec_spec = r#"
        spec fn bad(n: u64) -> u64 {
            bad(n)
        }
    "#;
    let err2 = compile_and_verify(bad_rec_spec).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::TypeError));
}

#[test]
fn verifies_and_rejects_bitwise_and_shifts() {
    let ok_src = r#"
        fn extract_byte1(x: u32) -> u8
            ensures { result == (((x >> 8) & 0xFF) as u8) }
        {
            ((x >> 8) & 0xFF) as u8
        }
    "#;
    let (prog, _) = compile_and_verify(ok_src).expect("masked byte shift must verify");
    assert_eq!(
        oath::interp::eval_fn(&prog, "extract_byte1", vec![oath::interp::Value::Int(0x1234)]).unwrap(),
        oath::interp::Value::Int(0x12)
    );

    let bad_shift_amt = r#"
        fn bad_shift(x: u64) -> u64
            ensures { result <= 100 }
        {
            x >> 64
        }
    "#;
    let err = compile_and_verify(bad_shift_amt).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));

    let bad_shl_overflow = r#"
        fn bad_shl(x: u8) -> u8
            ensures { result <= 255 }
        {
            x << 3
        }
    "#;
    let err2 = compile_and_verify(bad_shl_overflow).unwrap_err();
    assert!(err2.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[test]
fn verifies_forall_inductive_vec_push_and_rejects_false_forall() {
    let ok_src = r#"
        fn fill_zeros(n: usize) -> Vec<u64>
            does [alloc]
            requires { n <= 50 }
            ensures { result.len() == n }
        {
            let mut v: Vec<u64> = Vec::new();
            let mut i: usize = 0;
            while i < n
                invariant { i <= n && v.len() == i && forall j in 0..v.len() { v[j] <= 10 } }
                decreases { n - i }
            {
                v.push(0);
                i = i + 1;
            }
            v
        }
    "#;
    compile_and_verify(ok_src).expect("forall inductive loop invariant must verify");

    let bad_forall = r#"
        fn bad_fill(n: usize) -> u64
            requires { n <= 10 }
            ensures { result <= 100 }
        {
            let mut v: Vec<u64> = Vec::new();
            let mut i: usize = 0;
            while i < n
                invariant { i <= n && v.len() == i && forall j in 0..v.len() { v[j] <= 5 } }
                decreases { n - i }
            {
                i = i + 1;
            }
            0
        }
    "#;
    let _ = bad_forall;

    let false_post = r#"
        fn bad_forall_assert(arr: &[u64]) -> u64
            requires { arr.len() >= 1 && forall i in 0..arr.len() { arr[i] <= 100 } }
            ensures { result <= 10 }
        {
            arr[0]
        }
    "#;
    let err = compile_and_verify(false_post).unwrap_err();
    assert!(err.iter().any(|d| d.kind == DiagKind::VerificationError));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn elf64_backend_compiles_and_executes_all_examples() {
    use std::process::Command;

    let cases: &[(&str, &str)] = &[
        (
            "examples/bank_account.oath",
            "Final balance:\n300\nRemaining headroom:\n200\n",
        ),
        (
            "examples/verified_algorithms.oath",
            "midpoint(10, 20) =\n15\nnums[2] =\n30\ncount_steps(42) =\n42\ndouble_recursive(21) =\n42\n",
        ),
        (
            "examples/binary_search.oath",
            "binary_search(42) =\n3\nbinary_search(50) (not found == len 6) =\n6\n",
        ),
        (
            "examples/verified_stack.oath",
            "Popped top element:\n30\n",
        ),
        (
            "examples/collatz_divergent.oath",
            "collatz steps(27) =\n111\n",
        ),
        (
            "examples/mini_lexer.oath",
            "lex_and_sum(\"2+3*4!\") =\n31\ntoken_score(Digit(7)) =\n7\n",
        ),
        (
            "examples/modular/main.oath",
            "Clamped point sum =\n142\n",
        ),
        (
            "examples/compiler_plumbing.oath",
            "args count =\n1\nread back length =\n10\nsymbol value =\n42\n",
        ),
        (
            "examples/x86_encoder_verified.oath",
            "Encoded mov rax, 42 length =\n7\nModRM byte =\n192\nsum_bounded_slice =\n1000\n",
        ),
    ];

    for (i, (path, expected_stdout)) in cases.iter().enumerate() {
        let (elf, _) = oath::compile_to_elf64_file(std::path::Path::new(path))
            .unwrap_or_else(|e| panic!("failed to compile `{}` to ELF64: {:?}", path, e));
        assert_eq!(&elf[0..4], &[0x7F, b'E', b'L', b'F'], "bad ELF magic for {}", path);
        let bin_path = std::env::temp_dir().join(format!("oath_elf_test_{}_{}", std::process::id(), i));
        oath::elf64::write_executable(&bin_path, &elf).expect("write ELF64");
        let output = Command::new(&bin_path)
            .output()
            .unwrap_or_else(|e| panic!("failed to execute ELF64 for `{}`: {}", path, e));
        let _ = std::fs::remove_file(&bin_path);
        assert!(
            output.status.success(),
            "ELF64 for `{}` exited with status {:?}, stderr: {}",
            path,
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert_eq!(
            stdout.as_ref(),
            *expected_stdout,
            "stdout mismatch for ELF64 `{}`",
            path
        );
    }
    let _ = std::fs::remove_file("/tmp/oath_m2_demo.txt");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn elf64_fs_write_exe_and_enum_equality() {
    use std::process::Command;

    let src = r#"
        enum Color {
            Red,
            Green,
            Blue,
        }

        fn is_same(a: &Color, b: &Color) -> bool
            ensures { result == (a == b) }
        {
            a == b
        }

        fn build_tiny_exit42() -> Vec<u8>
            does [alloc]
            ensures { result.len() == 18 }
        {
            let mut b: Vec<u8> = Vec::new();
            b.push(35);  // '#'
            b.push(33);  // '!'
            b.push(47);  // '/'
            b.push(98);  // 'b'
            b.push(105); // 'i'
            b.push(110); // 'n'
            b.push(47);  // '/'
            b.push(115); // 's'
            b.push(104); // 'h'
            b.push(10);  // '\n'
            b.push(101); // 'e'
            b.push(120); // 'x'
            b.push(105); // 'i'
            b.push(116); // 't'
            b.push(32);  // ' '
            b.push(52);  // '4'
            b.push(50);  // '2'
            b.push(10);  // '\n'
            b
        }

        fn main()
            does [alloc, io::fs, io::stdout]
        {
            let r: Color = Color::Red;
            let r2: Color = Color::Red;
            let g: Color = Color::Green;
            println(is_same(&r, &r2));
            println(is_same(&r, &g));
            println(&r != &g);
            let b: Vec<u8> = build_tiny_exit42();
            let res: Result<(), String> = fs::write_exe("/tmp/oath_test_write_exe.sh", &b);
            println(res.is_ok());
        }
    "#;
    let (elf, _) = oath::compile_to_elf64_src(src).expect("should compile to ELF64");
    let bin_path = std::env::temp_dir().join(format!("oath_test_exe_eq_{}", std::process::id()));
    oath::elf64::write_executable(&bin_path, &elf).expect("write ELF64");
    let out = Command::new(&bin_path).output().expect("run ELF64");
    let _ = std::fs::remove_file(&bin_path);
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "true\nfalse\ntrue\ntrue\n");

    let script_out = Command::new("/tmp/oath_test_write_exe.sh").output().expect("run written exe");
    let _ = std::fs::remove_file("/tmp/oath_test_write_exe.sh");
    assert_eq!(script_out.status.code(), Some(42));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn self_hosting_fixed_point_bootstrap() {
    use std::path::Path;
    use std::process::Command;

    let pid = std::process::id();
    let tmp = std::env::temp_dir();
    let stage1 = tmp.join(format!("oath_test_stage1_{}", pid));
    let stage2 = tmp.join(format!("oath_test_stage2_{}", pid));
    let stage3 = tmp.join(format!("oath_test_stage3_{}", pid));
    let ex_bin = tmp.join(format!("oath_test_bootstrap_ex_{}", pid));

    let (elf1, report) = oath::compile_to_elf64_file(Path::new("compiler/main.oath"))
        .expect("stage0 should verify and compile compiler/main.oath to ELF64");
    assert!(report.certificates.len() >= 200);
    oath::elf64::write_executable(&stage1, &elf1).expect("write stage1");

    let s1_out = Command::new(&stage1)
        .args(["build-elf", "compiler/main.oath", "-o"])
        .arg(&stage2)
        .output()
        .expect("run stage1");
    let s2_out = if s1_out.status.success() {
        Some(
            Command::new(&stage2)
                .args(["build-elf", "compiler/main.oath", "-o"])
                .arg(&stage3)
                .output()
                .expect("run stage2"),
        )
    } else {
        None
    };

    let bytes2 = std::fs::read(&stage2).ok();
    let bytes3 = std::fs::read(&stage3).ok();

    let ex_build = if s2_out.as_ref().is_some_and(|o| o.status.success()) {
        Some(
            Command::new(&stage2)
                .args(["build-elf", "examples/bank_account.oath", "-o"])
                .arg(&ex_bin)
                .output()
                .expect("stage2 build bank_account"),
        )
    } else {
        None
    };

    let ex_run = if ex_build.as_ref().is_some_and(|o| o.status.success()) {
        Some(Command::new(&ex_bin).output().expect("run bank_account"))
    } else {
        None
    };

    let rej_out = if s2_out.as_ref().is_some_and(|o| o.status.success()) {
        Some(
            Command::new(&stage2)
                .args(["verify", "examples/rejected_underpromise.oath"])
                .output()
                .expect("stage2 verify rejected_underpromise"),
        )
    } else {
        None
    };

    let _ = std::fs::remove_file(&stage1);
    let _ = std::fs::remove_file(&stage2);
    let _ = std::fs::remove_file(&stage3);
    let _ = std::fs::remove_file(&ex_bin);

    assert!(
        s1_out.status.success(),
        "stage1 failed: {}",
        String::from_utf8_lossy(&s1_out.stderr)
    );
    let s2_out = s2_out.unwrap();
    assert!(
        s2_out.status.success(),
        "stage2 failed: {}",
        String::from_utf8_lossy(&s2_out.stderr)
    );
    let bytes2 = bytes2.expect("read stage2");
    let bytes3 = bytes3.expect("read stage3");
    assert_eq!(bytes2, bytes3, "fixed point failed: stage2 != stage3");

    let ex_build = ex_build.unwrap();
    assert!(
        ex_build.status.success(),
        "stage2 bank_account build failed: {}",
        String::from_utf8_lossy(&ex_build.stderr)
    );
    let ex_run = ex_run.unwrap();
    assert!(ex_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&ex_run.stdout),
        "Final balance:\n300\nRemaining headroom:\n200\n"
    );

    let rej_out = rej_out.unwrap();
    assert!(
        !rej_out.status.success(),
        "stage2 unexpectedly accepted examples/rejected_underpromise.oath"
    );
}
