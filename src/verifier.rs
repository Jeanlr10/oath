use crate::ast::*;
use crate::solver::{CmpOp, Formula, SatResult, Solver, Term};
use crate::span::{DiagKind, Diagnostic, Span};
use crate::typecheck::CheckedProgram;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct FnCertificate {
    pub name: String,
    pub effects: Vec<Effect>,
    pub obligations_proved: usize,
    pub non_vacuous_requires: bool,
    pub non_trivial_ensures: bool,
    pub total: bool,
}

#[derive(Debug, Clone)]
pub struct VerificationReport {
    pub certificates: Vec<FnCertificate>,
}

pub fn verify_program(
    prog: &Program,
    checked: &CheckedProgram,
) -> Result<VerificationReport, Vec<Diagnostic>> {
    let mut diags = Vec::new();
    let mut certificates = Vec::new();
    let solver = Solver::new();

    let fn_defs: HashMap<String, &FnDef> = prog
        .functions
        .iter()
        .map(|f| (f.name.clone(), f))
        .collect();

    // 1. Check struct invariants are satisfiable (non-vacuous)
    for s in &prog.structs {
        if !s.invariants.is_empty() {
            let mut env = HashMap::new();
            let mut var_types = HashMap::new();
            let mut bounds = Vec::new();
            for field in &s.fields {
                let t = Term::Var(field.name.clone());
                env.insert(field.name.clone(), t.clone());
                var_types.insert(field.name.clone(), field.ty.clone());
                add_type_bounds(&t, &field.ty, &mut bounds);
            }
            let mut inv_forms = bounds;
            for inv in &s.invariants {
                if let Some(f) = expr_to_formula(inv, &env, &env, None, &checked.structs) {
                    inv_forms.push(f);
                }
            }
            if solver.check_sat(&Formula::and(inv_forms)) == SatResult::Unsat {
                diags.push(
                    Diagnostic::new(
                        DiagKind::UnderpromiseError,
                        s.span,
                        format!("struct `{}` has unsatisfiable invariant", s.name),
                    )
                    .with_note("a struct invariant must be satisfiable by at least one valid field assignment"),
                );
            }
        }
    }

    // 2. Verify each function
    for f in &prog.functions {
        let mut verifier = FnVerifier {
            f,
            checked,
            fn_defs: &fn_defs,
            solver: &solver,
            diags: &mut diags,
            obligations_proved: 0,
            fresh_counter: 0,
            loop_stack: Vec::new(),
        };
        let cert = verifier.verify_fn();
        certificates.push(cert);
    }

    if diags.is_empty() {
        Ok(VerificationReport { certificates })
    } else {
        Err(diags)
    }
}

#[derive(Debug, Clone)]
struct LoopCtx {
    invariants: Vec<Expr>,
    decreases: Option<Expr>,
    dec_before: Option<Term>,
    break_states: Vec<SymState>,
}

struct FnVerifier<'a> {
    f: &'a FnDef,
    checked: &'a CheckedProgram,
    fn_defs: &'a HashMap<String, &'a FnDef>,
    solver: &'a Solver,
    diags: &'a mut Vec<Diagnostic>,
    obligations_proved: usize,
    fresh_counter: usize,
    loop_stack: Vec<LoopCtx>,
}

#[derive(Debug, Clone)]
struct SymState {
    assumptions: Vec<Formula>,
    env: HashMap<String, Term>,
    old_env: HashMap<String, Term>,
    var_types: HashMap<String, Type>,
    returned: bool,
    broke: bool,
    continued: bool,
}

impl<'a> FnVerifier<'a> {
    fn fresh_var(&mut self, prefix: &str) -> String {
        self.fresh_counter += 1;
        format!("{}#{}", prefix, self.fresh_counter)
    }

    fn verify_fn(&mut self) -> FnCertificate {
        let mut state = SymState {
            assumptions: Vec::new(),
            env: HashMap::new(),
            old_env: HashMap::new(),
            var_types: HashMap::new(),
            returned: false,
            broke: false,
            continued: false,
        };

        // Initialize parameter symbols, type bounds, and struct invariants
        for p in &self.f.params {
            self.init_var(&mut state, &p.name, &p.ty, false);
        }
        state.old_env = state.env.clone();

        // Add `requires` clauses to assumptions
        let mut req_formulas = Vec::new();
        for req in &self.f.requires {
            if let Some(form) = expr_to_formula(req, &state.env, &state.old_env, None, &self.checked.structs) {
                req_formulas.push(form.clone());
                state.assumptions.push(form);
            }
        }

        // === ANTI-UNDERPROMISING CHECKS ===
        // 1. Non-vacuous `requires`: assumptions must be satisfiable!
        let non_vacuous_requires = self.solver.check_sat(&Formula::and(state.assumptions.clone())) != SatResult::Unsat;
        if !non_vacuous_requires {
            self.diags.push(
                Diagnostic::new(
                    DiagKind::UnderpromiseError,
                    self.f.span,
                    format!(
                        "function `{}` has unsatisfiable/vacuous `requires` precondition",
                        self.f.name
                    ),
                )
                .with_note("an agent cannot cheat verification by making a function uncallable (e.g. `requires { false }`)"),
            );
        }

        let mut_params: Vec<&Param> = self
            .f
            .params
            .iter()
            .filter(|p| matches!(p.ty, Type::MutRef(_)))
            .collect();
        let needs_ensures = self.f.ret_ty != Type::Unit || !mut_params.is_empty();

        // 2. Mandatory `ensures` for non-unit return or `&mut` params
        let mut non_trivial_ensures = true;
        if needs_ensures && self.f.ensures.is_empty() {
            non_trivial_ensures = false;
            self.diags.push(
                Diagnostic::new(
                    DiagKind::UnderpromiseError,
                    self.f.span,
                    format!(
                        "function `{}` must declare `ensures` to specify its return value and/or `&mut` mutations",
                        self.f.name
                    ),
                )
                .with_note("Oath forbids underpromising what a function produces or mutates"),
            );
        }

        // 3. Output coverage: `result` must be constrained if return type != (), and each `&mut` param must be constrained
        if !self.f.ensures.is_empty() {
            if self.f.ret_ty != Type::Unit && !self.f.ensures.iter().any(expr_mentions_result) {
                non_trivial_ensures = false;
                self.diags.push(
                    Diagnostic::new(
                        DiagKind::UnderpromiseError,
                        self.f.span,
                        format!(
                            "function `{}` returns `{}` but its `ensures` clause does not constrain `result`",
                            self.f.name, self.f.ret_ty
                        ),
                    )
                    .with_note("every non-unit return value must be constrained in `ensures`"),
                );
            }
            for mp in &mut_params {
                if !self
                    .f
                    .ensures
                    .iter()
                    .any(|e| expr_mentions_var_outside_old(e, &mp.name))
                {
                    non_trivial_ensures = false;
                    self.diags.push(
                        Diagnostic::new(
                            DiagKind::UnderpromiseError,
                            mp.span,
                            format!(
                                "function `{}` mutates `&mut` parameter `{}` but does not constrain its post-state in `ensures`",
                                self.f.name, mp.name
                            ),
                        )
                        .with_note("every `&mut` parameter must have its post-state specified in `ensures`"),
                    );
                }
            }

            // 4. Non-tautological `ensures`: check that `assumptions && output_type_bounds && !ensures` is SAT!
            // If it's UNSAT, then `ensures` is already guaranteed by the types and `requires` alone (vacuous promise!).
            if non_vacuous_requires && needs_ensures {
                let mut post_state = state.clone();
                let res_term = if self.f.ret_ty != Type::Unit {
                    let rname = "result".to_string();
                    self.init_var(&mut post_state, &rname, &self.f.ret_ty, false);
                    Some(Term::Var(rname))
                } else {
                    None
                };
                // Give `&mut` params fresh unconstrained post-state values within their type bounds
                for mp in &mut_params {
                    self.havoc_var(&mut post_state, &mp.name);
                }
                let mut ens_forms = Vec::new();
                for ens in &self.f.ensures {
                    if let Some(form) = expr_to_formula(
                        ens,
                        &post_state.env,
                        &post_state.old_env,
                        res_term.as_ref(),
                        &self.checked.structs,
                    ) {
                        ens_forms.push(form);
                    }
                }
                if !ens_forms.is_empty() {
                    let combined_ens = Formula::and(ens_forms);
                    if self.solver.prove(&post_state.assumptions, &combined_ens) {
                        non_trivial_ensures = false;
                        self.diags.push(
                            Diagnostic::new(
                                DiagKind::UnderpromiseError,
                                self.f.span,
                                format!(
                                    "function `{}` has a vacuous/tautological `ensures` clause",
                                    self.f.name
                                ),
                            )
                            .with_note("`ensures` is already implied by parameter/return types and `requires` alone; it must genuinely constrain the output (e.g. `ensures { true }` or `ensures { result >= 0 }` on `u64` is rejected)"),
                        );
                    }
                }
            }
        }

        // === SYMBOLIC EXECUTION & VERIFICATION ===
        if non_vacuous_requires {
            let entry_dec = self.f.decreases.as_ref().and_then(|d| {
                self.eval_pure_term(d, &state)
            });
            if let (Some(dec_expr), Some(dec_term)) = (&self.f.decreases, &entry_dec) {
                self.prove_obligation(
                    &state.assumptions,
                    &Formula::Cmp(CmpOp::Ge, dec_term.clone(), Term::Const(0)),
                    dec_expr.span,
                    "function `decreases` measure must be non-negative on entry",
                );
            }

            let states = self.verify_block(&self.f.body, vec![state], entry_dec.as_ref());
            for (st, val_opt) in states {
                if !st.returned {
                    self.check_postconditions(&st, val_opt.as_ref(), self.f.body.span);
                }
            }
        }

        let effects: Vec<Effect> = self.f.does.iter().map(|(e, _)| *e).collect();
        let total = !effects.contains(&Effect::Diverge) && !effects.contains(&Effect::Panic);
        FnCertificate {
            name: self.f.name.clone(),
            effects,
            obligations_proved: self.obligations_proved,
            non_vacuous_requires,
            non_trivial_ensures,
            total,
        }
    }

    fn init_var(&mut self, state: &mut SymState, name: &str, ty: &Type, is_fresh: bool) {
        let sym = if is_fresh {
            self.fresh_var(name)
        } else {
            name.to_string()
        };
        let t = Term::Var(sym.clone());
        state.env.insert(name.to_string(), t.clone());
        state.var_types.insert(name.to_string(), ty.clone());
        let base_ty = ty.strip_ref();
        add_type_bounds(&t, base_ty, &mut state.assumptions);

        match base_ty {
            Type::Struct(sname) => {
                if let Some(sdef) = self.checked.structs.get(sname) {
                    let mut field_env = HashMap::new();
                    for f in &sdef.fields {
                        let fk = format!("{}.{}", name, f.name);
                        let fsym = if is_fresh {
                            self.fresh_var(&fk)
                        } else {
                            fk.clone()
                        };
                        let ft = Term::Var(fsym);
                        state.env.insert(fk, ft.clone());
                        field_env.insert(f.name.clone(), ft.clone());
                        add_type_bounds(&ft, &f.ty, &mut state.assumptions);
                    }
                    for inv in &sdef.invariants {
                        if let Some(form) =
                            expr_to_formula(inv, &field_env, &field_env, None, &self.checked.structs)
                        {
                            state.assumptions.push(form);
                        }
                    }
                }
            }
            Type::Slice(_) | Type::Vec(_) | Type::Str | Type::String => {
                let len_k = format!("{}#len", name);
                let lsym = if is_fresh {
                    self.fresh_var(&len_k)
                } else {
                    len_k.clone()
                };
                let lt = Term::Var(lsym);
                state.env.insert(len_k, lt.clone());
                add_type_bounds(&lt, &Type::Usize, &mut state.assumptions);
            }
            Type::Array(_, n) => {
                let len_k = format!("{}#len", name);
                state.env.insert(len_k, Term::Const(*n as i128));
            }
            Type::Enum(ename) => {
                if let Some(edef) = self.checked.enums.get(ename) {
                    let tag_k = format!("{}#tag", name);
                    let tsym = if is_fresh {
                        self.fresh_var(&tag_k)
                    } else {
                        tag_k.clone()
                    };
                    let tag_t = Term::Var(tsym);
                    state.env.insert(tag_k, tag_t.clone());
                    if !edef.variants.is_empty() {
                        state.assumptions.push(Formula::Cmp(CmpOp::Ge, tag_t.clone(), Term::Const(0)));
                        state.assumptions.push(Formula::Cmp(
                            CmpOp::Lt,
                            tag_t,
                            Term::Const(edef.variants.len() as i128),
                        ));
                    }
                    let max_arity = edef.variants.iter().map(|v| v.fields.len()).max().unwrap_or(0);
                    for i in 0..max_arity {
                        let pk = format!("{}#p{}", name, i);
                        let psym = if is_fresh {
                            self.fresh_var(&pk)
                        } else {
                            pk.clone()
                        };
                        state.env.insert(pk, Term::Var(psym));
                    }
                }
            }
            _ => {}
        }
    }

    fn havoc_var(&mut self, state: &mut SymState, name: &str) {
        if let Some(ty) = state.var_types.get(name).cloned() {
            self.init_var(state, name, &ty, true);
        }
    }

    fn prove_obligation(
        &mut self,
        assumptions: &[Formula],
        goal: &Formula,
        span: Span,
        msg: impl Into<String>,
    ) -> bool {
        if self.solver.prove(assumptions, goal) {
            self.obligations_proved += 1;
            true
        } else {
            self.diags
                .push(Diagnostic::new(DiagKind::VerificationError, span, msg));
            false
        }
    }

    fn check_postconditions(&mut self, state: &SymState, res_term: Option<&Term>, span: Span) {
        // Check struct invariants for all `&mut` struct params at exit
        for p in &self.f.params {
            if let Type::MutRef(inner) = &p.ty {
                if let Type::Struct(sname) = inner.as_ref() {
                    if let Some(sdef) = self.checked.structs.get(sname) {
                        let mut fenv = HashMap::new();
                        for fd in &sdef.fields {
                            let fk = format!("{}.{}", p.name, fd.name);
                            if let Some(t) = state.env.get(&fk) {
                                fenv.insert(fd.name.clone(), t.clone());
                            }
                        }
                        for inv in &sdef.invariants {
                            if let Some(form) = expr_to_formula(inv, &fenv, &fenv, None, &self.checked.structs) {
                                self.prove_obligation(
                                    &state.assumptions,
                                    &form,
                                    span,
                                    format!(
                                        "struct invariant for `{}` on `&mut` parameter `{}` not preserved on exit",
                                        sname, p.name
                                    ),
                                );
                            }
                        }
                    }
                }
            }
        }

        let mut post_env = state.env.clone();
        if let Some(rt) = res_term {
            if let Term::Var(rvar) = rt {
                if let Type::Struct(sname) = &self.f.ret_ty {
                    if let Some(sdef) = self.checked.structs.get(sname) {
                        for fd in &sdef.fields {
                            if let Some(val) = state.env.get(&format!("{}.{}", rvar, fd.name)).cloned() {
                                post_env.insert(format!("result.{}", fd.name), val);
                            }
                        }
                    }
                }
                if let Some(l) = state.env.get(&format!("{}#len", rvar)).cloned() {
                    post_env.insert("result#len".to_string(), l);
                }
            }
        }

        for ens in &self.f.ensures {
            if let Some(form) =
                expr_to_formula(ens, &post_env, &state.old_env, res_term, &self.checked.structs)
            {
                self.prove_obligation(
                    &state.assumptions,
                    &form,
                    ens.span,
                    format!("postcondition (`ensures`) of `{}` could not be proved", self.f.name),
                );
            }
        }
    }

    fn verify_block(
        &mut self,
        block: &Block,
        mut states: Vec<SymState>,
        entry_dec: Option<&Term>,
    ) -> Vec<(SymState, Option<Term>)> {
        for stmt in &block.stmts {
            let mut next_states = Vec::new();
            for st in states {
                if st.returned || st.broke || st.continued {
                    next_states.push(st);
                } else {
                    next_states.extend(self.verify_stmt(stmt, st, entry_dec));
                }
            }
            states = next_states;
        }
        let mut results = Vec::new();
        for st in states {
            if st.returned || st.broke || st.continued {
                results.push((st, None));
            } else if let Some(tail) = &block.tail {
                let evals = self.verify_expr(tail, st, Some(&self.f.ret_ty), entry_dec);
                for (nst, val) in evals {
                    results.push((nst, Some(val)));
                }
            } else {
                results.push((st, None));
            }
        }
        results
    }

    fn verify_stmt(
        &mut self,
        stmt: &Stmt,
        state: SymState,
        entry_dec: Option<&Term>,
    ) -> Vec<SymState> {
        match stmt {
            Stmt::Let {
                name,
                ty,
                init,
                ..
            } => {
                let inferred = ty.clone().unwrap_or_else(|| self.infer_expr_type(init, &state));
                let evals = self.verify_expr(init, state, Some(&inferred), entry_dec);
                let mut out = Vec::new();
                for (mut st, val) in evals {
                    st.env.insert(name.clone(), val.clone());
                    st.var_types.insert(name.clone(), inferred.clone());
                    add_type_bounds(&val, inferred.strip_ref(), &mut st.assumptions);
                    if let Term::Var(ref src) = val {
                        if src != name {
                            if let Some(l) = st.env.get(&format!("{}#len", src)).cloned() {
                                st.env.insert(format!("{}#len", name), l);
                            }
                            if let Type::Struct(sname) = inferred.strip_ref() {
                                if let Some(sdef) = self.checked.structs.get(sname) {
                                    for f in &sdef.fields {
                                        if let Some(fv) =
                                            st.env.get(&format!("{}.{}", src, f.name)).cloned()
                                        {
                                            st.env.insert(format!("{}.{}", name, f.name), fv);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Propagate struct fields or array length if init was StructInit / ArrayLit / Var
                    self.bind_composite(&mut st, name, init, &inferred);
                    out.push(st);
                }
                out
            }
            Stmt::Assign {
                target,
                value,
                span,
            } => {
                let root = target.root_var().to_string();
                let target_ty = self.target_type(target, &state);
                match target {
                    AssignTarget::Var(v, _) => {
                        let evals = self.verify_expr(value, state, Some(&target_ty), entry_dec);
                        let mut out = Vec::new();
                        for (mut st, val) in evals {
                            st.env.insert(v.clone(), val.clone());
                            add_type_bounds(&val, target_ty.strip_ref(), &mut st.assumptions);
                            self.bind_composite(&mut st, v, value, &target_ty);
                            out.push(st);
                        }
                        out
                    }
                    AssignTarget::Field { base, field, .. } => {
                        let evals = self.verify_expr(value, state, Some(&target_ty), entry_dec);
                        let mut out = Vec::new();
                        for (mut st, val) in evals {
                            let fk = format!("{}.{}", base, field);
                            st.env.insert(fk, val.clone());
                            add_type_bounds(&val, target_ty.strip_ref(), &mut st.assumptions);
                            // Note: struct invariant is checked at function exit / call boundaries
                            out.push(st);
                        }
                        out
                    }
                    AssignTarget::Index { base, index, span: isp } => {
                        let idx_evals = self.verify_expr(index, state, Some(&Type::Usize), entry_dec);
                        let mut out = Vec::new();
                        for (st1, idx_term) in idx_evals {
                            // Prove bounds: 0 <= idx < base#len
                            let len_term = st1
                                .env
                                .get(&format!("{}#len", base))
                                .cloned()
                                .unwrap_or_else(|| Term::Var(format!("{}#len", base)));
                            self.prove_obligation(
                                &st1.assumptions,
                                &Formula::and(vec![
                                    Formula::Cmp(CmpOp::Ge, idx_term.clone(), Term::Const(0)),
                                    Formula::Cmp(CmpOp::Lt, idx_term.clone(), len_term),
                                ]),
                                *isp,
                                format!("array index out of bounds in assignment to `{}`", base),
                            );
                            let val_evals = self.verify_expr(value, st1, Some(&target_ty), entry_dec);
                            for (mut st2, val) in val_evals {
                                let elem_k = format!("{}[{}]", root, idx_term);
                                st2.env.insert(elem_k, val);
                                out.push(st2);
                            }
                        }
                        let _ = span;
                        out
                    }
                }
            }
            Stmt::Assert { expr, span } => {
                if let Some(form) =
                    expr_to_formula(expr, &state.env, &state.old_env, None, &self.checked.structs)
                {
                    self.prove_obligation(
                        &state.assumptions,
                        &form,
                        *span,
                        "compile-time `assert` could not be proved",
                    );
                    let mut st = state;
                    st.assumptions.push(form);
                    vec![st]
                } else {
                    vec![state]
                }
            }
            Stmt::Return { value, span } => {
                if let Some(v) = value {
                    let evals = self.verify_expr(v, state, Some(&self.f.ret_ty), entry_dec);
                    let mut out = Vec::new();
                    for (mut st, val) in evals {
                        self.check_postconditions(&st, Some(&val), *span);
                        st.returned = true;
                        out.push(st);
                    }
                    out
                } else {
                    let mut st = state;
                    self.check_postconditions(&st, None, *span);
                    st.returned = true;
                    vec![st]
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                span,
            } => {
                // 1. Base case: prove all invariants hold on entry
                for inv in invariants {
                    if let Some(form) = expr_to_formula(
                        inv,
                        &state.env,
                        &state.old_env,
                        None,
                        &self.checked.structs,
                    ) {
                        self.prove_obligation(
                            &state.assumptions,
                            &form,
                            inv.span,
                            "loop invariant could not be proved on loop entry",
                        );
                    }
                }

                // Collect modified variables in loop body
                let mut modified = HashSet::new();
                collect_modified_vars_block(body, &mut modified);

                // 2. Inductive step: havoc modified vars, assume invariants && cond
                let mut ind_state = state.clone();
                for v in &modified {
                    self.havoc_var(&mut ind_state, v);
                }
                for inv in invariants {
                    if let Some(form) = expr_to_formula(
                        inv,
                        &ind_state.env,
                        &ind_state.old_env,
                        None,
                        &self.checked.structs,
                    ) {
                        ind_state.assumptions.push(form);
                    }
                }
                let cond_form_ind = expr_to_formula(
                    cond,
                    &ind_state.env,
                    &ind_state.old_env,
                    None,
                    &self.checked.structs,
                );
                if let Some(cf) = cond_form_ind {
                    ind_state.assumptions.push(cf);
                }

                // Only verify body if loop entry condition + invariant is reachable
                let mut break_exits: Vec<SymState> = Vec::new();
                if self.solver.check_sat(&Formula::and(ind_state.assumptions.clone())) != SatResult::Unsat {
                    let dec_before = decreases.as_ref().and_then(|d| {
                        let t = self.eval_pure_term(d, &ind_state)?;
                        self.prove_obligation(
                            &ind_state.assumptions,
                            &Formula::Cmp(CmpOp::Ge, t.clone(), Term::Const(0)),
                            d.span,
                            "loop `decreases` measure must be >= 0 while loop condition holds",
                        );
                        Some(t)
                    });

                    self.loop_stack.push(LoopCtx {
                        invariants: invariants.clone(),
                        decreases: decreases.clone(),
                        dec_before: dec_before.clone(),
                        break_states: Vec::new(),
                    });
                    let after_body = self.verify_block(body, vec![ind_state], entry_dec);
                    if let Some(ctx) = self.loop_stack.pop() {
                        break_exits = ctx.break_states;
                    }
                    for (bst, _) in after_body {
                        if bst.returned || bst.broke || bst.continued {
                            continue;
                        }
                        for inv in invariants {
                            if let Some(form) = expr_to_formula(
                                inv,
                                &bst.env,
                                &bst.old_env,
                                None,
                                &self.checked.structs,
                            ) {
                                self.prove_obligation(
                                    &bst.assumptions,
                                    &form,
                                    inv.span,
                                    "loop invariant is not preserved by loop body",
                                );
                            }
                        }
                        if let (Some(dec_expr), Some(d_before)) = (decreases, &dec_before) {
                            if let Some(d_after) = self.eval_pure_term(dec_expr, &bst) {
                                self.prove_obligation(
                                    &bst.assumptions,
                                    &Formula::and(vec![
                                        Formula::Cmp(CmpOp::Ge, d_after.clone(), Term::Const(0)),
                                        Formula::Cmp(CmpOp::Lt, d_after, d_before.clone()),
                                    ]),
                                    dec_expr.span,
                                    "loop `decreases` measure does not strictly decrease (cannot prove termination)",
                                );
                            }
                        }
                    }
                }

                // 3. Post-loop state: normal exit (havoc + invariants + !cond) plus any reachable `break` exits
                let mut post_state = state;
                for v in &modified {
                    self.havoc_var(&mut post_state, v);
                }
                for inv in invariants {
                    if let Some(form) = expr_to_formula(
                        inv,
                        &post_state.env,
                        &post_state.old_env,
                        None,
                        &self.checked.structs,
                    ) {
                        post_state.assumptions.push(form);
                    }
                }
                if let Some(cf) = expr_to_formula(
                    cond,
                    &post_state.env,
                    &post_state.old_env,
                    None,
                    &self.checked.structs,
                ) {
                    post_state.assumptions.push(Formula::not(cf));
                }
                let _ = span;
                let mut exits = vec![post_state];
                exits.extend(break_exits);
                exits
            }
            Stmt::Break(_) => {
                let mut st = state;
                if let Some(ctx) = self.loop_stack.last_mut() {
                    let mut exit_st = st.clone();
                    exit_st.broke = false;
                    ctx.break_states.push(exit_st);
                }
                st.broke = true;
                vec![st]
            }
            Stmt::Continue(sp) => {
                let mut st = state;
                if let Some(ctx) = self.loop_stack.last().cloned() {
                    for inv in &ctx.invariants {
                        if let Some(form) = expr_to_formula(
                            inv,
                            &st.env,
                            &st.old_env,
                            None,
                            &self.checked.structs,
                        ) {
                            self.prove_obligation(
                                &st.assumptions,
                                &form,
                                *sp,
                                "loop invariant is not preserved at `continue`",
                            );
                        }
                    }
                    if let (Some(dec_expr), Some(d_before)) = (&ctx.decreases, &ctx.dec_before) {
                        if let Some(d_after) = self.eval_pure_term(dec_expr, &st) {
                            self.prove_obligation(
                                &st.assumptions,
                                &Formula::and(vec![
                                    Formula::Cmp(CmpOp::Ge, d_after.clone(), Term::Const(0)),
                                    Formula::Cmp(CmpOp::Lt, d_after, d_before.clone()),
                                ]),
                                *sp,
                                "loop `decreases` measure does not strictly decrease at `continue`",
                            );
                        }
                    }
                }
                st.continued = true;
                vec![st]
            }
            Stmt::Expr { expr, .. } => {
                let evals = self.verify_expr(expr, state, None, entry_dec);
                evals.into_iter().map(|(s, _)| s).collect()
            }
        }
    }

    fn bind_composite(&mut self, st: &mut SymState, name: &str, init: &Expr, ty: &Type) {
        match &init.kind {
            ExprKind::StructInit { name: sname, fields } => {
                for (fname, fexpr) in fields {
                    if let Some(ft) = self.eval_pure_term(fexpr, st) {
                        st.env.insert(format!("{}.{}", name, fname), ft);
                    }
                }
                let _ = sname;
            }
            ExprKind::ArrayLit(elems) => {
                st.env
                    .insert(format!("{}#len", name), Term::Const(elems.len() as i128));
                for (i, e) in elems.iter().enumerate() {
                    if let Some(et) = self.eval_pure_term(e, st) {
                        st.env.insert(format!("{}[{}]", name, i), et);
                    }
                }
            }
            ExprKind::VecNew | ExprKind::StringNew => {
                st.env.insert(format!("{}#len", name), Term::Const(0));
            }
            ExprKind::StrLit(s) => {
                st.env
                    .insert(format!("{}#len", name), Term::Const(s.len() as i128));
            }
            ExprKind::StringFrom(inner) => {
                if let ExprKind::StrLit(s) = &inner.kind {
                    st.env
                        .insert(format!("{}#len", name), Term::Const(s.len() as i128));
                } else if let Some(src) = extract_root_var(inner) {
                    if let Some(l) = st.env.get(&format!("{}#len", src)).cloned() {
                        st.env.insert(format!("{}#len", name), l);
                    }
                }
            }
            ExprKind::MethodCall {
                receiver,
                method,
                ..
            } if method == "as_str" => {
                if let Some(src) = extract_root_var(receiver) {
                    if let Some(l) = st.env.get(&format!("{}#len", src)).cloned() {
                        st.env.insert(format!("{}#len", name), l);
                    }
                }
            }
            ExprKind::EnumInit {
                enum_name,
                variant,
                args,
            } => {
                if let Some(edef) = self.checked.enums.get(enum_name) {
                    if let Some(vidx) = edef.variants.iter().position(|v| &v.name == variant) {
                        st.env
                            .insert(format!("{}#tag", name), Term::Const(vidx as i128));
                    }
                }
                for (i, a) in args.iter().enumerate() {
                    if let Some(at) = self.eval_pure_term(a, st) {
                        st.env.insert(format!("{}#p{}", name, i), at);
                    }
                }
            }
            ExprKind::Var(src) => {
                if let Some(l) = st.env.get(&format!("{}#len", src)).cloned() {
                    st.env.insert(format!("{}#len", name), l);
                }
                if let Some(t) = st.env.get(&format!("{}#tag", src)).cloned() {
                    st.env.insert(format!("{}#tag", name), t);
                }
                for i in 0..8 {
                    let key = format!("{}#p{}", src, i);
                    if let Some(p) = st.env.get(&key).cloned() {
                        st.env.insert(format!("{}#p{}", name, i), p);
                    }
                }
                if let Type::Struct(sname) = ty.strip_ref() {
                    if let Some(sdef) = self.checked.structs.get(sname) {
                        for f in &sdef.fields {
                            if let Some(v) = st.env.get(&format!("{}.{}", src, f.name)).cloned() {
                                st.env.insert(format!("{}.{}", name, f.name), v);
                            }
                        }
                    }
                }
            }
            _ => {
                if let Type::Array(_, n) = ty.strip_ref() {
                    st.env.insert(format!("{}#len", name), Term::Const(*n as i128));
                }
            }
        }
    }

    fn verify_expr(
        &mut self,
        expr: &Expr,
        state: SymState,
        expected: Option<&Type>,
        entry_dec: Option<&Term>,
    ) -> Vec<(SymState, Term)> {
        match &expr.kind {
            ExprKind::IntLit(v) => vec![(state, Term::Const(*v))],
            ExprKind::BoolLit(b) => vec![(state, Term::Const(if *b { 1 } else { 0 }))],
            ExprKind::StrLit(s) => {
                let mut st = state;
                let sv = self.fresh_var("str");
                st.env.insert(format!("{}#len", sv), Term::Const(s.len() as i128));
                vec![(st, Term::Var(sv))]
            }
            ExprKind::UnitLit => vec![(state, Term::Const(0))],
            ExprKind::StringNew => {
                let mut st = state;
                let sv = self.fresh_var("String");
                st.env.insert(format!("{}#len", sv), Term::Const(0));
                vec![(st, Term::Var(sv))]
            }
            ExprKind::StringFrom(inner) => {
                let evals = self.verify_expr(inner, state, Some(&Type::Str), entry_dec);
                let mut out = Vec::new();
                for (mut st, t) in evals {
                    let sv = self.fresh_var("String");
                    if let ExprKind::StrLit(s) = &inner.kind {
                        st.env.insert(format!("{}#len", sv), Term::Const(s.len() as i128));
                    } else if let Term::Var(ref src) = t {
                        if let Some(l) = st.env.get(&format!("{}#len", src)).cloned() {
                            st.env.insert(format!("{}#len", sv), l);
                        }
                    }
                    out.push((st, Term::Var(sv)));
                }
                out
            }
            ExprKind::Cast { expr: inner, ty } => {
                let evals = self.verify_expr(inner, state, None, entry_dec);
                let mut out = Vec::new();
                for (st, t) in evals {
                    if let Some((min_v, max_v)) = ty.int_bounds() {
                        let goal = Formula::and(vec![
                            Formula::Cmp(CmpOp::Ge, t.clone(), Term::Const(min_v)),
                            Formula::Cmp(CmpOp::Le, t.clone(), Term::Const(max_v)),
                        ]);
                        self.prove_obligation(
                            &st.assumptions,
                            &goal,
                            expr.span,
                            format!(
                                "narrowing cast to `{}` may overflow or truncate (must prove value fits in [{}..={}])",
                                ty, min_v, max_v
                            ),
                        );
                    }
                    out.push((st, t));
                }
                out
            }
            ExprKind::Var(name) => {
                let t = state
                    .env
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| Term::Var(name.clone()));
                vec![(state, t)]
            }
            ExprKind::Unary { op, expr: inner } => {
                let evals = self.verify_expr(inner, state, expected, entry_dec);
                let mut out = Vec::new();
                for (st, t) in evals {
                    match op {
                        UnaryOp::Neg => {
                            let res = Term::neg(t);
                            let ty = expected
                                .cloned()
                                .unwrap_or_else(|| self.infer_expr_type(inner, &st));
                            self.check_int_bounds(&st.assumptions, &res, &ty, expr.span, "negation");
                            out.push((st, res));
                        }
                        UnaryOp::Ref | UnaryOp::MutRef | UnaryOp::Deref => out.push((st, t)),
                        UnaryOp::Not => {
                            let v = Term::Var(self.fresh_var("not"));
                            out.push((st, v));
                        }
                    }
                }
                out
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let ty = expected
                    .cloned()
                    .filter(|t| t.is_int())
                    .unwrap_or_else(|| self.infer_expr_type(expr, &state));
                let l_evals = self.verify_expr(lhs, state, Some(&ty), entry_dec);
                let mut out = Vec::new();
                for (st1, lt) in l_evals {
                    let r_evals = self.verify_expr(rhs, st1, Some(&ty), entry_dec);
                    for (st2, rt) in r_evals {
                        match op {
                            BinOp::Add => {
                                let res = Term::add(lt.clone(), rt);
                                self.check_int_bounds(&st2.assumptions, &res, &ty, expr.span, "addition");
                                out.push((st2, res));
                            }
                            BinOp::Sub => {
                                let res = Term::sub(lt.clone(), rt);
                                self.check_int_bounds(&st2.assumptions, &res, &ty, expr.span, "subtraction");
                                out.push((st2, res));
                            }
                            BinOp::Mul => {
                                let res = Term::mul(lt.clone(), rt);
                                self.check_int_bounds(&st2.assumptions, &res, &ty, expr.span, "multiplication");
                                out.push((st2, res));
                            }
                            BinOp::Div | BinOp::Mod => {
                                // Prove divisor != 0
                                self.prove_obligation(
                                    &st2.assumptions,
                                    &Formula::Cmp(CmpOp::Ne, rt.clone(), Term::Const(0)),
                                    expr.span,
                                    "potential division/modulo by zero (cannot prove divisor != 0)",
                                );
                                // For signed integers, prove !(a == MIN && b == -1)
                                if let Some((min_v, _)) = ty.int_bounds() {
                                    if min_v < 0 {
                                        let no_overflow = Formula::not(Formula::and(vec![
                                            Formula::Cmp(CmpOp::Eq, lt.clone(), Term::Const(min_v)),
                                            Formula::Cmp(CmpOp::Eq, rt.clone(), Term::Const(-1)),
                                        ]));
                                        self.prove_obligation(
                                            &st2.assumptions,
                                            &no_overflow,
                                            expr.span,
                                            format!("potential signed division overflow ({}::MIN / -1)", ty),
                                        );
                                    }
                                }
                                let res = if *op == BinOp::Div {
                                    Term::Div(Box::new(lt.clone()), Box::new(rt))
                                } else {
                                    Term::Mod(Box::new(lt.clone()), Box::new(rt))
                                };
                                out.push((st2, res));
                            }
                            _ => {
                                let v = Term::Var(self.fresh_var("cmp"));
                                out.push((st2, v));
                            }
                        }
                    }
                }
                out
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                // Verify any operations inside `cond` itself
                let cond_states = self.verify_expr(cond, state, Some(&Type::Bool), entry_dec);
                let mut out = Vec::new();
                for (st, _) in cond_states {
                    let cf = expr_to_formula(
                        cond,
                        &st.env,
                        &st.old_env,
                        None,
                        &self.checked.structs,
                    );
                    // Then branch
                    let mut then_st = st.clone();
                    if let Some(ref f) = cf {
                        then_st.assumptions.push(f.clone());
                    }
                    if self.solver.check_sat(&Formula::and(then_st.assumptions.clone())) != SatResult::Unsat {
                        for (nst, val) in self.verify_block(then_block, vec![then_st], entry_dec) {
                            out.push((nst, val.unwrap_or(Term::Const(0))));
                        }
                    }
                    // Else branch
                    let mut else_st = st;
                    if let Some(ref f) = cf {
                        else_st.assumptions.push(Formula::not(f.clone()));
                    }
                    if self.solver.check_sat(&Formula::and(else_st.assumptions.clone())) != SatResult::Unsat {
                        if let Some(eb) = else_block {
                            for (nst, val) in self.verify_block(eb, vec![else_st], entry_dec) {
                                out.push((nst, val.unwrap_or(Term::Const(0))));
                            }
                        } else {
                            out.push((else_st, Term::Const(0)));
                        }
                    }
                }
                out
            }
            ExprKind::Field { base, field } => {
                if let ExprKind::Var(v) = &base.kind {
                    let fk = format!("{}.{}", v, field);
                    let t = state
                        .env
                        .get(&fk)
                        .cloned()
                        .unwrap_or_else(|| Term::Var(fk));
                    return vec![(state, t)];
                }
                let evals = self.verify_expr(base, state, None, entry_dec);
                evals
                    .into_iter()
                    .map(|(st, bt)| (st, Term::Var(format!("{}.{}", bt, field))))
                    .collect()
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                if method == "len" {
                    if let ExprKind::Var(v) = &receiver.kind {
                        let lk = format!("{}#len", v);
                        let t = state
                            .env
                            .get(&lk)
                            .cloned()
                            .unwrap_or_else(|| Term::Var(lk));
                        return vec![(state, t)];
                    }
                } else if method == "is_empty" {
                    let v = Term::Var(self.fresh_var("is_empty"));
                    return vec![(state, v)];
                } else if method == "as_str" && args.is_empty() {
                    if let Some(v) = extract_root_var(receiver) {
                        let t = state
                            .env
                            .get(&v)
                            .cloned()
                            .unwrap_or_else(|| Term::Var(v));
                        return vec![(state, t)];
                    }
                } else if method == "byte_at" && args.len() == 1 {
                    let recv_name = extract_root_var(receiver).unwrap_or_else(|| "str".to_string());
                    let idx_evals = self.verify_expr(&args[0], state, Some(&Type::Usize), entry_dec);
                    let mut out = Vec::new();
                    for (mut st, idx_t) in idx_evals {
                        let len_t = st
                            .env
                            .get(&format!("{}#len", recv_name))
                            .cloned()
                            .unwrap_or_else(|| Term::Var(format!("{}#len", recv_name)));
                        self.prove_obligation(
                            &st.assumptions,
                            &Formula::and(vec![
                                Formula::Cmp(CmpOp::Ge, idx_t.clone(), Term::Const(0)),
                                Formula::Cmp(CmpOp::Lt, idx_t, len_t),
                            ]),
                            expr.span,
                            format!("byte index out of bounds on `{}`", recv_name),
                        );
                        let bv = Term::Var(self.fresh_var("byte"));
                        add_type_bounds(&bv, &Type::U8, &mut st.assumptions);
                        out.push((st, bv));
                    }
                    return out;
                } else if method == "push_byte" && args.len() == 1 {
                    let recv_name = extract_root_var(receiver).unwrap_or_else(|| "String".to_string());
                    let val_evals = self.verify_expr(&args[0], state, Some(&Type::U8), entry_dec);
                    let mut out = Vec::new();
                    for (mut st, _) in val_evals {
                        let len_k = format!("{}#len", recv_name);
                        let old_len = st
                            .env
                            .get(&len_k)
                            .cloned()
                            .unwrap_or_else(|| Term::Var(len_k.clone()));
                        let new_len = Term::add(old_len, Term::Const(1));
                        self.prove_obligation(
                            &st.assumptions,
                            &Formula::Cmp(CmpOp::Le, new_len.clone(), Term::Const(u64::MAX as i128)),
                            expr.span,
                            format!("`{}.push_byte(...)` may overflow `String` length (`usize::MAX`)", recv_name),
                        );
                        st.env.insert(len_k, new_len);
                        out.push((st, Term::Const(0)));
                    }
                    return out;
                } else if method == "push_str" && args.len() == 1 {
                    let recv_name = extract_root_var(receiver).unwrap_or_else(|| "String".to_string());
                    let val_evals = self.verify_expr(&args[0], state, Some(&Type::Str), entry_dec);
                    let mut out = Vec::new();
                    for (mut st, arg_t) in val_evals {
                        let len_k = format!("{}#len", recv_name);
                        let old_len = st
                            .env
                            .get(&len_k)
                            .cloned()
                            .unwrap_or_else(|| Term::Var(len_k.clone()));
                        let add_len = if let ExprKind::StrLit(s) = &args[0].kind {
                            Term::Const(s.len() as i128)
                        } else if let Term::Var(ref src) = arg_t {
                            st.env
                                .get(&format!("{}#len", src))
                                .cloned()
                                .unwrap_or_else(|| Term::Var(format!("{}#len", src)))
                        } else {
                            Term::Var(self.fresh_var("slen"))
                        };
                        let new_len = Term::add(old_len, add_len);
                        self.prove_obligation(
                            &st.assumptions,
                            &Formula::Cmp(CmpOp::Le, new_len.clone(), Term::Const(u64::MAX as i128)),
                            expr.span,
                            format!("`{}.push_str(...)` may overflow `String` length (`usize::MAX`)", recv_name),
                        );
                        st.env.insert(len_k, new_len);
                        out.push((st, Term::Const(0)));
                    }
                    return out;
                } else if method == "push" && args.len() == 1 {
                    let recv_name = extract_root_var(receiver).unwrap_or_else(|| "vec".to_string());
                    let elem_ty = match state.var_types.get(&recv_name).map(|t| t.strip_ref()) {
                        Some(Type::Vec(elem)) => (**elem).clone(),
                        _ => Type::I64,
                    };
                    let val_evals = self.verify_expr(&args[0], state, Some(&elem_ty), entry_dec);
                    let mut out = Vec::new();
                    for (mut st, val_term) in val_evals {
                        let len_k = format!("{}#len", recv_name);
                        let old_len = st
                            .env
                            .get(&len_k)
                            .cloned()
                            .unwrap_or_else(|| Term::Var(len_k.clone()));
                        let new_len = Term::add(old_len.clone(), Term::Const(1));
                        self.prove_obligation(
                            &st.assumptions,
                            &Formula::Cmp(CmpOp::Le, new_len.clone(), Term::Const(u64::MAX as i128)),
                            expr.span,
                            format!("`{}.push(...)` may overflow `Vec` length (`usize::MAX`)", recv_name),
                        );
                        st.env.insert(format!("{}[{}]", recv_name, old_len), val_term);
                        st.env.insert(len_k, new_len);
                        out.push((st, Term::Const(0)));
                    }
                    return out;
                } else if method == "pop" && args.is_empty() {
                    let mut st = state;
                    let recv_name = extract_root_var(receiver).unwrap_or_else(|| "vec".to_string());
                    let elem_ty = match st.var_types.get(&recv_name).map(|t| t.strip_ref()) {
                        Some(Type::Vec(elem)) => (**elem).clone(),
                        _ => Type::I64,
                    };
                    let len_k = format!("{}#len", recv_name);
                    let old_len = st
                        .env
                        .get(&len_k)
                        .cloned()
                        .unwrap_or_else(|| Term::Var(len_k.clone()));
                    self.prove_obligation(
                        &st.assumptions,
                        &Formula::Cmp(CmpOp::Gt, old_len.clone(), Term::Const(0)),
                        expr.span,
                        format!("cannot pop from potentially empty `Vec` `{}`", recv_name),
                    );
                    let new_len = Term::sub(old_len, Term::Const(1));
                    let elem_k = format!("{}[{}]", recv_name, new_len);
                    let popped = if let Some(val) = st.env.remove(&elem_k) {
                        val
                    } else {
                        let fv = Term::Var(self.fresh_var(&format!("{}_pop", recv_name)));
                        add_type_bounds(&fv, &elem_ty, &mut st.assumptions);
                        fv
                    };
                    st.env.insert(len_k, new_len);
                    return vec![(st, popped)];
                }
                let v = Term::Var(self.fresh_var("method"));
                vec![(state, v)]
            }
            ExprKind::Index { base, index } => {
                let idx_evals = self.verify_expr(index, state, Some(&Type::Usize), entry_dec);
                let mut out = Vec::new();
                for (st, idx_t) in idx_evals {
                    let base_name = match &base.kind {
                        ExprKind::Var(v) => v.clone(),
                        _ => "arr".to_string(),
                    };
                    let len_t = st
                        .env
                        .get(&format!("{}#len", base_name))
                        .cloned()
                        .unwrap_or_else(|| Term::Var(format!("{}#len", base_name)));
                    self.prove_obligation(
                        &st.assumptions,
                        &Formula::and(vec![
                            Formula::Cmp(CmpOp::Ge, idx_t.clone(), Term::Const(0)),
                            Formula::Cmp(CmpOp::Lt, idx_t.clone(), len_t),
                        ]),
                        expr.span,
                        format!("array/slice index out of bounds on `{}`", base_name),
                    );
                    let elem_k = format!("{}[{}]", base_name, idx_t);
                    let res = st
                        .env
                        .get(&elem_k)
                        .cloned()
                        .unwrap_or_else(|| Term::Var(elem_k));
                    out.push((st, res));
                }
                out
            }
            ExprKind::StructInit { name, fields } => {
                let mut states = vec![(state, Vec::new())];
                for (fname, fexpr) in fields {
                    let fty = self
                        .checked
                        .structs
                        .get(name)
                        .and_then(|s| s.fields.iter().find(|f| &f.name == fname))
                        .map(|f| f.ty.clone());
                    let mut next = Vec::new();
                    for (st, acc) in states {
                        for (nst, ft) in self.verify_expr(fexpr, st, fty.as_ref(), entry_dec) {
                            let mut nacc = acc.clone();
                            nacc.push((fname.clone(), ft));
                            next.push((nst, nacc));
                        }
                    }
                    states = next;
                }
                let mut out = Vec::new();
                for (mut st, field_vals) in states {
                    if let Some(sdef) = self.checked.structs.get(name) {
                        let fenv: HashMap<String, Term> = field_vals.iter().cloned().collect();
                        for inv in &sdef.invariants {
                            if let Some(form) =
                                expr_to_formula(inv, &fenv, &fenv, None, &self.checked.structs)
                            {
                                self.prove_obligation(
                                    &st.assumptions,
                                    &form,
                                    expr.span,
                                    format!("struct invariant for `{}` violated on construction", name),
                                );
                            }
                        }
                    }
                    let sv = self.fresh_var(name);
                    for (fname, ft) in field_vals {
                        st.env.insert(format!("{}.{}", sv, fname), ft);
                    }
                    out.push((st, Term::Var(sv)));
                }
                out
            }
            ExprKind::ArrayLit(elems) => {
                let mut states = vec![state];
                for e in elems {
                    let mut next = Vec::new();
                    for st in states {
                        for (nst, _) in self.verify_expr(e, st, None, entry_dec) {
                            next.push(nst);
                        }
                    }
                    states = next;
                }
                states
                    .into_iter()
                    .map(|st| {
                        let v = Term::Var(self.fresh_var("arr"));
                        (st, v)
                    })
                    .collect()
            }
            ExprKind::VecNew => vec![(state, Term::Const(0))],
            ExprKind::EnumInit {
                enum_name,
                variant,
                args,
            } => {
                let vtypes = self
                    .checked
                    .enums
                    .get(enum_name)
                    .and_then(|e| e.variants.iter().find(|v| &v.name == variant))
                    .map(|v| v.fields.clone())
                    .unwrap_or_default();
                let mut arg_states = vec![(state, Vec::new())];
                for (i, a) in args.iter().enumerate() {
                    let mut next = Vec::new();
                    for (st, acc) in arg_states {
                        for (nst, at) in self.verify_expr(a, st, vtypes.get(i), entry_dec) {
                            let mut nacc = acc.clone();
                            nacc.push(at);
                            next.push((nst, nacc));
                        }
                    }
                    arg_states = next;
                }
                let vidx = self
                    .checked
                    .enums
                    .get(enum_name)
                    .and_then(|e| e.variants.iter().position(|v| &v.name == variant))
                    .unwrap_or(0);
                arg_states
                    .into_iter()
                    .map(|(mut st, vals)| {
                        let ev = self.fresh_var(enum_name);
                        st.env.insert(format!("{}#tag", ev), Term::Const(vidx as i128));
                        for (i, v) in vals.into_iter().enumerate() {
                            st.env.insert(format!("{}#p{}", ev, i), v);
                        }
                        (st, Term::Var(ev))
                    })
                    .collect()
            }
            ExprKind::Match { scrutinee, arms } => {
                let scrut_evals = self.verify_expr(scrutinee, state, None, entry_dec);
                let scrut_root = extract_root_var(scrutinee);
                let mut out = Vec::new();
                for (st, scrut_t) in scrut_evals {
                    let mut prior_negs: Vec<Formula> = Vec::new();
                    for arm in arms {
                        let mut arm_st = st.clone();
                        arm_st.assumptions.extend(prior_negs.iter().cloned());
                        let arm_cond = match &arm.pattern {
                            Pattern::Wildcard => None,
                            Pattern::IntLit(n) => {
                                Some(Formula::Cmp(CmpOp::Eq, scrut_t.clone(), Term::Const(*n)))
                            }
                            Pattern::BoolLit(b) => Some(Formula::Cmp(
                                CmpOp::Eq,
                                scrut_t.clone(),
                                Term::Const(if *b { 1 } else { 0 }),
                            )),
                            Pattern::EnumVariant {
                                enum_name,
                                variant,
                                bindings,
                            } => {
                                let edef = self.checked.enums.get(enum_name);
                                let vidx = edef
                                    .and_then(|e| e.variants.iter().position(|v| &v.name == variant))
                                    .unwrap_or(0);
                                let tag_t = if let Some(ref rv) = scrut_root {
                                    arm_st
                                        .env
                                        .get(&format!("{}#tag", rv))
                                        .cloned()
                                        .unwrap_or_else(|| Term::Var(format!("{}#tag", rv)))
                                } else if let Term::Var(ref sv) = scrut_t {
                                    arm_st
                                        .env
                                        .get(&format!("{}#tag", sv))
                                        .cloned()
                                        .unwrap_or_else(|| Term::Var(format!("{}#tag", sv)))
                                } else {
                                    scrut_t.clone()
                                };
                                if let Some(vdef) =
                                    edef.and_then(|e| e.variants.iter().find(|v| &v.name == variant))
                                {
                                    for (i, (bname, fty)) in
                                        bindings.iter().zip(vdef.fields.iter()).enumerate()
                                    {
                                        let bound_t = if let Some(ref rv) = scrut_root {
                                            arm_st.env.get(&format!("{}#p{}", rv, i)).cloned()
                                        } else if let Term::Var(ref sv) = scrut_t {
                                            arm_st.env.get(&format!("{}#p{}", sv, i)).cloned()
                                        } else {
                                            None
                                        }
                                        .unwrap_or_else(|| Term::Var(self.fresh_var(bname)));
                                        arm_st.env.insert(bname.clone(), bound_t.clone());
                                        arm_st.var_types.insert(bname.clone(), fty.clone());
                                        add_type_bounds(&bound_t, fty, &mut arm_st.assumptions);
                                    }
                                }
                                Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(vidx as i128)))
                            }
                        };
                        if let Some(ref cf) = arm_cond {
                            arm_st.assumptions.push(cf.clone());
                        }
                        if self.solver.check_sat(&Formula::and(arm_st.assumptions.clone()))
                            != SatResult::Unsat
                        {
                            for (nst, val) in
                                self.verify_expr(&arm.body, arm_st, expected, entry_dec)
                            {
                                out.push((nst, val));
                            }
                        }
                        if let Some(cf) = arm_cond {
                            prior_negs.push(Formula::not(cf));
                        } else {
                            break;
                        }
                    }
                }
                out
            }
            ExprKind::Call { callee, args } => {
                if callee == "println" || callee == "panic" {
                    let mut states = vec![state];
                    for a in args {
                        let mut next = Vec::new();
                        for st in states {
                            for (nst, _) in self.verify_expr(a, st, None, entry_dec) {
                                next.push(nst);
                            }
                        }
                        states = next;
                    }
                    return states.into_iter().map(|s| (s, Term::Const(0))).collect();
                }

                let Some(callee_def) = self.fn_defs.get(callee).copied() else {
                    return vec![(state, Term::Const(0))];
                };

                // Evaluate all arguments
                let mut arg_states: Vec<(SymState, Vec<Term>)> = vec![(state, Vec::new())];
                for (i, arg) in args.iter().enumerate() {
                    let pty = callee_def.params.get(i).map(|p| &p.ty);
                    let mut next = Vec::new();
                    for (st, acc) in arg_states {
                        for (nst, at) in self.verify_expr(arg, st, pty, entry_dec) {
                            let mut nacc = acc.clone();
                            nacc.push(at);
                            next.push((nst, nacc));
                        }
                    }
                    arg_states = next;
                }

                let mut out = Vec::new();
                for (mut st, arg_terms) in arg_states {
                    // Build callee parameter environment (including struct fields & slice lens)
                    let mut callee_old_env = HashMap::new();
                    for (i, param) in callee_def.params.iter().enumerate() {
                        if let Some(at) = arg_terms.get(i) {
                            callee_old_env.insert(param.name.clone(), at.clone());
                        }
                        if let Some(arg_expr) = args.get(i) {
                            if let Some(arg_var) = extract_root_var(arg_expr) {
                                if let Some(l) = st.env.get(&format!("{}#len", arg_var)).cloned() {
                                    callee_old_env.insert(format!("{}#len", param.name), l);
                                }
                                if let Type::Struct(sname) = param.ty.strip_ref() {
                                    if let Some(sdef) = self.checked.structs.get(sname) {
                                        for fd in &sdef.fields {
                                            if let Some(fv) =
                                                st.env.get(&format!("{}.{}", arg_var, fd.name)).cloned()
                                            {
                                                callee_old_env
                                                    .insert(format!("{}.{}", param.name, fd.name), fv);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // 1. Prove callee's `requires`!
                    for req in &callee_def.requires {
                        if let Some(form) = expr_to_formula(
                            req,
                            &callee_old_env,
                            &callee_old_env,
                            None,
                            &self.checked.structs,
                        ) {
                            self.prove_obligation(
                                &st.assumptions,
                                &form,
                                expr.span,
                                format!("precondition (`requires`) of `{}` not satisfied at call site", callee),
                            );
                        }
                    }

                    // 2. If direct or mutual recursive call with `decreases`, prove termination measure strictly decreases!
                    let is_mutual_rec = callee != &self.f.name
                        && self.checked.recursive_fns.contains(callee)
                        && self.checked.recursive_fns.contains(&self.f.name);
                    if callee == &self.f.name || is_mutual_rec {
                        if let (Some(callee_dec), Some(d_entry)) = (&callee_def.decreases, entry_dec) {
                            let tmp_state = SymState {
                                assumptions: st.assumptions.clone(),
                                env: callee_old_env.clone(),
                                old_env: callee_old_env.clone(),
                                var_types: st.var_types.clone(),
                                returned: false,
                                broke: false,
                                continued: false,
                            };
                            if let Some(d_call) = self.eval_pure_term(callee_dec, &tmp_state) {
                                self.prove_obligation(
                                    &st.assumptions,
                                    &Formula::and(vec![
                                        Formula::Cmp(CmpOp::Ge, d_call.clone(), Term::Const(0)),
                                        Formula::Cmp(CmpOp::Lt, d_call, d_entry.clone()),
                                    ]),
                                    expr.span,
                                    format!("recursive call to `{}` does not strictly decrease termination measure", callee),
                                );
                            }
                        }
                    }

                    // 3. Havoc `&mut` arguments and assume callee's `ensures`!
                    let mut callee_post_env = callee_old_env.clone();
                    for (i, param) in callee_def.params.iter().enumerate() {
                        if matches!(param.ty, Type::MutRef(_)) {
                            if let Some(arg_expr) = args.get(i) {
                                if let Some(arg_var) = extract_root_var(arg_expr) {
                                    self.havoc_var(&mut st, &arg_var);
                                    if let Some(nt) = st.env.get(&arg_var).cloned() {
                                        callee_post_env.insert(param.name.clone(), nt);
                                    }
                                    if let Type::Struct(sname) = param.ty.strip_ref() {
                                        if let Some(sdef) = self.checked.structs.get(sname) {
                                            for fd in &sdef.fields {
                                                if let Some(fv) =
                                                    st.env.get(&format!("{}.{}", arg_var, fd.name)).cloned()
                                                {
                                                    callee_post_env
                                                        .insert(format!("{}.{}", param.name, fd.name), fv);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    let ret_name = self.fresh_var(&format!("ret_{}", callee));
                    let ret_var = Term::Var(ret_name.clone());
                    add_type_bounds(&ret_var, callee_def.ret_ty.strip_ref(), &mut st.assumptions);
                    if let Type::Struct(sname) = callee_def.ret_ty.strip_ref() {
                        if let Some(sdef) = self.checked.structs.get(sname) {
                            for fd in &sdef.fields {
                                let fk = format!("{}.{}", ret_name, fd.name);
                                let ft = Term::Var(fk.clone());
                                st.env.insert(fk, ft.clone());
                                callee_post_env.insert(format!("result.{}", fd.name), ft.clone());
                                add_type_bounds(&ft, &fd.ty, &mut st.assumptions);
                            }
                        }
                    }
                    for ens in &callee_def.ensures {
                        if let Some(form) = expr_to_formula(
                            ens,
                            &callee_post_env,
                            &callee_old_env,
                            Some(&ret_var),
                            &self.checked.structs,
                        ) {
                            st.assumptions.push(form);
                        }
                    }
                    out.push((st, ret_var));
                }
                out
            }
            ExprKind::Block(b) => {
                let res = self.verify_block(b, vec![state], entry_dec);
                res.into_iter()
                    .map(|(st, val)| (st, val.unwrap_or(Term::Const(0))))
                    .collect()
            }
            ExprKind::Result | ExprKind::Old(_) => vec![(state, Term::Const(0))],
        }
    }

    fn check_int_bounds(
        &mut self,
        assumptions: &[Formula],
        term: &Term,
        ty: &Type,
        span: Span,
        op_name: &str,
    ) {
        if let Some((min_v, max_v)) = ty.int_bounds() {
            let goal = Formula::and(vec![
                Formula::Cmp(CmpOp::Ge, term.clone(), Term::Const(min_v)),
                Formula::Cmp(CmpOp::Le, term.clone(), Term::Const(max_v)),
            ]);
            self.prove_obligation(
                assumptions,
                &goal,
                span,
                format!(
                    "potential integer overflow/underflow in {} for type `{}` (must stay in [{}..={}])",
                    op_name, ty, min_v, max_v
                ),
            );
        }
    }

    fn eval_pure_term(&self, expr: &Expr, state: &SymState) -> Option<Term> {
        expr_to_term(expr, &state.env, &state.old_env, None)
    }

    fn target_type(&self, target: &AssignTarget, state: &SymState) -> Type {
        let base_ty = state
            .var_types
            .get(target.root_var())
            .map(|t| t.strip_ref().clone())
            .unwrap_or(Type::I64);
        match target {
            AssignTarget::Var(_, _) => base_ty,
            AssignTarget::Field { field, .. } => {
                if let Type::Struct(sname) = base_ty {
                    if let Some(sdef) = self.checked.structs.get(&sname) {
                        if let Some(f) = sdef.fields.iter().find(|f| &f.name == field) {
                            return f.ty.clone();
                        }
                    }
                }
                Type::I64
            }
            AssignTarget::Index { .. } => match base_ty {
                Type::Array(t, _) | Type::Slice(t) | Type::Vec(t) => *t,
                _ => Type::I64,
            },
        }
    }

    fn infer_expr_type(&self, expr: &Expr, state: &SymState) -> Type {
        match &expr.kind {
            ExprKind::IntLit(_) => Type::I64,
            ExprKind::BoolLit(_) => Type::Bool,
            ExprKind::StrLit(_) => Type::Str,
            ExprKind::UnitLit => Type::Unit,
            ExprKind::Var(v) => state
                .var_types
                .get(v)
                .map(|t| t.strip_ref().clone())
                .unwrap_or(Type::I64),
            ExprKind::Field { base, field } => {
                let bty = self.infer_expr_type(base, state);
                if let Type::Struct(sname) = bty.strip_ref() {
                    if let Some(sdef) = self.checked.structs.get(sname) {
                        if let Some(f) = sdef.fields.iter().find(|f| &f.name == field) {
                            return f.ty.clone();
                        }
                    }
                }
                Type::I64
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    if matches!(lhs.kind, ExprKind::IntLit(_)) {
                        self.infer_expr_type(rhs, state)
                    } else {
                        self.infer_expr_type(lhs, state)
                    }
                }
                _ => Type::Bool,
            },
            ExprKind::Unary { op: UnaryOp::Neg, expr: inner } => self.infer_expr_type(inner, state),
            ExprKind::Call { callee, .. } => self
                .fn_defs
                .get(callee)
                .map(|f| f.ret_ty.clone())
                .unwrap_or(Type::Unit),
            ExprKind::MethodCall { method, .. } if method == "len" => Type::Usize,
            ExprKind::MethodCall { method, .. } if method == "is_empty" => Type::Bool,
            ExprKind::MethodCall { method, .. } if method == "byte_at" => Type::U8,
            ExprKind::MethodCall { method, .. } if method == "as_str" => Type::Str,
            ExprKind::StringNew | ExprKind::StringFrom(_) => Type::String,
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::EnumInit { enum_name, .. } => Type::Enum(enum_name.clone()),
            ExprKind::MethodCall { receiver, method, .. } if method == "pop" => {
                match self.infer_expr_type(receiver, state).strip_ref() {
                    Type::Vec(elem) => (**elem).clone(),
                    _ => Type::I64,
                }
            }
            ExprKind::Index { base, .. } => match self.infer_expr_type(base, state).strip_ref() {
                Type::Array(t, _) | Type::Slice(t) | Type::Vec(t) => (**t).clone(),
                _ => Type::I64,
            },
            ExprKind::StructInit { name, .. } => Type::Struct(name.clone()),
            ExprKind::ArrayLit(elems) => {
                let et = elems
                    .first()
                    .map(|e| self.infer_expr_type(e, state))
                    .unwrap_or(Type::I64);
                Type::Array(Box::new(et), elems.len())
            }
            _ => Type::I64,
        }
    }
}

fn add_type_bounds(term: &Term, ty: &Type, out: &mut Vec<Formula>) {
    if let Some((min_v, max_v)) = ty.int_bounds() {
        out.push(Formula::Cmp(CmpOp::Ge, term.clone(), Term::Const(min_v)));
        out.push(Formula::Cmp(CmpOp::Le, term.clone(), Term::Const(max_v)));
    }
}

fn extract_root_var(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Var(v) => Some(v.clone()),
        ExprKind::Unary {
            op: UnaryOp::Ref | UnaryOp::MutRef | UnaryOp::Deref,
            expr: inner,
        } => extract_root_var(inner),
        _ => None,
    }
}

fn expr_to_term(
    expr: &Expr,
    env: &HashMap<String, Term>,
    old_env: &HashMap<String, Term>,
    result_term: Option<&Term>,
) -> Option<Term> {
    match &expr.kind {
        ExprKind::IntLit(n) => Some(Term::Const(*n)),
        ExprKind::BoolLit(b) => Some(Term::Const(if *b { 1 } else { 0 })),
        ExprKind::Result => result_term.cloned(),
        ExprKind::Old(inner) => expr_to_term(inner, old_env, old_env, result_term),
        ExprKind::Var(v) => Some(env.get(v).cloned().unwrap_or_else(|| Term::Var(v.clone()))),
        ExprKind::Field { base, field } => {
            if matches!(base.kind, ExprKind::Result) {
                let fk = format!("result.{}", field);
                return Some(env.get(&fk).cloned().unwrap_or_else(|| Term::Var(fk)));
            }
            if let ExprKind::Var(v) = &base.kind {
                let fk = format!("{}.{}", v, field);
                return Some(env.get(&fk).cloned().unwrap_or_else(|| Term::Var(fk)));
            }
            let bt = expr_to_term(base, env, old_env, result_term)?;
            Some(Term::Var(format!("{}.{}", bt, field)))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            ..
        } if method == "len" => {
            if let ExprKind::Var(v) = &receiver.kind {
                let lk = format!("{}#len", v);
                return Some(env.get(&lk).cloned().unwrap_or_else(|| Term::Var(lk)));
            }
            let rt = expr_to_term(receiver, env, old_env, result_term)?;
            Some(Term::Var(format!("{}#len", rt)))
        }
        ExprKind::Index { base, index } => {
            let it = expr_to_term(index, env, old_env, result_term)?;
            let bname = match &base.kind {
                ExprKind::Var(v) => v.clone(),
                _ => format!("{}", expr_to_term(base, env, old_env, result_term)?),
            };
            let ek = format!("{}[{}]", bname, it);
            Some(env.get(&ek).cloned().unwrap_or_else(|| Term::Var(ek)))
        }
        ExprKind::Unary { op, expr: inner } => {
            let t = expr_to_term(inner, env, old_env, result_term)?;
            match op {
                UnaryOp::Neg => Some(Term::neg(t)),
                UnaryOp::Deref | UnaryOp::Ref | UnaryOp::MutRef => Some(t),
                UnaryOp::Not => None,
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let lt = expr_to_term(lhs, env, old_env, result_term)?;
            let rt = expr_to_term(rhs, env, old_env, result_term)?;
            match op {
                BinOp::Add => Some(Term::add(lt, rt)),
                BinOp::Sub => Some(Term::sub(lt, rt)),
                BinOp::Mul => Some(Term::mul(lt, rt)),
                BinOp::Div => Some(Term::Div(Box::new(lt), Box::new(rt))),
                BinOp::Mod => Some(Term::Mod(Box::new(lt), Box::new(rt))),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_to_formula(
    expr: &Expr,
    env: &HashMap<String, Term>,
    old_env: &HashMap<String, Term>,
    result_term: Option<&Term>,
    structs: &HashMap<String, StructDef>,
) -> Option<Formula> {
    let _ = structs;
    match &expr.kind {
        ExprKind::BoolLit(true) => Some(Formula::True),
        ExprKind::BoolLit(false) => Some(Formula::False),
        ExprKind::Var(v) => Some(Formula::BoolVar(v.clone())),
        ExprKind::Result => Some(Formula::BoolVar("__result_bool".to_string())),
        ExprKind::Old(inner) => expr_to_formula(inner, old_env, old_env, result_term, structs),
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } if method == "is_empty" && args.is_empty() => {
            let len_t = if let ExprKind::Var(v) = &receiver.kind {
                let lk = format!("{}#len", v);
                env.get(&lk).cloned().unwrap_or_else(|| Term::Var(lk))
            } else {
                let rt = expr_to_term(receiver, env, old_env, result_term)?;
                Term::Var(format!("{}#len", rt))
            };
            Some(Formula::Cmp(CmpOp::Eq, len_t, Term::Const(0)))
        }
        ExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(Formula::not(expr_to_formula(
            inner,
            env,
            old_env,
            result_term,
            structs,
        )?)),
        ExprKind::Binary { op, lhs, rhs } => match op {
            BinOp::And => Some(Formula::and(vec![
                expr_to_formula(lhs, env, old_env, result_term, structs)?,
                expr_to_formula(rhs, env, old_env, result_term, structs)?,
            ])),
            BinOp::Or => Some(Formula::or(vec![
                expr_to_formula(lhs, env, old_env, result_term, structs)?,
                expr_to_formula(rhs, env, old_env, result_term, structs)?,
            ])),
            BinOp::Implies => Some(Formula::implies(
                expr_to_formula(lhs, env, old_env, result_term, structs)?,
                expr_to_formula(rhs, env, old_env, result_term, structs)?,
            )),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = expr_to_term(lhs, env, old_env, result_term)?;
                let rt = expr_to_term(rhs, env, old_env, result_term)?;
                let cop = match op {
                    BinOp::Eq => CmpOp::Eq,
                    BinOp::Ne => CmpOp::Ne,
                    BinOp::Lt => CmpOp::Lt,
                    BinOp::Le => CmpOp::Le,
                    BinOp::Gt => CmpOp::Gt,
                    BinOp::Ge => CmpOp::Ge,
                    _ => unreachable!(),
                };
                Some(Formula::Cmp(cop, lt, rt))
            }
            _ => None,
        },
        _ => None,
    }
}

fn expr_mentions_result(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Result => true,
        ExprKind::Old(inner) | ExprKind::Unary { expr: inner, .. } => expr_mentions_result(inner),
        ExprKind::Binary { lhs, rhs, .. } => expr_mentions_result(lhs) || expr_mentions_result(rhs),
        ExprKind::Field { base, .. } => expr_mentions_result(base),
        ExprKind::Index { base, index } => expr_mentions_result(base) || expr_mentions_result(index),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_mentions_result(receiver) || args.iter().any(expr_mentions_result)
        }
        _ => false,
    }
}

fn expr_mentions_var_outside_old(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Old(_) => false,
        ExprKind::Var(v) => v == target,
        ExprKind::Unary { expr: inner, .. } => expr_mentions_var_outside_old(inner, target),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_mentions_var_outside_old(lhs, target) || expr_mentions_var_outside_old(rhs, target)
        }
        ExprKind::Field { base, .. } => expr_mentions_var_outside_old(base, target),
        ExprKind::Index { base, index } => {
            expr_mentions_var_outside_old(base, target) || expr_mentions_var_outside_old(index, target)
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_mentions_var_outside_old(receiver, target)
                || args.iter().any(|a| expr_mentions_var_outside_old(a, target))
        }
        _ => false,
    }
}

fn collect_modified_vars_block(block: &Block, out: &mut HashSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Assign { target, .. } => {
                out.insert(target.root_var().to_string());
            }
            Stmt::While { body, .. } => collect_modified_vars_block(body, out),
            Stmt::Expr { expr, .. } => collect_modified_vars_expr(expr, out),
            _ => {}
        }
    }
    if let Some(t) = &block.tail {
        collect_modified_vars_expr(t, out);
    }
}

fn collect_modified_vars_expr(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::If {
            then_block,
            else_block,
            ..
        } => {
            collect_modified_vars_block(then_block, out);
            if let Some(eb) = else_block {
                collect_modified_vars_block(eb, out);
            }
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                if let ExprKind::Unary {
                    op: UnaryOp::MutRef,
                    expr: inner,
                } = &a.kind
                {
                    if let ExprKind::Var(v) = &inner.kind {
                        out.insert(v.clone());
                    }
                }
            }
        }
        ExprKind::MethodCall { receiver, method, .. } => {
            if method == "push"
                || method == "pop"
                || method == "push_byte"
                || method == "push_str"
            {
                if let Some(v) = extract_root_var(receiver) {
                    out.insert(v);
                }
            }
        }
        ExprKind::Match { arms, .. } => {
            for arm in arms {
                collect_modified_vars_expr(&arm.body, out);
            }
        }
        ExprKind::Block(b) => collect_modified_vars_block(b, out),
        _ => {}
    }
}
