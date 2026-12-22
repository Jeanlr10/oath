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
    let spec_fns: HashMap<String, &FnDef> = prog
        .functions
        .iter()
        .filter(|f| f.is_spec)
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
        if f.is_spec {
            certificates.push(FnCertificate {
                name: f.name.clone(),
                effects: Vec::new(),
                obligations_proved: 0,
                non_vacuous_requires: true,
                non_trivial_ensures: true,
                total: true,
            });
            continue;
        }
        let mut verifier = FnVerifier {
            f,
            checked,
            fn_defs: &fn_defs,
            spec_fns: &spec_fns,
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

#[derive(Debug, Clone)]
struct QuantifiedFact {
    var: String,
    lo: Term,
    hi: Term,
    body: Expr,
    env: HashMap<String, Term>,
    old_env: HashMap<String, Term>,
}

struct FnVerifier<'a> {
    f: &'a FnDef,
    checked: &'a CheckedProgram,
    fn_defs: &'a HashMap<String, &'a FnDef>,
    spec_fns: &'a HashMap<String, &'a FnDef>,
    solver: &'a Solver,
    diags: &'a mut Vec<Diagnostic>,
    obligations_proved: usize,
    fresh_counter: usize,
    loop_stack: Vec<LoopCtx>,
}

#[derive(Debug, Clone)]
struct SymState {
    assumptions: Vec<Formula>,
    quantifiers: Vec<QuantifiedFact>,
    elem_writes: Vec<(String, Term, Term)>,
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
            quantifiers: Vec::new(),
            elem_writes: Vec::new(),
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

        // Add `requires` clauses to assumptions (expanding `spec fn` & registering `forall`)
        for req in &self.f.requires {
            let expanded = inline_spec_fns(req, self.spec_fns, 0);
            self.assume_expr(&expanded, &mut state, None, None);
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
                    let expanded = inline_spec_fns(ens, self.spec_fns, 0);
                    if let Some(form) = expr_to_formula(
                        &expanded,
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
                        let ft = Term::Var(fsym.clone());
                        state.env.insert(fk.clone(), ft.clone());
                        field_env.insert(f.name.clone(), ft.clone());
                        add_type_bounds(&ft, &f.ty, &mut state.assumptions);
                        if matches!(
                            f.ty.strip_ref(),
                            Type::Slice(_)
                                | Type::Vec(_)
                                | Type::Arena(_)
                                | Type::Map(_)
                                | Type::Str
                                | Type::String
                        ) {
                            let flk = format!("{}#len", fk);
                            let flt = Term::Var(flk.clone());
                            state.env.insert(flk, flt.clone());
                            state.env.insert(format!("{}#len", fsym), flt.clone());
                            add_type_bounds(&flt, &Type::Usize, &mut state.assumptions);
                        }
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
            Type::Slice(_) | Type::Vec(_) | Type::Arena(_) | Type::Map(_) | Type::Str | Type::String => {
                let len_k = format!("{}#len", name);
                let lsym = if is_fresh {
                    self.fresh_var(&len_k)
                } else {
                    len_k.clone()
                };
                let lt = Term::Var(lsym);
                state.env.insert(len_k, lt.clone());
                if sym != name {
                    state.env.insert(format!("{}#len", sym), lt.clone());
                }
                add_type_bounds(&lt, &Type::Usize, &mut state.assumptions);
            }
            Type::Option(inner) => {
                let tag_k = format!("{}#tag", name);
                let tsym = if is_fresh { self.fresh_var(&tag_k) } else { tag_k.clone() };
                let tag_t = Term::Var(tsym);
                state.env.insert(tag_k, tag_t.clone());
                state.assumptions.push(Formula::Cmp(CmpOp::Ge, tag_t.clone(), Term::Const(0)));
                state.assumptions.push(Formula::Cmp(CmpOp::Le, tag_t, Term::Const(1)));
                let p0_k = format!("{}#p0", name);
                let p0sym = if is_fresh { self.fresh_var(&p0_k) } else { p0_k.clone() };
                let p0_t = Term::Var(p0sym.clone());
                state.env.insert(p0_k.clone(), p0_t.clone());
                add_type_bounds(&p0_t, inner.strip_ref(), &mut state.assumptions);
                if matches!(inner.strip_ref(), Type::Str | Type::String | Type::Vec(_)) {
                    let lk = format!("{}#len", p0sym);
                    let lt = Term::Var(lk.clone());
                    state.env.insert(lk, lt.clone());
                    add_type_bounds(&lt, &Type::Usize, &mut state.assumptions);
                }
            }
            Type::Result(ok_t, err_t) => {
                let tag_k = format!("{}#tag", name);
                let tsym = if is_fresh { self.fresh_var(&tag_k) } else { tag_k.clone() };
                let tag_t = Term::Var(tsym);
                state.env.insert(tag_k, tag_t.clone());
                state.assumptions.push(Formula::Cmp(CmpOp::Ge, tag_t.clone(), Term::Const(0)));
                state.assumptions.push(Formula::Cmp(CmpOp::Le, tag_t, Term::Const(1)));
                let p0_k = format!("{}#p0", name);
                let p0sym = if is_fresh { self.fresh_var(&p0_k) } else { p0_k.clone() };
                let p0_t = Term::Var(p0sym.clone());
                state.env.insert(p0_k, p0_t.clone());
                add_type_bounds(&p0_t, ok_t.strip_ref(), &mut state.assumptions);
                if matches!(ok_t.strip_ref(), Type::Str | Type::String | Type::Vec(_)) {
                    let lk = format!("{}#len", p0sym);
                    let lt = Term::Var(lk.clone());
                    state.env.insert(lk, lt.clone());
                    add_type_bounds(&lt, &Type::Usize, &mut state.assumptions);
                }
                let p1_k = format!("{}#p1", name);
                let p1sym = if is_fresh { self.fresh_var(&p1_k) } else { p1_k.clone() };
                let p1_t = Term::Var(p1sym.clone());
                state.env.insert(p1_k, p1_t.clone());
                add_type_bounds(&p1_t, err_t.strip_ref(), &mut state.assumptions);
                if matches!(err_t.strip_ref(), Type::Str | Type::String | Type::Vec(_)) {
                    let lk = format!("{}#len", p1sym);
                    let lt = Term::Var(lk.clone());
                    state.env.insert(lk, lt.clone());
                    add_type_bounds(&lt, &Type::Usize, &mut state.assumptions);
                }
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
                if let Some(t) = state.env.get(&format!("{}#tag", rvar)).cloned() {
                    post_env.insert("result#tag".to_string(), t);
                }
                if let Some(p0) = state.env.get(&format!("{}#p0", rvar)).cloned() {
                    post_env.insert("result#p0".to_string(), p0);
                }
                if let Some(p1) = state.env.get(&format!("{}#p1", rvar)).cloned() {
                    post_env.insert("result#p1".to_string(), p1);
                }
            }
        }

        for ens in &self.f.ensures {
            let expanded = inline_spec_fns(ens, self.spec_fns, 0);
            self.prove_expr(
                &expanded,
                state,
                &post_env,
                res_term,
                ens.span,
                &format!("postcondition (`ensures`) of `{}` could not be proved", self.f.name),
            );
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
                    if matches!(
                        inferred.strip_ref(),
                        Type::Slice(_)
                            | Type::Vec(_)
                            | Type::Arena(_)
                            | Type::Map(_)
                            | Type::Str
                            | Type::String
                    ) {
                        let lk = format!("{}#len", name);
                        let lt = match &val {
                            Term::Var(src) => st
                                .env
                                .get(&format!("{}#len", src))
                                .cloned()
                                .or_else(|| st.env.get(&lk).cloned())
                                .unwrap_or_else(|| Term::Var(lk.clone())),
                            _ => st
                                .env
                                .get(&lk)
                                .cloned()
                                .unwrap_or_else(|| Term::Var(lk.clone())),
                        };
                        add_type_bounds(&lt, &Type::Usize, &mut st.assumptions);
                    }
                    if let Term::Var(ref src) = val {
                        if src != name {
                            if let Some(l) = st.env.get(&format!("{}#len", src)).cloned() {
                                st.env.insert(format!("{}#len", name), l);
                            }
                            if let Some(t) = st.env.get(&format!("{}#tag", src)).cloned() {
                                st.env.insert(format!("{}#tag", name), t);
                            }
                            for i in 0..8 {
                                if let Some(p) = st.env.get(&format!("{}#p{}", src, i)).cloned() {
                                    st.env.insert(format!("{}#p{}", name, i), p);
                                }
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
                                st2.env.insert(elem_k, val.clone());
                                st2.elem_writes.push((root.clone(), idx_term.clone(), val));
                                out.push(st2);
                            }
                        }
                        let _ = span;
                        out
                    }
                }
            }
            Stmt::Assert { expr, span } => {
                let expanded = inline_spec_fns(expr, self.spec_fns, 0);
                self.prove_expr(
                    &expanded,
                    &state,
                    &state.env,
                    None,
                    *span,
                    "compile-time `assert` could not be proved",
                );
                let mut st = state;
                self.assume_expr(&expanded, &mut st, None, None);
                vec![st]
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
                    let expanded = inline_spec_fns(inv, self.spec_fns, 0);
                    self.prove_expr(
                        &expanded,
                        &state,
                        &state.env,
                        None,
                        inv.span,
                        "loop invariant could not be proved on loop entry",
                    );
                }

                // Collect modified variables in loop body
                let mut modified = HashSet::new();
                collect_modified_vars_block(body, &mut modified);

                // 2. Inductive step: havoc modified vars, assume invariants && cond
                let mut ind_state = state.clone();
                ind_state.elem_writes.clear();
                for v in &modified {
                    self.havoc_var(&mut ind_state, v);
                    ind_state.quantifiers.retain(|q| {
                        let base_check = match &q.body.kind {
                            ExprKind::Binary { lhs, .. } => match &lhs.kind {
                                ExprKind::Index { base, .. } => {
                                    extract_root_var(base).as_deref() != Some(v.as_str())
                                }
                                _ => true,
                            },
                            _ => true,
                        };
                        base_check
                    });
                }
                for inv in invariants {
                    let expanded = inline_spec_fns(inv, self.spec_fns, 0);
                    self.assume_expr(&expanded, &mut ind_state, None, None);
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
                            let expanded = inline_spec_fns(inv, self.spec_fns, 0);
                            self.prove_expr(
                                &expanded,
                                &bst,
                                &bst.env,
                                None,
                                inv.span,
                                "loop invariant is not preserved by loop body",
                            );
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
                post_state.elem_writes.clear();
                for v in &modified {
                    self.havoc_var(&mut post_state, v);
                    post_state.quantifiers.retain(|q| {
                        let base_check = match &q.body.kind {
                            ExprKind::Binary { lhs, .. } => match &lhs.kind {
                                ExprKind::Index { base, .. } => {
                                    extract_root_var(base).as_deref() != Some(v.as_str())
                                }
                                _ => true,
                            },
                            _ => true,
                        };
                        base_check
                    });
                }
                for inv in invariants {
                    let expanded = inline_spec_fns(inv, self.spec_fns, 0);
                    self.assume_expr(&expanded, &mut post_state, None, None);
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
            ExprKind::VecNew | ExprKind::StringNew | ExprKind::ArenaNew | ExprKind::MapNew => {
                st.env.insert(format!("{}#len", name), Term::Const(0));
            }
            ExprKind::OptSome(inner) | ExprKind::ResOk(inner) => {
                st.env.insert(format!("{}#tag", name), Term::Const(1));
                if let Some(it) = self.eval_pure_term(inner, st) {
                    st.env.insert(format!("{}#p0", name), it);
                }
            }
            ExprKind::OptNone => {
                st.env.insert(format!("{}#tag", name), Term::Const(0));
            }
            ExprKind::ResErr(inner) => {
                st.env.insert(format!("{}#tag", name), Term::Const(0));
                if let Some(it) = self.eval_pure_term(inner, st) {
                    st.env.insert(format!("{}#p1", name), it);
                }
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
                            BinOp::BitAnd => {
                                out.push((st2, Term::BitAnd(Box::new(lt.clone()), Box::new(rt))));
                            }
                            BinOp::BitOr => {
                                out.push((st2, Term::BitOr(Box::new(lt.clone()), Box::new(rt))));
                            }
                            BinOp::BitXor => {
                                out.push((st2, Term::BitXor(Box::new(lt.clone()), Box::new(rt))));
                            }
                            BinOp::Shl | BinOp::Shr => {
                                let w = ty.bit_width().unwrap_or(64) as i128;
                                self.prove_obligation(
                                    &st2.assumptions,
                                    &Formula::and(vec![
                                        Formula::Cmp(CmpOp::Ge, rt.clone(), Term::Const(0)),
                                        Formula::Cmp(CmpOp::Lt, rt.clone(), Term::Const(w)),
                                    ]),
                                    expr.span,
                                    format!(
                                        "shift amount out of range for `{}` (must be in [0..{}))",
                                        ty, w
                                    ),
                                );
                                let res = if *op == BinOp::Shl {
                                    let t = Term::Shl(Box::new(lt.clone()), Box::new(rt));
                                    self.check_int_bounds(&st2.assumptions, &t, &ty, expr.span, "left shift");
                                    t
                                } else {
                                    Term::Shr(Box::new(lt.clone()), Box::new(rt))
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
            } => self.verify_if(cond, then_block, else_block.as_ref(), state, entry_dec),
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
            } => self.verify_method_call(receiver, method, args, expr.span, state, entry_dec),
            ExprKind::Index { base, index } => {
                let idx_evals = self.verify_expr(index, state, Some(&Type::Usize), entry_dec);
                let mut out = Vec::new();
                for (mut st, idx_t) in idx_evals {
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
                    self.instantiate_quantifiers(&mut st, &idx_t);
                    let elem_k = format!("{}[{}]", base_name, idx_t);
                    let res = st
                        .env
                        .get(&elem_k)
                        .cloned()
                        .unwrap_or_else(|| Term::Var(elem_k));
                    let elem_ty = match st.var_types.get(&base_name).map(|t| t.strip_ref()) {
                        Some(Type::Array(t, _)) | Some(Type::Slice(t)) | Some(Type::Vec(t)) => {
                            (**t).clone()
                        }
                        _ => Type::I64,
                    };
                    add_type_bounds(&res, &elem_ty, &mut st.assumptions);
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
            ExprKind::VecNew | ExprKind::ArenaNew | ExprKind::MapNew => {
                let mut st = state;
                let sv = self.fresh_var("col");
                st.env.insert(format!("{}#len", sv), Term::Const(0));
                vec![(st, Term::Var(sv))]
            }
            ExprKind::OptSome(inner) => {
                let exp_i = expected.and_then(|t| match t {
                    Type::Option(i) => Some(i.as_ref()),
                    _ => None,
                });
                let evals = self.verify_expr(inner, state, exp_i, entry_dec);
                evals
                    .into_iter()
                    .map(|(mut st, val)| {
                        let ov = self.fresh_var("opt");
                        st.env.insert(format!("{}#tag", ov), Term::Const(1));
                        st.env.insert(format!("{}#p0", ov), val);
                        (st, Term::Var(ov))
                    })
                    .collect()
            }
            ExprKind::OptNone => {
                let mut st = state;
                let ov = self.fresh_var("opt");
                st.env.insert(format!("{}#tag", ov), Term::Const(0));
                vec![(st, Term::Var(ov))]
            }
            ExprKind::ResOk(inner) => {
                let exp_i = expected.and_then(|t| match t {
                    Type::Result(ok_t, _) => Some(ok_t.as_ref()),
                    _ => None,
                });
                let evals = self.verify_expr(inner, state, exp_i, entry_dec);
                evals
                    .into_iter()
                    .map(|(mut st, val)| {
                        let rv = self.fresh_var("res");
                        st.env.insert(format!("{}#tag", rv), Term::Const(1));
                        st.env.insert(format!("{}#p0", rv), val);
                        (st, Term::Var(rv))
                    })
                    .collect()
            }
            ExprKind::ResErr(inner) => {
                let exp_i = expected.and_then(|t| match t {
                    Type::Result(_, err_t) => Some(err_t.as_ref()),
                    _ => None,
                });
                let evals = self.verify_expr(inner, state, exp_i, entry_dec);
                evals
                    .into_iter()
                    .map(|(mut st, val)| {
                        let rv = self.fresh_var("res");
                        st.env.insert(format!("{}#tag", rv), Term::Const(0));
                        st.env.insert(format!("{}#p1", rv), val);
                        (st, Term::Var(rv))
                    })
                    .collect()
            }
            ExprKind::FsReadToString(path) => {
                let evals = self.verify_expr(path, state, Some(&Type::Str), entry_dec);
                evals
                    .into_iter()
                    .map(|(mut st, _)| {
                        let rv = self.fresh_var("fs_read");
                        st.env.insert(format!("{}#tag", rv), Term::Var(format!("{}#tag", rv)));
                        let tt = Term::Var(format!("{}#tag", rv));
                        st.assumptions.push(Formula::Cmp(CmpOp::Ge, tt.clone(), Term::Const(0)));
                        st.assumptions.push(Formula::Cmp(CmpOp::Le, tt, Term::Const(1)));
                        let p0 = self.fresh_var("fs_content");
                        let lt = Term::Var(format!("{}#len", p0));
                        st.env.insert(format!("{}#p0", rv), Term::Var(p0.clone()));
                        st.env.insert(format!("{}#len", p0), lt.clone());
                        add_type_bounds(&lt, &Type::Usize, &mut st.assumptions);
                        (st, Term::Var(rv))
                    })
                    .collect()
            }
            ExprKind::FsWrite { path, content } => {
                let p_evals = self.verify_expr(path, state, Some(&Type::Str), entry_dec);
                let mut out = Vec::new();
                for (st1, _) in p_evals {
                    for (mut st2, _) in self.verify_expr(content, st1, Some(&Type::Str), entry_dec)
                    {
                        let rv = self.fresh_var("fs_write");
                        let tt = Term::Var(format!("{}#tag", rv));
                        st2.env.insert(format!("{}#tag", rv), tt.clone());
                        st2.assumptions.push(Formula::Cmp(CmpOp::Ge, tt.clone(), Term::Const(0)));
                        st2.assumptions.push(Formula::Cmp(CmpOp::Le, tt, Term::Const(1)));
                        out.push((st2, Term::Var(rv)));
                    }
                }
                out
            }
            ExprKind::FsWriteExe { path, bytes } => {
                let p_evals = self.verify_expr(path, state, Some(&Type::Str), entry_dec);
                let mut out = Vec::new();
                for (st1, _) in p_evals {
                    for (mut st2, _) in self.verify_expr(bytes, st1, None, entry_dec) {
                        let rv = self.fresh_var("fs_write_exe");
                        let tt = Term::Var(format!("{}#tag", rv));
                        st2.env.insert(format!("{}#tag", rv), tt.clone());
                        st2.assumptions.push(Formula::Cmp(CmpOp::Ge, tt.clone(), Term::Const(0)));
                        st2.assumptions.push(Formula::Cmp(CmpOp::Le, tt, Term::Const(1)));
                        out.push((st2, Term::Var(rv)));
                    }
                }
                out
            }
            ExprKind::EnvArgs => {
                let mut st = state;
                let av = self.fresh_var("env_args");
                let lt = Term::Var(format!("{}#len", av));
                st.env.insert(format!("{}#len", av), lt.clone());
                add_type_bounds(&lt, &Type::Usize, &mut st.assumptions);
                vec![(st, Term::Var(av))]
            }
            ExprKind::ProcessExit(code) => {
                let evals = self.verify_expr(code, state, Some(&Type::I32), entry_dec);
                evals
                    .into_iter()
                    .map(|(mut st, _)| {
                        st.returned = true;
                        (st, Term::Const(0))
                    })
                    .collect()
            }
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
                self.verify_match(scrutinee, arms, state, expected, entry_dec)
            }
            ExprKind::Call { callee, args } => {
                self.verify_call(callee, args, expr.span, state, entry_dec)
            }
            ExprKind::Block(b) => {
                let res = self.verify_block(b, vec![state], entry_dec);
                res.into_iter()
                    .map(|(st, val)| (st, val.unwrap_or(Term::Const(0))))
                    .collect()
            }
            ExprKind::Result | ExprKind::Old(_) | ExprKind::Forall { .. } => {
                vec![(state, Term::Const(0))]
            }
        }
    }

    #[inline(never)]
    fn verify_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_block: Option<&Block>,
        state: SymState,
        entry_dec: Option<&Term>,
    ) -> Vec<(SymState, Term)> {
        let cond_states = self.verify_expr(cond, state, Some(&Type::Bool), entry_dec);
        let mut out = Vec::new();
        for (st, _) in cond_states {
            let cf = expr_to_formula(cond, &st.env, &st.old_env, None, &self.checked.structs);
            let mut then_st = st.clone();
            if let Some(ref f) = cf {
                then_st.assumptions.push(f.clone());
            }
            if self.solver.check_sat(&Formula::and(then_st.assumptions.clone())) != SatResult::Unsat
            {
                for (nst, val) in self.verify_block(then_block, vec![then_st], entry_dec) {
                    out.push((nst, val.unwrap_or(Term::Const(0))));
                }
            }
            let mut else_st = st;
            if let Some(ref f) = cf {
                else_st.assumptions.push(Formula::not(f.clone()));
            }
            if self.solver.check_sat(&Formula::and(else_st.assumptions.clone())) != SatResult::Unsat
            {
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

    #[inline(never)]
    fn verify_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        span: Span,
        state: SymState,
        entry_dec: Option<&Term>,
    ) -> Vec<(SymState, Term)> {
        if method == "len" {
            if let ExprKind::Var(v) = &receiver.kind {
                let lk = format!("{}#len", v);
                let t = state.env.get(&lk).cloned().unwrap_or_else(|| Term::Var(lk));
                return vec![(state, t)];
            }
        } else if method == "is_empty"
            || method == "is_some"
            || method == "is_none"
            || method == "is_ok"
            || method == "is_err"
            || method == "contains"
        {
            let v = Term::Var(self.fresh_var(method));
            return vec![(state, v)];
        } else if method == "as_str" && args.is_empty() {
            if let Some(v) = extract_root_var(receiver) {
                let t = state.env.get(&v).cloned().unwrap_or_else(|| Term::Var(v));
                return vec![(state, t)];
            }
        } else if method == "unwrap" && args.is_empty() {
            let mut st = state;
            let recv_name = extract_root_var(receiver).unwrap_or_else(|| "opt".to_string());
            let tag_t = st
                .env
                .get(&format!("{}#tag", recv_name))
                .cloned()
                .unwrap_or_else(|| Term::Var(format!("{}#tag", recv_name)));
            let is_res = matches!(
                st.var_types.get(&recv_name).map(|t| t.strip_ref()),
                Some(Type::Result(_, _))
            );
            let msg = if is_res {
                format!("cannot `unwrap` potentially `Err` `Result` `{}`", recv_name)
            } else {
                format!("cannot `unwrap` potentially `None` `Option` `{}`", recv_name)
            };
            self.prove_obligation(
                &st.assumptions,
                &Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(1)),
                span,
                msg,
            );
            let inner_ty = match st.var_types.get(&recv_name).map(|t| t.strip_ref()) {
                Some(Type::Option(t)) | Some(Type::Result(t, _)) => (**t).clone(),
                _ => Type::I64,
            };
            let p0 = st
                .env
                .get(&format!("{}#p0", recv_name))
                .cloned()
                .unwrap_or_else(|| {
                    let fv = Term::Var(self.fresh_var(&format!("{}_ok", recv_name)));
                    add_type_bounds(&fv, &inner_ty, &mut st.assumptions);
                    fv
                });
            return vec![(st, p0)];
        } else if method == "unwrap_err" && args.is_empty() {
            let mut st = state;
            let recv_name = extract_root_var(receiver).unwrap_or_else(|| "res".to_string());
            let tag_t = st
                .env
                .get(&format!("{}#tag", recv_name))
                .cloned()
                .unwrap_or_else(|| Term::Var(format!("{}#tag", recv_name)));
            self.prove_obligation(
                &st.assumptions,
                &Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(0)),
                span,
                format!("cannot `unwrap_err` potentially `Ok` `Result` `{}`", recv_name),
            );
            let err_ty = match st.var_types.get(&recv_name).map(|t| t.strip_ref()) {
                Some(Type::Result(_, e)) => (**e).clone(),
                _ => Type::String,
            };
            let p1 = st
                .env
                .get(&format!("{}#p1", recv_name))
                .cloned()
                .unwrap_or_else(|| {
                    let fv = Term::Var(self.fresh_var(&format!("{}_err", recv_name)));
                    add_type_bounds(&fv, &err_ty, &mut st.assumptions);
                    fv
                });
            return vec![(st, p1)];
        } else if method == "alloc" && args.len() == 1 {
            let recv_name = extract_root_var(receiver).unwrap_or_else(|| "arena".to_string());
            let elem_ty = match state.var_types.get(&recv_name).map(|t| t.strip_ref()) {
                Some(Type::Arena(elem)) => (**elem).clone(),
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
                    span,
                    format!("`{}.alloc(...)` may overflow `Arena` length (`usize::MAX`)", recv_name),
                );
                st.env.insert(format!("{}[{}]", recv_name, old_len), val_term.clone());
                st.elem_writes.push((recv_name.clone(), old_len.clone(), val_term));
                st.env.insert(len_k, new_len);
                out.push((st, old_len));
            }
            return out;
        } else if method == "insert" && args.len() == 2 {
            let recv_name = extract_root_var(receiver).unwrap_or_else(|| "map".to_string());
            let val_ty = match state.var_types.get(&recv_name).map(|t| t.strip_ref()) {
                Some(Type::Map(v)) => (**v).clone(),
                _ => Type::I64,
            };
            let key_sym = map_key_sym(&args[0]);
            let k_evals = self.verify_expr(&args[0], state, Some(&Type::Str), entry_dec);
            let mut out = Vec::new();
            for (st1, _) in k_evals {
                for (mut st2, val_t) in self.verify_expr(&args[1], st1, Some(&val_ty), entry_dec) {
                    let len_k = format!("{}#len", recv_name);
                    let old_len = st2
                        .env
                        .get(&len_k)
                        .cloned()
                        .unwrap_or_else(|| Term::Var(len_k.clone()));
                    let max_new = Term::add(old_len.clone(), Term::Const(1));
                    self.prove_obligation(
                        &st2.assumptions,
                        &Formula::Cmp(CmpOp::Le, max_new.clone(), Term::Const(u64::MAX as i128)),
                        span,
                        format!("`{}.insert(...)` may overflow `Map` length (`usize::MAX`)", recv_name),
                    );
                    let new_len = Term::Var(self.fresh_var(&format!("{}_len", recv_name)));
                    st2.assumptions.push(Formula::Cmp(CmpOp::Ge, new_len.clone(), old_len));
                    st2.assumptions.push(Formula::Cmp(CmpOp::Le, new_len.clone(), max_new));
                    st2.assumptions.push(Formula::Cmp(CmpOp::Ge, new_len.clone(), Term::Const(1)));
                    st2.env.insert(len_k, new_len);
                    st2.assumptions
                        .push(Formula::BoolVar(format!("{}#has({})", recv_name, key_sym)));
                    st2.env
                        .insert(format!("{}#val({})", recv_name, key_sym), val_t);
                    out.push((st2, Term::Const(0)));
                }
            }
            return out;
        } else if method == "get" && args.len() == 1 {
            let recv_name = extract_root_var(receiver).unwrap_or_else(|| "col".to_string());
            let rty = state.var_types.get(&recv_name).map(|t| t.strip_ref()).cloned();
            if matches!(rty, Some(Type::Arena(_))) {
                let elem_ty = match rty {
                    Some(Type::Arena(elem)) => *elem,
                    _ => Type::I64,
                };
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
                            Formula::Cmp(CmpOp::Lt, idx_t.clone(), len_t),
                        ]),
                        span,
                        format!("arena index out of bounds on `{}`", recv_name),
                    );
                    let elem_k = format!("{}[{}]", recv_name, idx_t);
                    let res = st.env.get(&elem_k).cloned().unwrap_or_else(|| {
                        let fv = Term::Var(self.fresh_var(&format!("{}_elem", recv_name)));
                        add_type_bounds(&fv, &elem_ty, &mut st.assumptions);
                        fv
                    });
                    out.push((st, res));
                }
                return out;
            } else {
                let val_ty = match rty {
                    Some(Type::Map(v)) => *v,
                    _ => Type::I64,
                };
                let key_sym = map_key_sym(&args[0]);
                let k_evals = self.verify_expr(&args[0], state, Some(&Type::Str), entry_dec);
                let mut out = Vec::new();
                for (mut st, _) in k_evals {
                    let ov = self.fresh_var("map_get");
                    let tag_t = Term::Var(format!("{}#tag", ov));
                    st.env.insert(format!("{}#tag", ov), tag_t.clone());
                    st.assumptions
                        .push(Formula::Cmp(CmpOp::Ge, tag_t.clone(), Term::Const(0)));
                    st.assumptions
                        .push(Formula::Cmp(CmpOp::Le, tag_t.clone(), Term::Const(1)));
                    let has_f = Formula::BoolVar(format!("{}#has({})", recv_name, key_sym));
                    st.assumptions.push(Formula::implies(
                        has_f.clone(),
                        Formula::Cmp(CmpOp::Eq, tag_t.clone(), Term::Const(1)),
                    ));
                    st.assumptions.push(Formula::implies(
                        Formula::not(has_f),
                        Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(0)),
                    ));
                    let p0 = st
                        .env
                        .get(&format!("{}#val({})", recv_name, key_sym))
                        .cloned()
                        .unwrap_or_else(|| {
                            let fv = Term::Var(self.fresh_var("map_val"));
                            add_type_bounds(&fv, &val_ty, &mut st.assumptions);
                            fv
                        });
                    st.env.insert(format!("{}#p0", ov), p0);
                    out.push((st, Term::Var(ov)));
                }
                return out;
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
                    span,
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
                    span,
                    format!(
                        "`{}.push_byte(...)` may overflow `String` length (`usize::MAX`)",
                        recv_name
                    ),
                );
                st.env.insert(len_k, new_len.clone());
                if let Some(Term::Var(sym)) = st.env.get(&recv_name).cloned() {
                    st.env.insert(format!("{}#len", sym), new_len);
                }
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
                    span,
                    format!(
                        "`{}.push_str(...)` may overflow `String` length (`usize::MAX`)",
                        recv_name
                    ),
                );
                st.env.insert(len_k, new_len.clone());
                if let Some(Term::Var(sym)) = st.env.get(&recv_name).cloned() {
                    st.env.insert(format!("{}#len", sym), new_len);
                }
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
                    span,
                    format!(
                        "`{}.push(...)` may overflow `Vec` length (`usize::MAX`)",
                        recv_name
                    ),
                );
                st.env.insert(format!("{}[{}]", recv_name, old_len), val_term.clone());
                st.elem_writes.push((recv_name.clone(), old_len.clone(), val_term));
                st.env.insert(len_k, new_len.clone());
                if let Some(Term::Var(sym)) = st.env.get(&recv_name).cloned() {
                    st.env.insert(format!("{}#len", sym), new_len);
                }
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
                span,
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
            st.env.insert(len_k, new_len.clone());
            if let Some(Term::Var(sym)) = st.env.get(&recv_name).cloned() {
                st.env.insert(format!("{}#len", sym), new_len);
            }
            return vec![(st, popped)];
        }
        let v = Term::Var(self.fresh_var("method"));
        vec![(state, v)]
    }

    #[inline(never)]
    fn verify_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        state: SymState,
        expected: Option<&Type>,
        entry_dec: Option<&Term>,
    ) -> Vec<(SymState, Term)> {
        let scrut_evals = self.verify_expr(scrutinee, state, None, entry_dec);
        let scrut_root = extract_root_var(scrutinee);
        let mut out = Vec::new();
        for (st, scrut_t) in scrut_evals {
            let scrut_ty = scrut_root
                .as_ref()
                .and_then(|rv| st.var_types.get(rv))
                .map(|t| t.strip_ref().clone());
            let mut prior_negs: Vec<Formula> = Vec::new();
            for arm in arms {
                let mut arm_st = st.clone();
                arm_st.assumptions.extend(prior_negs.iter().cloned());
                let get_tag = |ast: &SymState| -> Term {
                    if let Some(ref rv) = scrut_root {
                        ast.env
                            .get(&format!("{}#tag", rv))
                            .cloned()
                            .unwrap_or_else(|| Term::Var(format!("{}#tag", rv)))
                    } else if let Term::Var(ref sv) = scrut_t {
                        ast.env
                            .get(&format!("{}#tag", sv))
                            .cloned()
                            .unwrap_or_else(|| Term::Var(format!("{}#tag", sv)))
                    } else {
                        scrut_t.clone()
                    }
                };
                let get_payload = |ast: &SymState, idx: usize| -> Option<Term> {
                    if let Some(ref rv) = scrut_root {
                        ast.env.get(&format!("{}#p{}", rv, idx)).cloned()
                    } else if let Term::Var(ref sv) = scrut_t {
                        ast.env.get(&format!("{}#p{}", sv, idx)).cloned()
                    } else {
                        None
                    }
                };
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
                    Pattern::OptSome(bname) => {
                        let tag_t = get_tag(&arm_st);
                        let bt = get_payload(&arm_st, 0)
                            .unwrap_or_else(|| Term::Var(self.fresh_var(bname)));
                        arm_st.env.insert(bname.clone(), bt.clone());
                        if let Some(Type::Option(inner)) = &scrut_ty {
                            arm_st.var_types.insert(bname.clone(), (**inner).clone());
                            add_type_bounds(&bt, inner.strip_ref(), &mut arm_st.assumptions);
                        }
                        Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(1)))
                    }
                    Pattern::OptNone => {
                        let tag_t = get_tag(&arm_st);
                        Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(0)))
                    }
                    Pattern::ResOk(bname) => {
                        let tag_t = get_tag(&arm_st);
                        let bt = get_payload(&arm_st, 0)
                            .unwrap_or_else(|| Term::Var(self.fresh_var(bname)));
                        arm_st.env.insert(bname.clone(), bt.clone());
                        if let Some(Type::Result(ok_t, _)) = &scrut_ty {
                            arm_st.var_types.insert(bname.clone(), (**ok_t).clone());
                            add_type_bounds(&bt, ok_t.strip_ref(), &mut arm_st.assumptions);
                        }
                        Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(1)))
                    }
                    Pattern::ResErr(bname) => {
                        let tag_t = get_tag(&arm_st);
                        let bt = get_payload(&arm_st, 1)
                            .unwrap_or_else(|| Term::Var(self.fresh_var(bname)));
                        arm_st.env.insert(bname.clone(), bt.clone());
                        if let Some(Type::Result(_, err_t)) = &scrut_ty {
                            arm_st.var_types.insert(bname.clone(), (**err_t).clone());
                            add_type_bounds(&bt, err_t.strip_ref(), &mut arm_st.assumptions);
                        }
                        Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(0)))
                    }
                    Pattern::EnumVariant {
                        enum_name,
                        variant,
                        bindings,
                    } => {
                        let edef = self.checked.enums.get(enum_name);
                        let vidx = edef
                            .and_then(|e| e.variants.iter().position(|v| &v.name == variant))
                            .unwrap_or(0);
                        let tag_t = get_tag(&arm_st);
                        if let Some(vdef) =
                            edef.and_then(|e| e.variants.iter().find(|v| &v.name == variant))
                        {
                            for (i, (bname, fty)) in
                                bindings.iter().zip(vdef.fields.iter()).enumerate()
                            {
                                let bound_t = get_payload(&arm_st, i)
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
                    for (nst, val) in self.verify_expr(&arm.body, arm_st, expected, entry_dec) {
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

    #[inline(never)]
    fn verify_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        span: Span,
        state: SymState,
        entry_dec: Option<&Term>,
    ) -> Vec<(SymState, Term)> {
        if callee == "println" || callee == "eprintln" || callee == "panic" {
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
                        if let Some(t) = st.env.get(&format!("{}#tag", arg_var)).cloned() {
                            callee_old_env.insert(format!("{}#tag", param.name), t);
                        }
                        for p_i in 0..8 {
                            if let Some(pv) =
                                st.env.get(&format!("{}#p{}", arg_var, p_i)).cloned()
                            {
                                callee_old_env.insert(format!("{}#p{}", param.name, p_i), pv);
                            }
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

            for req in &callee_def.requires {
                let expanded = inline_spec_fns(req, self.spec_fns, 0);
                if let Some(form) = expr_to_formula(
                    &expanded,
                    &callee_old_env,
                    &callee_old_env,
                    None,
                    &self.checked.structs,
                ) {
                    self.prove_obligation(
                        &st.assumptions,
                        &form,
                        span,
                        format!("precondition (`requires`) of `{}` not satisfied at call site", callee),
                    );
                }
            }

            let is_mutual_rec = callee != self.f.name
                && self.checked.recursive_fns.contains(callee)
                && self.checked.recursive_fns.contains(&self.f.name);
            if callee == self.f.name || is_mutual_rec {
                if let (Some(callee_dec), Some(d_entry)) = (&callee_def.decreases, entry_dec) {
                    let tmp_state = SymState {
                        assumptions: st.assumptions.clone(),
                        quantifiers: Vec::new(),
                        elem_writes: Vec::new(),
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
                            span,
                            format!("recursive call to `{}` does not strictly decrease termination measure", callee),
                        );
                    }
                }
            }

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
            if matches!(
                callee_def.ret_ty.strip_ref(),
                Type::Option(_) | Type::Result(_, _)
            ) {
                let tt = Term::Var(format!("{}#tag", ret_name));
                st.env.insert(format!("{}#tag", ret_name), tt.clone());
                callee_post_env.insert("result#tag".to_string(), tt.clone());
                st.assumptions
                    .push(Formula::Cmp(CmpOp::Ge, tt.clone(), Term::Const(0)));
                st.assumptions
                    .push(Formula::Cmp(CmpOp::Le, tt, Term::Const(1)));
                let p0 = Term::Var(format!("{}#p0", ret_name));
                st.env.insert(format!("{}#p0", ret_name), p0.clone());
                callee_post_env.insert("result#p0".to_string(), p0);
                let p1 = Term::Var(format!("{}#p1", ret_name));
                st.env.insert(format!("{}#p1", ret_name), p1.clone());
                callee_post_env.insert("result#p1".to_string(), p1);
            }
            for ens in &callee_def.ensures {
                let expanded = inline_spec_fns(ens, self.spec_fns, 0);
                if let Some(form) = expr_to_formula(
                    &expanded,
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

    fn assume_expr(
        &self,
        expr: &Expr,
        st: &mut SymState,
        res_term: Option<&Term>,
        env_override: Option<&HashMap<String, Term>>,
    ) {
        let env = env_override.unwrap_or(&st.env);
        match &expr.kind {
            ExprKind::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                self.assume_expr(lhs, st, res_term, env_override);
                self.assume_expr(rhs, st, res_term, env_override);
            }
            ExprKind::Forall {
                var,
                lo,
                hi,
                body,
            } => {
                if let (Some(lo_t), Some(hi_t)) = (
                    expr_to_term(lo, env, &st.old_env, res_term),
                    expr_to_term(hi, env, &st.old_env, res_term),
                ) {
                    st.quantifiers.push(QuantifiedFact {
                        var: var.clone(),
                        lo: lo_t,
                        hi: hi_t,
                        body: (**body).clone(),
                        env: env.clone(),
                        old_env: st.old_env.clone(),
                    });
                }
            }
            _ => {
                if let Some(form) =
                    expr_to_formula(expr, env, &st.old_env, res_term, &self.checked.structs)
                {
                    st.assumptions.push(form);
                }
            }
        }
    }

    fn instantiate_quantifiers(&self, st: &mut SymState, idx_term: &Term) {
        let qs = st.quantifiers.clone();
        for q in qs {
            let mut q_env = q.env.clone();
            q_env.insert(q.var.clone(), idx_term.clone());
            if let Some(body_f) =
                expr_to_formula(&q.body, &q_env, &q.old_env, None, &self.checked.structs)
            {
                let in_range = Formula::and(vec![
                    Formula::Cmp(CmpOp::Ge, idx_term.clone(), q.lo),
                    Formula::Cmp(CmpOp::Lt, idx_term.clone(), q.hi),
                ]);
                st.assumptions.push(Formula::implies(in_range, body_f));
            }
        }
    }

    fn prove_expr(
        &mut self,
        expr: &Expr,
        st: &SymState,
        post_env: &HashMap<String, Term>,
        res_term: Option<&Term>,
        span: Span,
        msg: &str,
    ) {
        match &expr.kind {
            ExprKind::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } => {
                self.prove_expr(lhs, st, post_env, res_term, span, msg);
                self.prove_expr(rhs, st, post_env, res_term, span, msg);
            }
            ExprKind::Forall {
                var,
                lo,
                hi,
                body,
            } => {
                if let (Some(lo_t), Some(hi_t)) = (
                    expr_to_term(lo, post_env, &st.old_env, res_term),
                    expr_to_term(hi, post_env, &st.old_env, res_term),
                ) {
                    let sk = Term::Var(self.fresh_var(var));
                    let mut sk_st = st.clone();
                    sk_st
                        .assumptions
                        .push(Formula::Cmp(CmpOp::Ge, sk.clone(), lo_t));
                    sk_st
                        .assumptions
                        .push(Formula::Cmp(CmpOp::Lt, sk.clone(), hi_t));
                    self.instantiate_quantifiers(&mut sk_st, &sk);
                    let mut sk_env = post_env.clone();
                    sk_env.insert(var.clone(), sk.clone());
                    for (arr, wi, wv) in &st.elem_writes {
                        let ak = format!("{}[{}]", arr, sk);
                        let elem_t = sk_env.get(&ak).cloned().unwrap_or_else(|| Term::Var(ak));
                        sk_st.assumptions.push(Formula::implies(
                            Formula::Cmp(CmpOp::Eq, sk.clone(), wi.clone()),
                            Formula::Cmp(CmpOp::Eq, elem_t, wv.clone()),
                        ));
                    }
                    self.prove_expr(body, &sk_st, &sk_env, res_term, span, msg);
                }
            }
            _ => {
                if let Some(form) =
                    expr_to_formula(expr, post_env, &st.old_env, res_term, &self.checked.structs)
                {
                    self.prove_obligation(&st.assumptions, &form, span, msg.to_string());
                }
            }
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
            ExprKind::MethodCall { method, .. } if method == "len" || method == "alloc" => {
                Type::Usize
            }
            ExprKind::MethodCall { method, .. }
                if method == "is_empty"
                    || method == "is_some"
                    || method == "is_none"
                    || method == "is_ok"
                    || method == "is_err"
                    || method == "contains" =>
            {
                Type::Bool
            }
            ExprKind::MethodCall { receiver, method, .. } if method == "get" => {
                match self.infer_expr_type(receiver, state).strip_ref() {
                    Type::Arena(elem) => (**elem).clone(),
                    Type::Map(v) => Type::Option(v.clone()),
                    _ => Type::I64,
                }
            }
            ExprKind::MethodCall { receiver, method, .. } if method == "unwrap" => {
                match self.infer_expr_type(receiver, state).strip_ref() {
                    Type::Option(t) | Type::Result(t, _) => (**t).clone(),
                    _ => Type::I64,
                }
            }
            ExprKind::MethodCall { receiver, method, .. } if method == "unwrap_err" => {
                match self.infer_expr_type(receiver, state).strip_ref() {
                    Type::Result(_, e) => (**e).clone(),
                    _ => Type::String,
                }
            }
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
            args,
        } if method == "len" && args.is_empty() => {
            if matches!(receiver.kind, ExprKind::Result) {
                let lk = "result#len".to_string();
                return Some(env.get(&lk).cloned().unwrap_or_else(|| Term::Var(lk)));
            }
            if let ExprKind::Var(v) = &receiver.kind {
                let lk = format!("{}#len", v);
                return Some(env.get(&lk).cloned().unwrap_or_else(|| Term::Var(lk)));
            }
            let rt = expr_to_term(receiver, env, old_env, result_term)?;
            Some(Term::Var(format!("{}#len", rt)))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } if method == "unwrap" && args.is_empty() => {
            if matches!(receiver.kind, ExprKind::Result) {
                let pk = "result#p0".to_string();
                return Some(env.get(&pk).cloned().unwrap_or_else(|| Term::Var(pk)));
            }
            if let ExprKind::Var(v) = &receiver.kind {
                let pk = format!("{}#p0", v);
                return Some(env.get(&pk).cloned().unwrap_or_else(|| Term::Var(pk)));
            }
            let rt = expr_to_term(receiver, env, old_env, result_term)?;
            Some(Term::Var(format!("{}#p0", rt)))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } if method == "unwrap_err" && args.is_empty() => {
            if matches!(receiver.kind, ExprKind::Result) {
                let pk = "result#p1".to_string();
                return Some(env.get(&pk).cloned().unwrap_or_else(|| Term::Var(pk)));
            }
            if let ExprKind::Var(v) = &receiver.kind {
                let pk = format!("{}#p1", v);
                return Some(env.get(&pk).cloned().unwrap_or_else(|| Term::Var(pk)));
            }
            let rt = expr_to_term(receiver, env, old_env, result_term)?;
            Some(Term::Var(format!("{}#p1", rt)))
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
                BinOp::BitAnd => Some(Term::BitAnd(Box::new(lt), Box::new(rt))),
                BinOp::BitOr => Some(Term::BitOr(Box::new(lt), Box::new(rt))),
                BinOp::BitXor => Some(Term::BitXor(Box::new(lt), Box::new(rt))),
                BinOp::Shl => Some(Term::Shl(Box::new(lt), Box::new(rt))),
                BinOp::Shr => Some(Term::Shr(Box::new(lt), Box::new(rt))),
                _ => None,
            }
        }
        ExprKind::Cast { expr: inner, .. } => expr_to_term(inner, env, old_env, result_term),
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
            let len_t = if matches!(receiver.kind, ExprKind::Result) {
                env.get("result#len")
                    .cloned()
                    .unwrap_or_else(|| Term::Var("result#len".to_string()))
            } else if let ExprKind::Var(v) = &receiver.kind {
                let lk = format!("{}#len", v);
                env.get(&lk).cloned().unwrap_or_else(|| Term::Var(lk))
            } else {
                let rt = expr_to_term(receiver, env, old_env, result_term)?;
                Term::Var(format!("{}#len", rt))
            };
            Some(Formula::Cmp(CmpOp::Eq, len_t, Term::Const(0)))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } if (method == "is_some" || method == "is_ok") && args.is_empty() => {
            let tag_t = if matches!(receiver.kind, ExprKind::Result) {
                env.get("result#tag")
                    .cloned()
                    .unwrap_or_else(|| Term::Var("result#tag".to_string()))
            } else if let ExprKind::Var(v) = &receiver.kind {
                let tk = format!("{}#tag", v);
                env.get(&tk).cloned().unwrap_or_else(|| Term::Var(tk))
            } else {
                let rt = expr_to_term(receiver, env, old_env, result_term)?;
                Term::Var(format!("{}#tag", rt))
            };
            Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(1)))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } if (method == "is_none" || method == "is_err") && args.is_empty() => {
            let tag_t = if matches!(receiver.kind, ExprKind::Result) {
                env.get("result#tag")
                    .cloned()
                    .unwrap_or_else(|| Term::Var("result#tag".to_string()))
            } else if let ExprKind::Var(v) = &receiver.kind {
                let tk = format!("{}#tag", v);
                env.get(&tk).cloned().unwrap_or_else(|| Term::Var(tk))
            } else {
                let rt = expr_to_term(receiver, env, old_env, result_term)?;
                Term::Var(format!("{}#tag", rt))
            };
            Some(Formula::Cmp(CmpOp::Eq, tag_t, Term::Const(0)))
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } if method == "contains" && args.len() == 1 => {
            let mname = extract_root_var(receiver)?;
            let ksym = map_key_sym(&args[0]);
            Some(Formula::BoolVar(format!("{}#has({})", mname, ksym)))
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
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            let cf = expr_to_formula(cond, env, old_env, result_term, structs)?;
            let tf = then_block
                .tail
                .as_ref()
                .and_then(|t| expr_to_formula(t, env, old_env, result_term, structs))?;
            let ef = else_block
                .as_ref()
                .and_then(|b| b.tail.as_ref())
                .and_then(|t| expr_to_formula(t, env, old_env, result_term, structs))?;
            Some(Formula::and(vec![
                Formula::implies(cf.clone(), tf),
                Formula::implies(Formula::not(cf), ef),
            ]))
        }
        _ => None,
    }
}

fn inline_spec_fns(expr: &Expr, spec_fns: &HashMap<String, &FnDef>, depth: usize) -> Expr {
    if depth > 16 || spec_fns.is_empty() {
        return expr.clone();
    }
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            if let Some(sfn) = spec_fns.get(callee) {
                if let Some(tail) = &sfn.body.tail {
                    let mut subst = HashMap::new();
                    for (p, a) in sfn.params.iter().zip(args.iter()) {
                        subst.insert(p.name.clone(), inline_spec_fns(a, spec_fns, depth + 1));
                    }
                    let body_sub = subst_expr(tail, &subst);
                    return inline_spec_fns(&body_sub, spec_fns, depth + 1);
                }
            }
            Expr {
                kind: ExprKind::Call {
                    callee: callee.clone(),
                    args: args
                        .iter()
                        .map(|a| inline_spec_fns(a, spec_fns, depth + 1))
                        .collect(),
                },
                span: expr.span,
            }
        }
        ExprKind::Unary { op, expr: inner } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(inline_spec_fns(inner, spec_fns, depth + 1)),
            },
            span: expr.span,
        },
        ExprKind::Old(inner) => Expr {
            kind: ExprKind::Old(Box::new(inline_spec_fns(inner, spec_fns, depth + 1))),
            span: expr.span,
        },
        ExprKind::Cast { expr: inner, ty } => Expr {
            kind: ExprKind::Cast {
                expr: Box::new(inline_spec_fns(inner, spec_fns, depth + 1)),
                ty: ty.clone(),
            },
            span: expr.span,
        },
        ExprKind::Binary { op, lhs, rhs } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                lhs: Box::new(inline_spec_fns(lhs, spec_fns, depth + 1)),
                rhs: Box::new(inline_spec_fns(rhs, spec_fns, depth + 1)),
            },
            span: expr.span,
        },
        ExprKind::Forall {
            var,
            lo,
            hi,
            body,
        } => Expr {
            kind: ExprKind::Forall {
                var: var.clone(),
                lo: Box::new(inline_spec_fns(lo, spec_fns, depth + 1)),
                hi: Box::new(inline_spec_fns(hi, spec_fns, depth + 1)),
                body: Box::new(inline_spec_fns(body, spec_fns, depth + 1)),
            },
            span: expr.span,
        },
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => Expr {
            kind: ExprKind::If {
                cond: Box::new(inline_spec_fns(cond, spec_fns, depth + 1)),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: then_block
                        .tail
                        .as_ref()
                        .map(|t| Box::new(inline_spec_fns(t, spec_fns, depth + 1))),
                    span: then_block.span,
                },
                else_block: else_block.as_ref().map(|eb| Block {
                    stmts: Vec::new(),
                    tail: eb
                        .tail
                        .as_ref()
                        .map(|t| Box::new(inline_spec_fns(t, spec_fns, depth + 1))),
                    span: eb.span,
                }),
            },
            span: expr.span,
        },
        _ => expr.clone(),
    }
}

fn subst_expr(expr: &Expr, subst: &HashMap<String, Expr>) -> Expr {
    match &expr.kind {
        ExprKind::Var(v) => subst.get(v).cloned().unwrap_or_else(|| expr.clone()),
        ExprKind::Unary { op, expr: inner } => Expr {
            kind: ExprKind::Unary {
                op: *op,
                expr: Box::new(subst_expr(inner, subst)),
            },
            span: expr.span,
        },
        ExprKind::Old(inner) => Expr {
            kind: ExprKind::Old(Box::new(subst_expr(inner, subst))),
            span: expr.span,
        },
        ExprKind::Cast { expr: inner, ty } => Expr {
            kind: ExprKind::Cast {
                expr: Box::new(subst_expr(inner, subst)),
                ty: ty.clone(),
            },
            span: expr.span,
        },
        ExprKind::Binary { op, lhs, rhs } => Expr {
            kind: ExprKind::Binary {
                op: *op,
                lhs: Box::new(subst_expr(lhs, subst)),
                rhs: Box::new(subst_expr(rhs, subst)),
            },
            span: expr.span,
        },
        ExprKind::Field { base, field } => Expr {
            kind: ExprKind::Field {
                base: Box::new(subst_expr(base, subst)),
                field: field.clone(),
            },
            span: expr.span,
        },
        ExprKind::Index { base, index } => Expr {
            kind: ExprKind::Index {
                base: Box::new(subst_expr(base, subst)),
                index: Box::new(subst_expr(index, subst)),
            },
            span: expr.span,
        },
        ExprKind::Call { callee, args } => Expr {
            kind: ExprKind::Call {
                callee: callee.clone(),
                args: args.iter().map(|a| subst_expr(a, subst)).collect(),
            },
            span: expr.span,
        },
        ExprKind::MethodCall {
            receiver,
            method,
            args,
        } => Expr {
            kind: ExprKind::MethodCall {
                receiver: Box::new(subst_expr(receiver, subst)),
                method: method.clone(),
                args: args.iter().map(|a| subst_expr(a, subst)).collect(),
            },
            span: expr.span,
        },
        ExprKind::Forall {
            var,
            lo,
            hi,
            body,
        } => {
            let mut inner_subst = subst.clone();
            inner_subst.remove(var);
            Expr {
                kind: ExprKind::Forall {
                    var: var.clone(),
                    lo: Box::new(subst_expr(lo, subst)),
                    hi: Box::new(subst_expr(hi, subst)),
                    body: Box::new(subst_expr(body, &inner_subst)),
                },
                span: expr.span,
            }
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => Expr {
            kind: ExprKind::If {
                cond: Box::new(subst_expr(cond, subst)),
                then_block: Block {
                    stmts: Vec::new(),
                    tail: then_block.tail.as_ref().map(|t| Box::new(subst_expr(t, subst))),
                    span: then_block.span,
                },
                else_block: else_block.as_ref().map(|eb| Block {
                    stmts: Vec::new(),
                    tail: eb.tail.as_ref().map(|t| Box::new(subst_expr(t, subst))),
                    span: eb.span,
                }),
            },
            span: expr.span,
        },
        _ => expr.clone(),
    }
}

fn expr_mentions_result(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Result => true,
        ExprKind::Old(inner)
        | ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::OptSome(inner)
        | ExprKind::ResOk(inner)
        | ExprKind::ResErr(inner) => expr_mentions_result(inner),
        ExprKind::Binary { lhs, rhs, .. } => expr_mentions_result(lhs) || expr_mentions_result(rhs),
        ExprKind::Field { base, .. } => expr_mentions_result(base),
        ExprKind::Index { base, index } => expr_mentions_result(base) || expr_mentions_result(index),
        ExprKind::Call { args, .. } => args.iter().any(expr_mentions_result),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_mentions_result(receiver) || args.iter().any(expr_mentions_result)
        }
        ExprKind::Forall { lo, hi, body, .. } => {
            expr_mentions_result(lo) || expr_mentions_result(hi) || expr_mentions_result(body)
        }
        _ => false,
    }
}

fn expr_mentions_var_outside_old(expr: &Expr, target: &str) -> bool {
    match &expr.kind {
        ExprKind::Old(_) => false,
        ExprKind::Var(v) => v == target,
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::OptSome(inner)
        | ExprKind::ResOk(inner)
        | ExprKind::ResErr(inner) => expr_mentions_var_outside_old(inner, target),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_mentions_var_outside_old(lhs, target) || expr_mentions_var_outside_old(rhs, target)
        }
        ExprKind::Field { base, .. } => expr_mentions_var_outside_old(base, target),
        ExprKind::Index { base, index } => {
            expr_mentions_var_outside_old(base, target) || expr_mentions_var_outside_old(index, target)
        }
        ExprKind::Call { args, .. } => args.iter().any(|a| expr_mentions_var_outside_old(a, target)),
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_mentions_var_outside_old(receiver, target)
                || args.iter().any(|a| expr_mentions_var_outside_old(a, target))
        }
        ExprKind::Forall { lo, hi, body, var } => {
            expr_mentions_var_outside_old(lo, target)
                || expr_mentions_var_outside_old(hi, target)
                || (var != target && expr_mentions_var_outside_old(body, target))
        }
        _ => false,
    }
}

fn map_key_sym(expr: &Expr) -> String {
    match &expr.kind {
        ExprKind::StrLit(s) => format!("\"{}\"", s),
        ExprKind::Var(v) => v.clone(),
        _ => "key".to_string(),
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
                || method == "alloc"
                || method == "insert"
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
