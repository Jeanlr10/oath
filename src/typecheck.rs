use crate::ast::*;
use crate::span::{DiagKind, Diagnostic, Span};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct CheckedProgram {
    pub structs: HashMap<String, StructDef>,
    pub enums: HashMap<String, EnumDef>,
    pub fn_sigs: HashMap<String, FnSig>,
    pub fn_effects: HashMap<String, BTreeSet<Effect>>,
    pub recursive_fns: HashSet<String>,
}

#[derive(Debug, Clone)]
pub struct FnSig {
    pub name: String,
    pub is_spec: bool,
    pub params: Vec<(String, Type)>,
    pub ret_ty: Type,
    pub effects: BTreeSet<Effect>,
}

#[derive(Debug, Clone)]
struct VarInfo {
    ty: Type,
    mutable: bool,
    moved: bool,
    is_mut_param: bool,
    was_mutated: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExprContext {
    Body,
    Requires,
    Ensures,
    Invariant,
    Decreases,
}

pub fn check_program(prog: &Program) -> Result<CheckedProgram, Vec<Diagnostic>> {
    let mut diags = Vec::new();

    // 1. Collect structs and enums
    let mut structs = HashMap::new();
    for s in &prog.structs {
        if structs.contains_key(&s.name) {
            diags.push(Diagnostic::new(
                DiagKind::TypeError,
                s.span,
                format!("duplicate struct `{}`", s.name),
            ));
        } else {
            structs.insert(s.name.clone(), s.clone());
        }
    }

    let mut enums = HashMap::new();
    for e in &prog.enums {
        if enums.contains_key(&e.name) || structs.contains_key(&e.name) {
            diags.push(Diagnostic::new(
                DiagKind::TypeError,
                e.span,
                format!("duplicate type `{}`", e.name),
            ));
        } else {
            enums.insert(e.name.clone(), e.clone());
        }
    }

    // 2. Collect function signatures
    let mut fn_sigs = HashMap::new();
    let mut fn_effects = HashMap::new();
    for f in &prog.functions {
        if fn_sigs.contains_key(&f.name) {
            diags.push(Diagnostic::new(
                DiagKind::TypeError,
                f.span,
                format!("duplicate function `{}`", f.name),
            ));
            continue;
        }
        let mut effs = BTreeSet::new();
        for (eff, sp) in &f.does {
            if !effs.insert(*eff) {
                diags.push(Diagnostic::new(
                    DiagKind::EffectError,
                    *sp,
                    format!("duplicate effect `{}` in `does` clause", eff),
                ));
            }
        }
        fn_effects.insert(f.name.clone(), effs.clone());
        fn_sigs.insert(
            f.name.clone(),
            FnSig {
                name: f.name.clone(),
                is_spec: f.is_spec,
                params: f.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect(),
                ret_ty: f.ret_ty.clone(),
                effects: effs,
            },
        );
    }

    // Build call graph to detect recursion
    let mut call_graph: HashMap<String, HashSet<String>> = HashMap::new();
    for f in &prog.functions {
        let mut callees = HashSet::new();
        collect_callees_block(&f.body, &mut callees);
        call_graph.insert(f.name.clone(), callees);
    }
    let recursive_fns = find_recursive_fns(&call_graph);

    let mut checker = Checker {
        structs: &structs,
        enums: &enums,
        fn_sigs: &fn_sigs,
        recursive_fns: &recursive_fns,
        loop_depth: 0,
        diags: &mut diags,
    };

    // Check struct field types and invariants
    for s in &prog.structs {
        checker.check_struct(s);
    }

    // Check enum variant field types
    for e in &prog.enums {
        checker.check_enum(e);
    }

    // Check each function
    for f in &prog.functions {
        checker.check_fn(f);
    }

    if diags.is_empty() {
        Ok(CheckedProgram {
            structs,
            enums,
            fn_sigs,
            fn_effects,
            recursive_fns,
        })
    } else {
        Err(diags)
    }
}

fn collect_callees_block(block: &Block, out: &mut HashSet<String>) {
    for st in &block.stmts {
        match st {
            Stmt::Let { init, .. } => collect_callees_expr(init, out),
            Stmt::Assign { target, value, .. } => {
                if let AssignTarget::Index { index, .. } = target {
                    collect_callees_expr(index, out);
                }
                collect_callees_expr(value, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_callees_expr(cond, out);
                collect_callees_block(body, out);
            }
            Stmt::Assert { expr, .. } => collect_callees_expr(expr, out),
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_callees_expr(v, out);
                }
            }
            Stmt::Expr { expr, .. } => collect_callees_expr(expr, out),
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(t) = &block.tail {
        collect_callees_expr(t, out);
    }
}

fn collect_callees_expr(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Unary { expr, .. }
        | ExprKind::Old(expr)
        | ExprKind::StringFrom(expr)
        | ExprKind::OptSome(expr)
        | ExprKind::ResOk(expr)
        | ExprKind::ResErr(expr)
        | ExprKind::FsReadToString(expr)
        | ExprKind::ProcessExit(expr)
        | ExprKind::Cast { expr, .. } => collect_callees_expr(expr, out),
        ExprKind::FsWrite { path, content } => {
            collect_callees_expr(path, out);
            collect_callees_expr(content, out);
        }
        ExprKind::FsWriteExe { path, bytes } => {
            collect_callees_expr(path, out);
            collect_callees_expr(bytes, out);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_callees_expr(lhs, out);
            collect_callees_expr(rhs, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_callees_expr(cond, out);
            collect_callees_block(then_block, out);
            if let Some(eb) = else_block {
                collect_callees_block(eb, out);
            }
        }
        ExprKind::Call { callee, args } => {
            out.insert(callee.clone());
            for a in args {
                collect_callees_expr(a, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_callees_expr(receiver, out);
            for a in args {
                collect_callees_expr(a, out);
            }
        }
        ExprKind::Field { base, .. } => collect_callees_expr(base, out),
        ExprKind::Index { base, index } => {
            collect_callees_expr(base, out);
            collect_callees_expr(index, out);
        }
        ExprKind::StructInit { fields, .. } => {
            for (_, v) in fields {
                collect_callees_expr(v, out);
            }
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                collect_callees_expr(e, out);
            }
        }
        ExprKind::EnumInit { args, .. } => {
            for a in args {
                collect_callees_expr(a, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_callees_expr(scrutinee, out);
            for arm in arms {
                collect_callees_expr(&arm.body, out);
            }
        }
        ExprKind::Forall { lo, hi, body, .. } => {
            collect_callees_expr(lo, out);
            collect_callees_expr(hi, out);
            collect_callees_expr(body, out);
        }
        ExprKind::Block(b) => collect_callees_block(b, out),
        _ => {}
    }
}

fn find_recursive_fns(graph: &HashMap<String, HashSet<String>>) -> HashSet<String> {
    let mut rec = HashSet::new();
    for start in graph.keys() {
        let mut visited = HashSet::new();
        let mut stack: Vec<String> = graph
            .get(start)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        while let Some(node) = stack.pop() {
            if &node == start {
                rec.insert(start.clone());
                break;
            }
            if visited.insert(node.clone()) {
                if let Some(nexts) = graph.get(&node) {
                    for n in nexts {
                        stack.push(n.clone());
                    }
                }
            }
        }
    }
    rec
}

struct Checker<'a> {
    structs: &'a HashMap<String, StructDef>,
    enums: &'a HashMap<String, EnumDef>,
    fn_sigs: &'a HashMap<String, FnSig>,
    recursive_fns: &'a HashSet<String>,
    loop_depth: usize,
    diags: &'a mut Vec<Diagnostic>,
}

impl<'a> Checker<'a> {
    fn validate_type(&mut self, ty: &Type, span: Span) {
        match ty {
            Type::Struct(name) => {
                if !self.structs.contains_key(name) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        span,
                        format!("unknown type `{}`", name),
                    ));
                }
            }
            Type::Enum(name) => {
                if !self.enums.contains_key(name) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        span,
                        format!("unknown enum `{}`", name),
                    ));
                }
            }
            Type::Ref(t)
            | Type::MutRef(t)
            | Type::Slice(t)
            | Type::Array(t, _)
            | Type::Vec(t)
            | Type::Option(t)
            | Type::Arena(t)
            | Type::Map(t) => {
                self.validate_type(t, span);
            }
            Type::Result(t, e) => {
                self.validate_type(t, span);
                self.validate_type(e, span);
            }
            _ => {}
        }
    }

    fn check_enum(&mut self, e: &EnumDef) {
        let mut seen = HashSet::new();
        for v in &e.variants {
            if !seen.insert(v.name.clone()) {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    v.span,
                    format!("duplicate variant `{}` in enum `{}`", v.name, e.name),
                ));
            }
            for ft in &v.fields {
                self.validate_type(ft, v.span);
            }
        }
    }

    fn check_struct(&mut self, s: &StructDef) {
        let mut env = HashMap::new();
        let mut seen = HashSet::new();
        for f in &s.fields {
            if !seen.insert(f.name.clone()) {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    f.span,
                    format!("duplicate field `{}` in struct `{}`", f.name, s.name),
                ));
            }
            self.validate_type(&f.ty, f.span);
            env.insert(
                f.name.clone(),
                VarInfo {
                    ty: f.ty.clone(),
                    mutable: false,
                    moved: false,
                    is_mut_param: false,
                    was_mutated: false,
                },
            );
        }
        let mut effs = BTreeSet::new();
        for inv in &s.invariants {
            let t = self.check_expr(
                inv,
                &mut env,
                Some(&Type::Bool),
                ExprContext::Invariant,
                &Type::Unit,
                &mut effs,
            );
            if t != Type::Bool {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    inv.span,
                    format!("struct invariant must be `bool`, found `{}`", t),
                ));
            }
        }
    }

    fn check_fn(&mut self, f: &FnDef) {
        let mut env: HashMap<String, VarInfo> = HashMap::new();
        for p in &f.params {
            self.validate_type(&p.ty, p.span);
            if env.contains_key(&p.name) {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    p.span,
                    format!("duplicate parameter `{}`", p.name),
                ));
            }
            let is_mut_param = matches!(p.ty, Type::MutRef(_));
            env.insert(
                p.name.clone(),
                VarInfo {
                    ty: p.ty.clone(),
                    mutable: is_mut_param,
                    moved: false,
                    is_mut_param,
                    was_mutated: false,
                },
            );
        }
        self.validate_type(&f.ret_ty, f.span);

        if f.is_spec {
            if !f.does.is_empty() {
                self.diags.push(Diagnostic::new(
                    DiagKind::EffectError,
                    f.span,
                    format!("`spec fn {}` cannot declare effects", f.name),
                ));
            }
            if !f.requires.is_empty() || !f.ensures.is_empty() || f.decreases.is_some() {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    f.span,
                    format!(
                        "`spec fn {}` cannot have `requires`, `ensures`, or `decreases` clauses",
                        f.name
                    ),
                ));
            }
            for p in &f.params {
                if matches!(p.ty, Type::MutRef(_)) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        p.span,
                        format!("`spec fn {}` cannot take `&mut` parameter `{}`", f.name, p.name),
                    ));
                }
            }
            if self.recursive_fns.contains(&f.name) {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    f.span,
                    format!("`spec fn {}` cannot be recursive", f.name),
                ));
            }
            let mut spec_effs = BTreeSet::new();
            if !f.body.stmts.is_empty() || f.body.tail.is_none() {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    f.body.span,
                    format!(
                        "`spec fn {}` body must be a single pure expression",
                        f.name
                    ),
                ));
            } else if let Some(tail) = &f.body.tail {
                let body_ty = self.check_expr(
                    tail,
                    &mut env,
                    Some(&f.ret_ty),
                    ExprContext::Requires,
                    &f.ret_ty,
                    &mut spec_effs,
                );
                if body_ty != f.ret_ty {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        tail.span,
                        format!(
                            "`spec fn {}` expects return type `{}`, found `{}`",
                            f.name, f.ret_ty, body_ty
                        ),
                    ));
                }
            }
            return;
        }

        let mut spec_effs = BTreeSet::new();
        for req in &f.requires {
            let t = self.check_expr(
                req,
                &mut env,
                Some(&Type::Bool),
                ExprContext::Requires,
                &f.ret_ty,
                &mut spec_effs,
            );
            if t != Type::Bool {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    req.span,
                    format!("`requires` clause must be `bool`, found `{}`", t),
                ));
            }
        }

        for ens in &f.ensures {
            let t = self.check_expr(
                ens,
                &mut env,
                Some(&Type::Bool),
                ExprContext::Ensures,
                &f.ret_ty,
                &mut spec_effs,
            );
            if t != Type::Bool {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    ens.span,
                    format!("`ensures` clause must be `bool`, found `{}`", t),
                ));
            }
        }

        if let Some(dec) = &f.decreases {
            let t = self.check_expr(
                dec,
                &mut env,
                None,
                ExprContext::Decreases,
                &f.ret_ty,
                &mut spec_effs,
            );
            if !t.is_int() {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    dec.span,
                    format!("`decreases` measure must be an integer, found `{}`", t),
                ));
            }
        }

        let mut actual_effects = BTreeSet::new();
        if self.recursive_fns.contains(&f.name) && f.decreases.is_none() {
            actual_effects.insert(Effect::Diverge);
        }

        let body_ty = self.check_block(
            &f.body,
            &mut env,
            Some(&f.ret_ty),
            &f.ret_ty,
            &mut actual_effects,
        );

        if body_ty != f.ret_ty && !(f.body.tail.is_none() && block_always_returns(&f.body)) {
            self.diags.push(Diagnostic::new(
                DiagKind::TypeError,
                f.body.span,
                format!(
                    "function `{}` expects return type `{}`, found `{}`",
                    f.name, f.ret_ty, body_ty
                ),
            ));
        }

        // Check `&mut` parameter tightness: every `&mut` parameter MUST be mutated!
        for p in &f.params {
            if let Some(info) = env.get(&p.name) {
                if info.is_mut_param && !info.was_mutated {
                    self.diags.push(
                        Diagnostic::new(
                            DiagKind::UnderpromiseError,
                            p.span,
                            format!(
                                "parameter `{}` in `{}` is `&mut` but is never mutated",
                                p.name, f.name
                            ),
                        )
                        .with_note("requesting `&mut` without mutating over-claims capabilities; use `&` instead"),
                    );
                }
            }
        }

        // Check EXACT effects: no underpromising, no overclaiming!
        let declared: BTreeSet<Effect> = f.does.iter().map(|(e, _)| *e).collect();
        for eff in &actual_effects {
            if !declared.contains(eff) {
                let note = if *eff == Effect::Diverge {
                    "add a `decreases { ... }` clause to prove termination, or explicitly declare `does [diverge]`"
                } else {
                    "Oath forbids underpromising effects; declare all effects explicitly in `does [...]`"
                };
                self.diags.push(
                    Diagnostic::new(
                        DiagKind::EffectError,
                        f.span,
                        format!(
                            "function `{}` performs undeclared effect `{}`",
                            f.name, eff
                        ),
                    )
                    .with_note(note),
                );
            }
        }
        for (eff, sp) in &f.does {
            if !actual_effects.contains(eff) {
                self.diags.push(
                    Diagnostic::new(
                        DiagKind::EffectError,
                        *sp,
                        format!(
                            "function `{}` declares effect `{}` in `does [...]`, but never performs it",
                            f.name, eff
                        ),
                    )
                    .with_note("effect declarations in Oath must be exact"),
                );
            }
        }
    }

    fn check_block(
        &mut self,
        block: &Block,
        env: &mut HashMap<String, VarInfo>,
        expected: Option<&Type>,
        ret_ty: &Type,
        effects: &mut BTreeSet<Effect>,
    ) -> Type {
        let saved_keys: HashSet<String> = env.keys().cloned().collect();
        for stmt in &block.stmts {
            self.check_stmt(stmt, env, ret_ty, effects);
        }
        let res = if let Some(tail) = &block.tail {
            self.check_expr(tail, env, expected, ExprContext::Body, ret_ty, effects)
        } else {
            Type::Unit
        };
        // Remove block-local bindings while preserving mutation/move flags on outer vars
        env.retain(|k, _| saved_keys.contains(k));
        res
    }

    fn check_stmt(
        &mut self,
        stmt: &Stmt,
        env: &mut HashMap<String, VarInfo>,
        ret_ty: &Type,
        effects: &mut BTreeSet<Effect>,
    ) {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                ty,
                init,
                span,
            } => {
                if let Some(t) = ty {
                    self.validate_type(t, *span);
                }
                let init_ty = self.check_expr(
                    init,
                    env,
                    ty.as_ref(),
                    ExprContext::Body,
                    ret_ty,
                    effects,
                );
                let final_ty = if let Some(ann) = ty {
                    if &init_ty != ann {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            *span,
                            format!("type mismatch in `let {}`: expected `{}`, found `{}`", name, ann, init_ty),
                        ));
                    }
                    ann.clone()
                } else {
                    init_ty
                };
                env.insert(
                    name.clone(),
                    VarInfo {
                        ty: final_ty,
                        mutable: *mutable,
                        moved: false,
                        is_mut_param: false,
                        was_mutated: false,
                    },
                );
            }
            Stmt::Assign {
                target,
                value,
                span,
            } => {
                let root = target.root_var().to_string();
                let target_ty = match env.get_mut(&root) {
                    None => {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            target.span(),
                            format!("undefined variable `{}`", root),
                        ));
                        return;
                    }
                    Some(info) => {
                        if info.moved {
                            self.diags.push(Diagnostic::new(
                                DiagKind::BorrowError,
                                target.span(),
                                format!("cannot assign to moved variable `{}`", root),
                            ));
                        }
                        if !info.mutable {
                            self.diags.push(Diagnostic::new(
                                DiagKind::BorrowError,
                                target.span(),
                                format!("cannot assign to immutable variable `{}`", root),
                            ));
                        }
                        info.was_mutated = true;
                        let base_ty = info.ty.strip_ref().clone();
                        match target {
                            AssignTarget::Var(_, _) => base_ty,
                            AssignTarget::Field { field, span: fsp, .. } => {
                                self.lookup_field(&base_ty, field, *fsp)
                            }
                            AssignTarget::Index { index, span: isp, .. } => {
                                let elem_ty = match base_ty {
                                    Type::Array(t, _) | Type::Slice(t) | Type::Vec(t) => *t,
                                    other => {
                                        self.diags.push(Diagnostic::new(
                                            DiagKind::TypeError,
                                            *isp,
                                            format!("cannot index into `{}`", other),
                                        ));
                                        Type::Unit
                                    }
                                };
                                let idx_ty = self.check_expr(
                                    index,
                                    env,
                                    Some(&Type::Usize),
                                    ExprContext::Body,
                                    ret_ty,
                                    effects,
                                );
                                if !idx_ty.is_int() {
                                    self.diags.push(Diagnostic::new(
                                        DiagKind::TypeError,
                                        index.span,
                                        format!("index must be an integer, found `{}`", idx_ty),
                                    ));
                                }
                                elem_ty
                            }
                        }
                    }
                };
                let val_ty = self.check_expr(
                    value,
                    env,
                    Some(&target_ty),
                    ExprContext::Body,
                    ret_ty,
                    effects,
                );
                if val_ty != target_ty && target_ty != Type::Unit {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        *span,
                        format!(
                            "assignment type mismatch: expected `{}`, found `{}`",
                            target_ty, val_ty
                        ),
                    ));
                }
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                span,
            } => {
                let cty = self.check_expr(
                    cond,
                    env,
                    Some(&Type::Bool),
                    ExprContext::Body,
                    ret_ty,
                    effects,
                );
                if cty != Type::Bool {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        cond.span,
                        format!("`while` condition must be `bool`, found `{}`", cty),
                    ));
                }
                let mut spec_effs = BTreeSet::new();
                for inv in invariants {
                    let ity = self.check_expr(
                        inv,
                        env,
                        Some(&Type::Bool),
                        ExprContext::Invariant,
                        ret_ty,
                        &mut spec_effs,
                    );
                    if ity != Type::Bool {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            inv.span,
                            format!("loop `invariant` must be `bool`, found `{}`", ity),
                        ));
                    }
                }
                if let Some(dec) = decreases {
                    let dty = self.check_expr(
                        dec,
                        env,
                        None,
                        ExprContext::Decreases,
                        ret_ty,
                        &mut spec_effs,
                    );
                    if !dty.is_int() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            dec.span,
                            format!("loop `decreases` must be an integer, found `{}`", dty),
                        ));
                    }
                } else {
                    effects.insert(Effect::Diverge);
                }
                let _ = span;
                self.loop_depth += 1;
                self.check_block(body, env, Some(&Type::Unit), ret_ty, effects);
                self.loop_depth -= 1;
            }
            Stmt::Break(sp) => {
                if self.loop_depth == 0 {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        *sp,
                        "`break` cannot be used outside of a loop",
                    ));
                }
            }
            Stmt::Continue(sp) => {
                if self.loop_depth == 0 {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        *sp,
                        "`continue` cannot be used outside of a loop",
                    ));
                }
            }
            Stmt::Assert { expr, .. } => {
                let mut spec_effs = BTreeSet::new();
                let t = self.check_expr(
                    expr,
                    env,
                    Some(&Type::Bool),
                    ExprContext::Invariant,
                    ret_ty,
                    &mut spec_effs,
                );
                if t != Type::Bool {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("`assert` expects `bool`, found `{}`", t),
                    ));
                }
            }
            Stmt::Return { value, span } => {
                let vty = if let Some(v) = value {
                    self.check_expr(v, env, Some(ret_ty), ExprContext::Body, ret_ty, effects)
                } else {
                    Type::Unit
                };
                if &vty != ret_ty {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        *span,
                        format!("`return` type mismatch: expected `{}`, found `{}`", ret_ty, vty),
                    ));
                }
            }
            Stmt::Expr { expr, .. } => {
                self.check_expr(expr, env, None, ExprContext::Body, ret_ty, effects);
            }
        }
    }

    fn lookup_field(&mut self, base_ty: &Type, field: &str, span: Span) -> Type {
        match base_ty {
            Type::Struct(sname) => {
                if let Some(sdef) = self.structs.get(sname) {
                    if let Some(fd) = sdef.fields.iter().find(|f| f.name == field) {
                        return fd.ty.clone();
                    }
                }
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    span,
                    format!("struct `{}` has no field `{}`", sname, field),
                ));
                Type::Unit
            }
            other => {
                self.diags.push(Diagnostic::new(
                    DiagKind::TypeError,
                    span,
                    format!("cannot access field `{}` on non-struct type `{}`", field, other),
                ));
                Type::Unit
            }
        }
    }

    fn check_expr(
        &mut self,
        expr: &Expr,
        env: &mut HashMap<String, VarInfo>,
        expected: Option<&Type>,
        ctx: ExprContext,
        ret_ty: &Type,
        effects: &mut BTreeSet<Effect>,
    ) -> Type {
        match &expr.kind {
            ExprKind::IntLit(_) => {
                if let Some(exp) = expected {
                    if exp.is_int() {
                        return exp.clone();
                    }
                }
                Type::I64
            }
            ExprKind::BoolLit(_) => Type::Bool,
            ExprKind::StrLit(_) => Type::Str,
            ExprKind::UnitLit => Type::Unit,
            ExprKind::Result => {
                if ctx != ExprContext::Ensures {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`result` is only valid inside `ensures` clauses",
                    ));
                }
                ret_ty.clone()
            }
            ExprKind::Old(inner) => {
                if ctx != ExprContext::Ensures {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`old(...)` is only valid inside `ensures` clauses",
                    ));
                }
                self.check_expr(inner, env, expected, ctx, ret_ty, effects)
            }
            ExprKind::Var(name) => {
                if let Some(info) = env.get_mut(name) {
                    if ctx == ExprContext::Body && info.moved {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            expr.span,
                            format!("use of moved value `{}`", name),
                        ));
                    }
                    let ty = info.ty.clone();
                    if ctx == ExprContext::Body && !ty.is_copy() {
                        // Moving a non-Copy owned struct (not &mut which reborrows)
                        if !matches!(ty, Type::MutRef(_)) {
                            info.moved = true;
                        }
                    }
                    ty
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("undefined variable `{}`", name),
                    ));
                    Type::Unit
                }
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    let t = self.check_expr(inner, env, expected, ctx, ret_ty, effects);
                    if !t.is_int() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("cannot negate non-integer `{}`", t),
                        ));
                    }
                    t
                }
                UnaryOp::Not => {
                    let t = self.check_expr(inner, env, Some(&Type::Bool), ctx, ret_ty, effects);
                    if t != Type::Bool {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("`!` expects `bool`, found `{}`", t),
                        ));
                    }
                    Type::Bool
                }
                UnaryOp::Ref => {
                    // Borrowing does not move!
                    if let ExprKind::Var(v) = &inner.kind {
                        if let Some(info) = env.get(v) {
                            if info.moved {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    expr.span,
                                    format!("cannot borrow moved value `{}`", v),
                                ));
                            }
                            if let Type::Array(elem, _) | Type::Vec(elem) = &info.ty {
                                if matches!(expected, Some(Type::Slice(_))) {
                                    return Type::Slice(elem.clone());
                                }
                            }
                            return Type::Ref(Box::new(info.ty.clone()));
                        }
                    }
                    let t = self.check_expr(inner, env, None, ctx, ret_ty, effects);
                    if let Type::Array(elem, _) | Type::Vec(elem) = t {
                        if matches!(expected, Some(Type::Slice(_))) {
                            return Type::Slice(elem);
                        }
                        return Type::Ref(Box::new(t_or_arr(elem)));
                    }
                    Type::Ref(Box::new(t))
                }
                UnaryOp::MutRef => {
                    if let ExprKind::Var(v) = &inner.kind {
                        if let Some(info) = env.get_mut(v) {
                            if info.moved {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    expr.span,
                                    format!("cannot mutably borrow moved value `{}`", v),
                                ));
                            }
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    expr.span,
                                    format!("cannot mutably borrow immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                            return Type::MutRef(Box::new(info.ty.strip_ref().clone()));
                        }
                    }
                    self.diags.push(Diagnostic::new(
                        DiagKind::BorrowError,
                        expr.span,
                        "`&mut` must borrow a mutable variable",
                    ));
                    Type::Unit
                }
                UnaryOp::Deref => {
                    let t = self.check_expr(inner, env, None, ctx, ret_ty, effects);
                    match t {
                        Type::Ref(i) | Type::MutRef(i) => *i,
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("cannot dereference `{}`", other),
                            ));
                            other
                        }
                    }
                }
            },
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor => {
                    let lt = self.check_expr(lhs, env, expected, ctx, ret_ty, effects);
                    let rt = self.check_expr(
                        rhs,
                        env,
                        if lt.is_int() { Some(&lt) } else { expected },
                        ctx,
                        ret_ty,
                        effects,
                    );
                    let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                        rt.clone()
                    } else {
                        lt
                    };
                    if !lt.is_int() || lt != rt {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("operator `{}` requires matching integer types, found `{}` and `{}`", op, lt, rt),
                        ));
                    }
                    lt
                }
                BinOp::Shl | BinOp::Shr => {
                    let lt = self.check_expr(lhs, env, expected, ctx, ret_ty, effects);
                    let rt = self.check_expr(rhs, env, Some(&Type::U32), ctx, ret_ty, effects);
                    if !lt.is_int() || !rt.is_int() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("shift `{}` requires integer operands, found `{}` and `{}`", op, lt, rt),
                        ));
                    }
                    lt
                }
                BinOp::Eq | BinOp::Ne => {
                    let lt = self.check_expr(lhs, env, None, ctx, ret_ty, effects);
                    let rt = self.check_expr(rhs, env, Some(&lt), ctx, ret_ty, effects);
                    let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                        rt.clone()
                    } else {
                        lt
                    };
                    if lt.strip_ref() != rt.strip_ref() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("cannot compare `{}` and `{}` with `{}`", lt, rt, op),
                        ));
                    }
                    Type::Bool
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let lt = self.check_expr(lhs, env, None, ctx, ret_ty, effects);
                    let rt = self.check_expr(rhs, env, Some(&lt), ctx, ret_ty, effects);
                    let lt = if matches!(lhs.kind, ExprKind::IntLit(_)) && rt.is_int() {
                        rt.clone()
                    } else {
                        lt
                    };
                    if !lt.is_int() || !rt.is_int() || (ctx == ExprContext::Body && lt != rt) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("comparison `{}` requires matching integers, found `{}` and `{}`", op, lt, rt),
                        ));
                    }
                    Type::Bool
                }
                BinOp::And | BinOp::Or | BinOp::Implies => {
                    let lt = self.check_expr(lhs, env, Some(&Type::Bool), ctx, ret_ty, effects);
                    let rt = self.check_expr(rhs, env, Some(&Type::Bool), ctx, ret_ty, effects);
                    if lt != Type::Bool || rt != Type::Bool {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("logical `{}` requires `bool`, found `{}` and `{}`", op, lt, rt),
                        ));
                    }
                    Type::Bool
                }
            },
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let ct = self.check_expr(cond, env, Some(&Type::Bool), ctx, ret_ty, effects);
                if ct != Type::Bool {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        cond.span,
                        format!("`if` condition must be `bool`, found `{}`", ct),
                    ));
                }
                let mut then_env = env.clone();
                let tt = self.check_block(then_block, &mut then_env, expected, ret_ty, effects);
                let et = if let Some(eb) = else_block {
                    let mut else_env = env.clone();
                    let et = self.check_block(eb, &mut else_env, expected, ret_ty, effects);
                    // Merge mutation flags (either branch mutating counts) and move flags
                    for (k, info) in env.iter_mut() {
                        let m1 = then_env.get(k).map(|v| v.was_mutated).unwrap_or(false);
                        let m2 = else_env.get(k).map(|v| v.was_mutated).unwrap_or(false);
                        info.was_mutated = info.was_mutated || m1 || m2;
                        let mv1 = then_env.get(k).map(|v| v.moved).unwrap_or(false);
                        let mv2 = else_env.get(k).map(|v| v.moved).unwrap_or(false);
                        info.moved = info.moved || mv1 || mv2;
                    }
                    et
                } else {
                    for (k, info) in env.iter_mut() {
                        let m1 = then_env.get(k).map(|v| v.was_mutated).unwrap_or(false);
                        info.was_mutated = info.was_mutated || m1;
                    }
                    Type::Unit
                };
                if tt != et {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("`if` branches have incompatible types: `{}` vs `{}`", tt, et),
                    ));
                }
                tt
            }
            ExprKind::Call { callee, args } => {
                if ctx != ExprContext::Body {
                    let is_spec_callee = self
                        .fn_sigs
                        .get(callee)
                        .map(|s| s.is_spec)
                        .unwrap_or(false);
                    if !is_spec_callee {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!(
                                "cannot call non-spec function `{}` inside a specification clause",
                                callee
                            ),
                        ));
                        return Type::Unit;
                    }
                } else if self
                    .fn_sigs
                    .get(callee)
                    .map(|s| s.is_spec)
                    .unwrap_or(false)
                {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("cannot call `spec fn {}` in runtime code", callee),
                    ));
                    return Type::Unit;
                }
                // Builtins
                if callee == "println" {
                    effects.insert(Effect::IoStdout);
                    for a in args {
                        self.check_expr(a, env, None, ctx, ret_ty, effects);
                    }
                    return Type::Unit;
                }
                if callee == "eprintln" {
                    effects.insert(Effect::IoStderr);
                    for a in args {
                        self.check_expr(a, env, None, ctx, ret_ty, effects);
                    }
                    return Type::Unit;
                }
                if callee == "panic" {
                    effects.insert(Effect::Panic);
                    for a in args {
                        self.check_expr(a, env, Some(&Type::Str), ctx, ret_ty, effects);
                    }
                    return Type::Unit;
                }

                let Some(sig) = self.fn_sigs.get(callee).cloned() else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("undefined function `{}`", callee),
                    ));
                    return Type::Unit;
                };

                if args.len() != sig.params.len() {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!(
                            "function `{}` expects {} arguments, got {}",
                            callee,
                            sig.params.len(),
                            args.len()
                        ),
                    ));
                }

                // Aliasing check: no variable may be borrowed as `&mut` while also passed elsewhere!
                let mut borrowed_vars: Vec<(String, bool, Span)> = Vec::new();
                for (i, arg) in args.iter().enumerate() {
                    let expected_arg = sig.params.get(i).map(|(_, t)| t);
                    match &arg.kind {
                        ExprKind::Unary {
                            op: UnaryOp::MutRef,
                            expr: inner,
                        } => {
                            if let ExprKind::Var(v) = &inner.kind {
                                borrowed_vars.push((v.clone(), true, arg.span));
                            }
                        }
                        ExprKind::Unary {
                            op: UnaryOp::Ref,
                            expr: inner,
                        } => {
                            if let ExprKind::Var(v) = &inner.kind {
                                borrowed_vars.push((v.clone(), false, arg.span));
                            }
                        }
                        ExprKind::Var(v) => {
                            let is_mut = matches!(expected_arg, Some(Type::MutRef(_)));
                            if is_mut {
                                if let Some(info) = env.get_mut(v) {
                                    info.was_mutated = true;
                                }
                            }
                            borrowed_vars.push((v.clone(), is_mut, arg.span));
                        }
                        _ => {}
                    }
                    let aty = self.check_expr(arg, env, expected_arg, ctx, ret_ty, effects);
                    if let Some((_, pty)) = sig.params.get(i) {
                        if &aty != pty {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                arg.span,
                                format!(
                                    "argument {} to `{}`: expected `{}`, found `{}`",
                                    i + 1,
                                    callee,
                                    pty,
                                    aty
                                ),
                            ));
                        }
                    }
                }

                for i in 0..borrowed_vars.len() {
                    for j in (i + 1)..borrowed_vars.len() {
                        if borrowed_vars[i].0 == borrowed_vars[j].0
                            && (borrowed_vars[i].1 || borrowed_vars[j].1)
                        {
                            self.diags.push(Diagnostic::new(
                                DiagKind::BorrowError,
                                borrowed_vars[j].2,
                                format!(
                                    "aliasing violation: `{}` is mutably borrowed while also accessed in the same call",
                                    borrowed_vars[i].0
                                ),
                            ));
                        }
                    }
                }

                for e in &sig.effects {
                    effects.insert(*e);
                }
                sig.ret_ty
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                // Accessing `.len()` / `.is_empty()` borrows without moving
                let recv_var = match &receiver.kind {
                    ExprKind::Var(v) => Some(v.clone()),
                    _ => None,
                };
                let rty = if let Some(ref v) = recv_var {
                    if let Some(info) = env.get(v) {
                        if ctx == ExprContext::Body && info.moved {
                            self.diags.push(Diagnostic::new(
                                DiagKind::BorrowError,
                                receiver.span,
                                format!("use of moved value `{}`", v),
                            ));
                        }
                        info.ty.clone()
                    } else {
                        self.check_expr(receiver, env, None, ctx, ret_ty, effects)
                    }
                } else {
                    self.check_expr(receiver, env, None, ctx, ret_ty, effects)
                };
                if method == "len" && args.is_empty() {
                    match rty.strip_ref() {
                        Type::Array(_, _)
                        | Type::Slice(_)
                        | Type::Vec(_)
                        | Type::Arena(_)
                        | Type::Map(_)
                        | Type::Str
                        | Type::String => Type::Usize,
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `len`", other),
                            ));
                            Type::Usize
                        }
                    }
                } else if method == "is_empty" && args.is_empty() {
                    match rty.strip_ref() {
                        Type::Array(_, _)
                        | Type::Slice(_)
                        | Type::Vec(_)
                        | Type::Arena(_)
                        | Type::Map(_)
                        | Type::Str
                        | Type::String => Type::Bool,
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `is_empty`", other),
                            ));
                            Type::Bool
                        }
                    }
                } else if (method == "is_some" || method == "is_none") && args.is_empty() {
                    match rty.strip_ref() {
                        Type::Option(_) => Type::Bool,
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `{}`", other, method),
                            ));
                            Type::Bool
                        }
                    }
                } else if (method == "is_ok" || method == "is_err") && args.is_empty() {
                    match rty.strip_ref() {
                        Type::Result(_, _) => Type::Bool,
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `{}`", other, method),
                            ));
                            Type::Bool
                        }
                    }
                } else if method == "unwrap" && args.is_empty() {
                    match rty.strip_ref() {
                        Type::Option(t) => (**t).clone(),
                        Type::Result(ok_t, _) => (**ok_t).clone(),
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `unwrap`", other),
                            ));
                            Type::Unit
                        }
                    }
                } else if method == "unwrap_err" && args.is_empty() {
                    match rty.strip_ref() {
                        Type::Result(_, err_t) => (**err_t).clone(),
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `unwrap_err`", other),
                            ));
                            Type::Unit
                        }
                    }
                } else if method == "alloc" && args.len() == 1 {
                    if ctx != ExprContext::Body {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            "cannot call `alloc` inside a specification clause",
                        ));
                        return Type::Usize;
                    }
                    let elem_ty = match rty.strip_ref() {
                        Type::Arena(elem) => (**elem).clone(),
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `alloc`", other),
                            ));
                            return Type::Usize;
                        }
                    };
                    if let Some(ref v) = recv_var {
                        if let Some(info) = env.get_mut(v) {
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    receiver.span,
                                    format!("cannot call `alloc` on immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            receiver.span,
                            "`alloc` must be called on a mutable variable",
                        ));
                    }
                    let val_ty = self.check_expr(&args[0], env, Some(&elem_ty), ctx, ret_ty, effects);
                    if val_ty != elem_ty {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!(
                                "argument to `alloc`: expected `{}`, found `{}`",
                                elem_ty, val_ty
                            ),
                        ));
                    }
                    effects.insert(Effect::Alloc);
                    Type::Usize
                } else if method == "insert" && args.len() == 2 {
                    if ctx != ExprContext::Body {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            "cannot call `insert` inside a specification clause",
                        ));
                        return Type::Unit;
                    }
                    let val_t = match rty.strip_ref() {
                        Type::Map(v) => (**v).clone(),
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `insert`", other),
                            ));
                            return Type::Unit;
                        }
                    };
                    if let Some(ref v) = recv_var {
                        if let Some(info) = env.get_mut(v) {
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    receiver.span,
                                    format!("cannot call `insert` on immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            receiver.span,
                            "`insert` must be called on a mutable variable",
                        ));
                    }
                    let kt = self.check_expr(&args[0], env, Some(&Type::Str), ctx, ret_ty, effects);
                    if !matches!(kt.strip_ref(), Type::Str | Type::String) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!("`insert` key must be `str` or `String`, found `{}`", kt),
                        ));
                    }
                    let vt = self.check_expr(&args[1], env, Some(&val_t), ctx, ret_ty, effects);
                    if vt != val_t {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[1].span,
                            format!("`insert` value: expected `{}`, found `{}`", val_t, vt),
                        ));
                    }
                    effects.insert(Effect::Alloc);
                    Type::Unit
                } else if method == "contains" && args.len() == 1 {
                    match rty.strip_ref() {
                        Type::Map(_) => {}
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `contains`", other),
                            ));
                        }
                    }
                    let kt = self.check_expr(&args[0], env, Some(&Type::Str), ctx, ret_ty, effects);
                    if !matches!(kt.strip_ref(), Type::Str | Type::String) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!("`contains` key must be `str` or `String`, found `{}`", kt),
                        ));
                    }
                    Type::Bool
                } else if method == "get" && args.len() == 1 {
                    match rty.strip_ref() {
                        Type::Arena(elem) => {
                            let elem_c = (**elem).clone();
                            let it = self.check_expr(
                                &args[0],
                                env,
                                Some(&Type::Usize),
                                ctx,
                                ret_ty,
                                effects,
                            );
                            if !it.is_int() {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    args[0].span,
                                    format!("arena `get` index must be an integer, found `{}`", it),
                                ));
                            }
                            elem_c
                        }
                        Type::Map(val_t) => {
                            let vc = val_t.clone();
                            let kt = self.check_expr(
                                &args[0],
                                env,
                                Some(&Type::Str),
                                ctx,
                                ret_ty,
                                effects,
                            );
                            if !matches!(kt.strip_ref(), Type::Str | Type::String) {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    args[0].span,
                                    format!("map `get` key must be `str` or `String`, found `{}`", kt),
                                ));
                            }
                            Type::Option(vc)
                        }
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `get`", other),
                            ));
                            Type::Unit
                        }
                    }
                } else if method == "byte_at" && args.len() == 1 {
                    match rty.strip_ref() {
                        Type::Str | Type::String => {}
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `byte_at`", other),
                            ));
                        }
                    }
                    let idx_ty = self.check_expr(&args[0], env, Some(&Type::Usize), ctx, ret_ty, effects);
                    if !idx_ty.is_int() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!("`byte_at` index must be an integer, found `{}`", idx_ty),
                        ));
                    }
                    Type::U8
                } else if method == "as_str" && args.is_empty() {
                    match rty.strip_ref() {
                        Type::String | Type::Str => Type::Str,
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `as_str`", other),
                            ));
                            Type::Str
                        }
                    }
                } else if method == "push_byte" && args.len() == 1 {
                    if ctx != ExprContext::Body {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            "cannot call `push_byte` inside a specification clause",
                        ));
                        return Type::Unit;
                    }
                    if !matches!(rty.strip_ref(), Type::String) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("type `{}` has no method `push_byte`", rty.strip_ref()),
                        ));
                        return Type::Unit;
                    }
                    if let Some(ref v) = recv_var {
                        if let Some(info) = env.get_mut(v) {
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    receiver.span,
                                    format!("cannot call `push_byte` on immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            receiver.span,
                            "`push_byte` must be called on a mutable variable",
                        ));
                    }
                    let val_ty = self.check_expr(&args[0], env, Some(&Type::U8), ctx, ret_ty, effects);
                    if val_ty != Type::U8 {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!("argument to `push_byte`: expected `u8`, found `{}`", val_ty),
                        ));
                    }
                    effects.insert(Effect::Alloc);
                    Type::Unit
                } else if method == "push_str" && args.len() == 1 {
                    if ctx != ExprContext::Body {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            "cannot call `push_str` inside a specification clause",
                        ));
                        return Type::Unit;
                    }
                    if !matches!(rty.strip_ref(), Type::String) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("type `{}` has no method `push_str`", rty.strip_ref()),
                        ));
                        return Type::Unit;
                    }
                    if let Some(ref v) = recv_var {
                        if let Some(info) = env.get_mut(v) {
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    receiver.span,
                                    format!("cannot call `push_str` on immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            receiver.span,
                            "`push_str` must be called on a mutable variable",
                        ));
                    }
                    let val_ty = self.check_expr(&args[0], env, Some(&Type::Str), ctx, ret_ty, effects);
                    if !matches!(val_ty.strip_ref(), Type::Str) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!("argument to `push_str`: expected `str`, found `{}`", val_ty),
                        ));
                    }
                    effects.insert(Effect::Alloc);
                    Type::Unit
                } else if method == "push" && args.len() == 1 {
                    if ctx != ExprContext::Body {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            "cannot call `push` inside a specification clause",
                        ));
                        return Type::Unit;
                    }
                    let elem_ty = match rty.strip_ref() {
                        Type::Vec(elem) => (**elem).clone(),
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `push`", other),
                            ));
                            return Type::Unit;
                        }
                    };
                    if let Some(ref v) = recv_var {
                        if let Some(info) = env.get_mut(v) {
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    receiver.span,
                                    format!("cannot call `push` on immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            receiver.span,
                            "`push` must be called on a mutable variable",
                        ));
                    }
                    let val_ty = self.check_expr(&args[0], env, Some(&elem_ty), ctx, ret_ty, effects);
                    if val_ty != elem_ty {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            args[0].span,
                            format!(
                                "argument to `push`: expected `{}`, found `{}`",
                                elem_ty, val_ty
                            ),
                        ));
                    }
                    effects.insert(Effect::Alloc);
                    Type::Unit
                } else if method == "pop" && args.is_empty() {
                    if ctx != ExprContext::Body {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            "cannot call `pop` inside a specification clause",
                        ));
                        return Type::Unit;
                    }
                    let elem_ty = match rty.strip_ref() {
                        Type::Vec(elem) => (**elem).clone(),
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!("type `{}` has no method `pop`", other),
                            ));
                            return Type::Unit;
                        }
                    };
                    if let Some(ref v) = recv_var {
                        if let Some(info) = env.get_mut(v) {
                            if !info.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::BorrowError,
                                    receiver.span,
                                    format!("cannot call `pop` on immutable variable `{}`", v),
                                ));
                            }
                            info.was_mutated = true;
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::BorrowError,
                            receiver.span,
                            "`pop` must be called on a mutable variable",
                        ));
                    }
                    elem_ty
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("unknown method `{}` on `{}`", method, rty),
                    ));
                    Type::Unit
                }
            }
            ExprKind::Field { base, field } => {
                // Field read borrows the base without moving it
                let bty = if let ExprKind::Var(v) = &base.kind {
                    if let Some(info) = env.get(v) {
                        if ctx == ExprContext::Body && info.moved {
                            self.diags.push(Diagnostic::new(
                                DiagKind::BorrowError,
                                base.span,
                                format!("use of moved value `{}`", v),
                            ));
                        }
                        info.ty.strip_ref().clone()
                    } else {
                        self.check_expr(base, env, None, ctx, ret_ty, effects)
                            .strip_ref()
                            .clone()
                    }
                } else {
                    self.check_expr(base, env, None, ctx, ret_ty, effects)
                        .strip_ref()
                        .clone()
                };
                self.lookup_field(&bty, field, expr.span)
            }
            ExprKind::Index { base, index } => {
                let bty = if let ExprKind::Var(v) = &base.kind {
                    env.get(v).map(|i| i.ty.clone()).unwrap_or_else(|| {
                        self.check_expr(base, env, None, ctx, ret_ty, effects)
                    })
                } else {
                    self.check_expr(base, env, None, ctx, ret_ty, effects)
                };
                let ity = self.check_expr(index, env, Some(&Type::Usize), ctx, ret_ty, effects);
                if !ity.is_int() {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        index.span,
                        format!("array index must be integer, found `{}`", ity),
                    ));
                }
                match bty.strip_ref() {
                    Type::Array(elem, _) | Type::Slice(elem) | Type::Vec(elem) => (**elem).clone(),
                    other => {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("cannot index into `{}`", other),
                        ));
                        Type::Unit
                    }
                }
            }
            ExprKind::StructInit { name, fields } => {
                let Some(sdef) = self.structs.get(name).cloned() else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("unknown struct `{}`", name),
                    ));
                    return Type::Unit;
                };
                let mut provided = HashSet::new();
                for (fname, fexpr) in fields {
                    provided.insert(fname.clone());
                    let expected_f = sdef.fields.iter().find(|f| &f.name == fname).map(|f| &f.ty);
                    let fty = self.check_expr(fexpr, env, expected_f, ctx, ret_ty, effects);
                    if let Some(exp) = expected_f {
                        if &fty != exp {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                fexpr.span,
                                format!(
                                    "field `{}` of `{}` expects `{}`, found `{}`",
                                    fname, name, exp, fty
                                ),
                            ));
                        }
                    } else {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            fexpr.span,
                            format!("struct `{}` has no field `{}`", name, fname),
                        ));
                    }
                }
                for f in &sdef.fields {
                    if !provided.contains(&f.name) {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            expr.span,
                            format!("missing field `{}` in initializer for `{}`", f.name, name),
                        ));
                    }
                }
                Type::Struct(name.clone())
            }
            ExprKind::ArrayLit(elems) => {
                if elems.is_empty() {
                    if let Some(Type::Array(et, 0)) = expected {
                        return Type::Array(et.clone(), 0);
                    }
                    return Type::Array(Box::new(Type::I64), 0);
                }
                let exp_elem = match expected {
                    Some(Type::Array(e, _)) | Some(Type::Slice(e)) => Some(e.as_ref()),
                    _ => None,
                };
                let first_ty = self.check_expr(&elems[0], env, exp_elem, ctx, ret_ty, effects);
                for e in &elems[1..] {
                    let et = self.check_expr(e, env, Some(&first_ty), ctx, ret_ty, effects);
                    if et != first_ty {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            e.span,
                            format!("array element type mismatch: expected `{}`, found `{}`", first_ty, et),
                        ));
                    }
                }
                Type::Array(Box::new(first_ty), elems.len())
            }
            ExprKind::VecNew => {
                if let Some(Type::Vec(elem)) = expected {
                    Type::Vec(elem.clone())
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`Vec::new()` requires an explicit `Vec<T>` type annotation",
                    ));
                    Type::Vec(Box::new(Type::Unit))
                }
            }
            ExprKind::StringNew => Type::String,
            ExprKind::OptSome(inner) => {
                let exp_inner = match expected {
                    Some(Type::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let t = self.check_expr(inner, env, exp_inner, ctx, ret_ty, effects);
                Type::Option(Box::new(t))
            }
            ExprKind::OptNone => {
                if let Some(Type::Option(t)) = expected {
                    Type::Option(t.clone())
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`None` requires an explicit `Option<T>` type annotation",
                    ));
                    Type::Option(Box::new(Type::Unit))
                }
            }
            ExprKind::ResOk(inner) => {
                if let Some(Type::Result(ok_t, err_t)) = expected {
                    let it = self.check_expr(inner, env, Some(ok_t), ctx, ret_ty, effects);
                    if &it != ok_t.as_ref() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            inner.span,
                            format!("`Ok(...)` expected `{}`, found `{}`", ok_t, it),
                        ));
                    }
                    Type::Result(ok_t.clone(), err_t.clone())
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`Ok(...)` requires an explicit `Result<T, E>` type annotation",
                    ));
                    let it = self.check_expr(inner, env, None, ctx, ret_ty, effects);
                    Type::Result(Box::new(it), Box::new(Type::String))
                }
            }
            ExprKind::ResErr(inner) => {
                if let Some(Type::Result(ok_t, err_t)) = expected {
                    let it = self.check_expr(inner, env, Some(err_t), ctx, ret_ty, effects);
                    if &it != err_t.as_ref() {
                        self.diags.push(Diagnostic::new(
                            DiagKind::TypeError,
                            inner.span,
                            format!("`Err(...)` expected `{}`, found `{}`", err_t, it),
                        ));
                    }
                    Type::Result(ok_t.clone(), err_t.clone())
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`Err(...)` requires an explicit `Result<T, E>` type annotation",
                    ));
                    let it = self.check_expr(inner, env, None, ctx, ret_ty, effects);
                    Type::Result(Box::new(Type::Unit), Box::new(it))
                }
            }
            ExprKind::ArenaNew => {
                if let Some(Type::Arena(elem)) = expected {
                    Type::Arena(elem.clone())
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`Arena::new()` requires an explicit `Arena<T>` type annotation",
                    ));
                    Type::Arena(Box::new(Type::Unit))
                }
            }
            ExprKind::MapNew => {
                if let Some(Type::Map(val_t)) = expected {
                    Type::Map(val_t.clone())
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`Map::new()` requires an explicit `Map<V>` type annotation",
                    ));
                    Type::Map(Box::new(Type::Unit))
                }
            }
            ExprKind::FsReadToString(path) => {
                let pt = self.check_expr(path, env, Some(&Type::Str), ctx, ret_ty, effects);
                if !matches!(pt.strip_ref(), Type::Str | Type::String) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        path.span,
                        format!("`fs::read_to_string` expects `str` or `String`, found `{}`", pt),
                    ));
                }
                effects.insert(Effect::IoFs);
                effects.insert(Effect::Alloc);
                Type::Result(Box::new(Type::String), Box::new(Type::String))
            }
            ExprKind::FsWrite { path, content } => {
                let pt = self.check_expr(path, env, Some(&Type::Str), ctx, ret_ty, effects);
                if !matches!(pt.strip_ref(), Type::Str | Type::String) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        path.span,
                        format!("`fs::write` path expects `str` or `String`, found `{}`", pt),
                    ));
                }
                let ct = self.check_expr(content, env, Some(&Type::Str), ctx, ret_ty, effects);
                if !matches!(ct.strip_ref(), Type::Str | Type::String) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        content.span,
                        format!("`fs::write` content expects `str` or `String`, found `{}`", ct),
                    ));
                }
                effects.insert(Effect::IoFs);
                Type::Result(Box::new(Type::Unit), Box::new(Type::String))
            }
            ExprKind::FsWriteExe { path, bytes } => {
                let pt = self.check_expr(path, env, Some(&Type::Str), ctx, ret_ty, effects);
                if !matches!(pt.strip_ref(), Type::Str | Type::String) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        path.span,
                        format!("`fs::write_exe` path expects `str` or `String`, found `{}`", pt),
                    ));
                }
                let bt = self.check_expr(bytes, env, None, ctx, ret_ty, effects);
                if !matches!(bt.strip_ref(), Type::Vec(inner) if matches!(inner.as_ref(), Type::U8)) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        bytes.span,
                        format!("`fs::write_exe` bytes expects `Vec<u8>` or `&Vec<u8>`, found `{}`", bt),
                    ));
                }
                effects.insert(Effect::IoFs);
                Type::Result(Box::new(Type::Unit), Box::new(Type::String))
            }
            ExprKind::EnvArgs => {
                effects.insert(Effect::Env);
                effects.insert(Effect::Alloc);
                Type::Vec(Box::new(Type::String))
            }
            ExprKind::ProcessExit(code) => {
                let ct = self.check_expr(code, env, Some(&Type::I32), ctx, ret_ty, effects);
                if ct != Type::I32 {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        code.span,
                        format!("`process::exit` expects `i32`, found `{}`", ct),
                    ));
                }
                effects.insert(Effect::Exit);
                Type::Unit
            }
            ExprKind::StringFrom(inner) => {
                let it = self.check_expr(inner, env, Some(&Type::Str), ctx, ret_ty, effects);
                if !matches!(it.strip_ref(), Type::Str) {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        inner.span,
                        format!("`String::from` expects `str`, found `{}`", it),
                    ));
                }
                effects.insert(Effect::Alloc);
                Type::String
            }
            ExprKind::Cast { expr: inner, ty } => {
                self.validate_type(ty, expr.span);
                let src_ty = self.check_expr(inner, env, None, ctx, ret_ty, effects);
                let src_ok = src_ty.is_int() || src_ty == Type::Bool;
                if !src_ok || !ty.is_int() {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("invalid cast `{}` as `{}`", src_ty, ty),
                    ));
                }
                ty.clone()
            }
            ExprKind::EnumInit {
                enum_name,
                variant,
                args,
            } => {
                let Some(edef) = self.enums.get(enum_name).cloned() else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("unknown enum `{}`", enum_name),
                    ));
                    return Type::Unit;
                };
                let Some(vdef) = edef.variants.iter().find(|v| &v.name == variant) else {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!("enum `{}` has no variant `{}`", enum_name, variant),
                    ));
                    return Type::Enum(enum_name.clone());
                };
                if args.len() != vdef.fields.len() {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!(
                            "variant `{}::{}` expects {} argument(s), got {}",
                            enum_name,
                            variant,
                            vdef.fields.len(),
                            args.len()
                        ),
                    ));
                }
                for (i, arg) in args.iter().enumerate() {
                    let exp_f = vdef.fields.get(i);
                    let aty = self.check_expr(arg, env, exp_f, ctx, ret_ty, effects);
                    if let Some(exp) = exp_f {
                        if &aty != exp {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                arg.span,
                                format!(
                                    "argument {} to `{}::{}`: expected `{}`, found `{}`",
                                    i + 1,
                                    enum_name,
                                    variant,
                                    exp,
                                    aty
                                ),
                            ));
                        }
                    }
                }
                Type::Enum(enum_name.clone())
            }
            ExprKind::Match { scrutinee, arms } => {
                let raw_sty = if let ExprKind::Var(v) = &scrutinee.kind {
                    if let Some(info) = env.get(v) {
                        if ctx == ExprContext::Body && info.moved {
                            self.diags.push(Diagnostic::new(
                                DiagKind::BorrowError,
                                scrutinee.span,
                                format!("use of moved value `{}`", v),
                            ));
                        }
                        info.ty.clone()
                    } else {
                        self.check_expr(scrutinee, env, None, ctx, ret_ty, effects)
                    }
                } else {
                    self.check_expr(scrutinee, env, None, ctx, ret_ty, effects)
                };
                let sty = raw_sty.strip_ref().clone();

                let mut arm_ty: Option<Type> = None;
                let mut has_wildcard = false;
                let mut covered_variants: HashSet<String> = HashSet::new();
                let mut covered_bools: HashSet<bool> = HashSet::new();
                let mut covered_some = false;
                let mut covered_none = false;
                let mut covered_ok = false;
                let mut covered_err = false;

                for arm in arms {
                    let mut arm_env = env.clone();
                    match &arm.pattern {
                        Pattern::Wildcard => {
                            has_wildcard = true;
                        }
                        Pattern::BoolLit(b) => {
                            if sty != Type::Bool {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    arm.span,
                                    format!("bool pattern does not match `{}`", sty),
                                ));
                            }
                            covered_bools.insert(*b);
                        }
                        Pattern::IntLit(_) => {
                            if !sty.is_int() {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    arm.span,
                                    format!("integer pattern does not match `{}`", sty),
                                ));
                            }
                        }
                        Pattern::OptSome(bname) => {
                            if let Type::Option(inner) = &sty {
                                arm_env.insert(
                                    bname.clone(),
                                    VarInfo {
                                        ty: (**inner).clone(),
                                        mutable: false,
                                        moved: false,
                                        is_mut_param: false,
                                        was_mutated: false,
                                    },
                                );
                                covered_some = true;
                            } else {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    arm.span,
                                    format!("`Some` pattern does not match `{}`", sty),
                                ));
                            }
                        }
                        Pattern::OptNone => {
                            if matches!(sty, Type::Option(_)) {
                                covered_none = true;
                            } else {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    arm.span,
                                    format!("`None` pattern does not match `{}`", sty),
                                ));
                            }
                        }
                        Pattern::ResOk(bname) => {
                            if let Type::Result(ok_t, _) = &sty {
                                arm_env.insert(
                                    bname.clone(),
                                    VarInfo {
                                        ty: (**ok_t).clone(),
                                        mutable: false,
                                        moved: false,
                                        is_mut_param: false,
                                        was_mutated: false,
                                    },
                                );
                                covered_ok = true;
                            } else {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    arm.span,
                                    format!("`Ok` pattern does not match `{}`", sty),
                                ));
                            }
                        }
                        Pattern::ResErr(bname) => {
                            if let Type::Result(_, err_t) = &sty {
                                arm_env.insert(
                                    bname.clone(),
                                    VarInfo {
                                        ty: (**err_t).clone(),
                                        mutable: false,
                                        moved: false,
                                        is_mut_param: false,
                                        was_mutated: false,
                                    },
                                );
                                covered_err = true;
                            } else {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    arm.span,
                                    format!("`Err` pattern does not match `{}`", sty),
                                ));
                            }
                        }
                        Pattern::EnumVariant {
                            enum_name,
                            variant,
                            bindings,
                        } => {
                            match &sty {
                                Type::Enum(ename) if ename == enum_name => {
                                    if let Some(edef) = self.enums.get(ename) {
                                        if let Some(vdef) =
                                            edef.variants.iter().find(|v| &v.name == variant)
                                        {
                                            if bindings.len() != vdef.fields.len() {
                                                self.diags.push(Diagnostic::new(
                                                    DiagKind::TypeError,
                                                    arm.span,
                                                    format!(
                                                        "pattern `{}::{}` expects {} binding(s), got {}",
                                                        enum_name,
                                                        variant,
                                                        vdef.fields.len(),
                                                        bindings.len()
                                                    ),
                                                ));
                                            }
                                            for (bname, fty) in
                                                bindings.iter().zip(vdef.fields.iter())
                                            {
                                                arm_env.insert(
                                                    bname.clone(),
                                                    VarInfo {
                                                        ty: fty.clone(),
                                                        mutable: false,
                                                        moved: false,
                                                        is_mut_param: false,
                                                        was_mutated: false,
                                                    },
                                                );
                                            }
                                            covered_variants.insert(variant.clone());
                                        } else {
                                            self.diags.push(Diagnostic::new(
                                                DiagKind::TypeError,
                                                arm.span,
                                                format!(
                                                    "enum `{}` has no variant `{}`",
                                                    ename, variant
                                                ),
                                            ));
                                        }
                                    }
                                }
                                _ => {
                                    self.diags.push(Diagnostic::new(
                                        DiagKind::TypeError,
                                        arm.span,
                                        format!(
                                            "pattern `{}::{}` does not match `{}`",
                                            enum_name, variant, sty
                                        ),
                                    ));
                                }
                            }
                        }
                    }

                    let body_ty = self.check_expr(
                        &arm.body,
                        &mut arm_env,
                        expected,
                        ctx,
                        ret_ty,
                        effects,
                    );
                    for (k, info) in env.iter_mut() {
                        if let Some(ai) = arm_env.get(k) {
                            info.was_mutated = info.was_mutated || ai.was_mutated;
                        }
                    }
                    if let Some(ref first) = arm_ty {
                        if &body_ty != first {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                arm.span,
                                format!(
                                    "`match` arm type mismatch: expected `{}`, found `{}`",
                                    first, body_ty
                                ),
                            ));
                        }
                    } else {
                        arm_ty = Some(body_ty);
                    }
                }

                // Exhaustiveness check
                if !has_wildcard {
                    match &sty {
                        Type::Enum(ename) => {
                            if let Some(edef) = self.enums.get(ename) {
                                let missing: Vec<&str> = edef
                                    .variants
                                    .iter()
                                    .filter(|v| !covered_variants.contains(&v.name))
                                    .map(|v| v.name.as_str())
                                    .collect();
                                if !missing.is_empty() {
                                    self.diags.push(Diagnostic::new(
                                        DiagKind::TypeError,
                                        expr.span,
                                        format!(
                                            "non-exhaustive `match` on `{}`: missing variant(s): {}",
                                            ename,
                                            missing.join(", ")
                                        ),
                                    ));
                                }
                            }
                        }
                        Type::Bool => {
                            if !covered_bools.contains(&true) || !covered_bools.contains(&false) {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    expr.span,
                                    "non-exhaustive `match` on `bool` (must cover `true` and `false` or `_`)",
                                ));
                            }
                        }
                        Type::Option(_) => {
                            if !covered_some || !covered_none {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    expr.span,
                                    "non-exhaustive `match` on `Option` (must cover `Some` and `None` or `_`)",
                                ));
                            }
                        }
                        Type::Result(_, _) => {
                            if !covered_ok || !covered_err {
                                self.diags.push(Diagnostic::new(
                                    DiagKind::TypeError,
                                    expr.span,
                                    "non-exhaustive `match` on `Result` (must cover `Ok` and `Err` or `_`)",
                                ));
                            }
                        }
                        _ => {
                            self.diags.push(Diagnostic::new(
                                DiagKind::TypeError,
                                expr.span,
                                format!(
                                    "non-exhaustive `match` on `{}` (add a wildcard `_` arm)",
                                    sty
                                ),
                            ));
                        }
                    }
                }

                arm_ty.unwrap_or(Type::Unit)
            }
            ExprKind::Forall {
                var,
                lo,
                hi,
                body,
            } => {
                if ctx == ExprContext::Body {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        "`forall` is only valid inside specification clauses",
                    ));
                    return Type::Bool;
                }
                let lo_ty = self.check_expr(lo, env, Some(&Type::Usize), ctx, ret_ty, effects);
                let hi_ty = self.check_expr(hi, env, Some(&lo_ty), ctx, ret_ty, effects);
                if !lo_ty.is_int() || !hi_ty.is_int() {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        expr.span,
                        format!(
                            "`forall` bounds must be integers, found `{}` and `{}`",
                            lo_ty, hi_ty
                        ),
                    ));
                }
                let mut q_env = env.clone();
                q_env.insert(
                    var.clone(),
                    VarInfo {
                        ty: lo_ty,
                        mutable: false,
                        moved: false,
                        is_mut_param: false,
                        was_mutated: false,
                    },
                );
                let bty = self.check_expr(body, &mut q_env, Some(&Type::Bool), ctx, ret_ty, effects);
                if bty != Type::Bool {
                    self.diags.push(Diagnostic::new(
                        DiagKind::TypeError,
                        body.span,
                        format!("`forall` body must be `bool`, found `{}`", bty),
                    ));
                }
                Type::Bool
            }
            ExprKind::Block(b) => self.check_block(b, env, expected, ret_ty, effects),
        }
    }
}

fn t_or_arr(elem: Box<Type>) -> Type {
    Type::Array(elem, 0)
}

fn block_always_returns(block: &Block) -> bool {
    block.stmts.iter().any(|s| matches!(s, Stmt::Return { .. }))
}
