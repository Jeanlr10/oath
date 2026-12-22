use crate::ast::*;
use std::collections::{BTreeMap, HashMap};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(i128),
    Str(String),
    Array(Vec<Value>),
    Map(BTreeMap<String, Value>),
    OptSome(Box<Value>),
    OptNone,
    ResOk(Box<Value>),
    ResErr(Box<Value>),
    Struct {
        name: String,
        fields: BTreeMap<String, Value>,
    },
    Enum {
        enum_name: String,
        variant: String,
        fields: Vec<Value>,
    },
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Unit => write!(f, "()"),
            Value::Bool(b) => write!(f, "{}", b),
            Value::Int(n) => write!(f, "{}", n),
            Value::Str(s) => write!(f, "{}", s),
            Value::Array(elems) => {
                write!(f, "[")?;
                for (i, elem) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", elem)?;
                }
                write!(f, "]")
            }
            Value::Map(m) => {
                write!(f, "Map {{ ")?;
                for (i, (k, v)) in m.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}: {}", k, v)?;
                }
                write!(f, " }}")
            }
            Value::OptSome(v) => write!(f, "Some({})", v),
            Value::OptNone => write!(f, "None"),
            Value::ResOk(v) => write!(f, "Ok({})", v),
            Value::ResErr(v) => write!(f, "Err({})", v),
            Value::Struct { name, fields } => {
                write!(f, "{} {{ ", name)?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}: {}", k, v)?;
                }
                write!(f, " }}")
            }
            Value::Enum {
                enum_name,
                variant,
                fields,
            } => {
                if fields.is_empty() {
                    write!(f, "{}::{}", enum_name, variant)
                } else {
                    write!(f, "{}::{}(", enum_name, variant)?;
                    for (i, v) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{}", v)?;
                    }
                    write!(f, ")")
                }
            }
        }
    }
}

enum EvalFlow {
    Return(Value),
    Break,
    Continue,
    Exit(i32),
    Err(String),
}

impl From<String> for EvalFlow {
    fn from(s: String) -> Self {
        EvalFlow::Err(s)
    }
}

struct Env {
    scopes: Vec<HashMap<String, Value>>,
}

impl Env {
    fn new() -> Self {
        Self {
            scopes: vec![HashMap::new()],
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn define(&mut self, name: String, val: Value) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, val);
        }
    }

    fn get(&self, name: &str) -> Option<&Value> {
        for scope in self.scopes.iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v);
            }
        }
        None
    }

    fn get_mut(&mut self, name: &str) -> Option<&mut Value> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(v) = scope.get_mut(name) {
                return Some(v);
            }
        }
        None
    }

    fn get_root(&self, name: &str) -> Option<&Value> {
        self.scopes.first().and_then(|s| s.get(name))
    }
}

struct Interpreter<'a> {
    functions: HashMap<&'a str, &'a FnDef>,
}

impl<'a> Interpreter<'a> {
    fn new(prog: &'a Program) -> Self {
        let mut functions = HashMap::new();
        for f in &prog.functions {
            functions.insert(f.name.as_str(), f);
        }
        Self { functions }
    }

    fn call_fn(&self, fn_name: &str, args: &mut [Value]) -> Result<Value, String> {
        let f = *self
            .functions
            .get(fn_name)
            .ok_or_else(|| format!("undefined function `{}`", fn_name))?;

        if args.len() != f.params.len() {
            return Err(format!(
                "function `{}` expects {} arguments, got {}",
                fn_name,
                f.params.len(),
                args.len()
            ));
        }

        let mut env = Env::new();
        for (param, val) in f.params.iter().zip(args.iter()) {
            env.define(param.name.clone(), val.clone());
        }

        let result = match self.eval_block(&f.body, &mut env) {
            Ok(v) => Ok(v),
            Err(EvalFlow::Return(v)) => Ok(v),
            Err(EvalFlow::Exit(code)) => Ok(Value::Int(code as i128)),
            Err(EvalFlow::Break) => Err("`break` outside of loop".to_string()),
            Err(EvalFlow::Continue) => Err("`continue` outside of loop".to_string()),
            Err(EvalFlow::Err(e)) => Err(e),
        };

        // Propagate `&mut` parameter mutations back to the caller regardless of
        // whether the function exited via tail expression or early `return`.
        if result.is_ok() {
            for (i, param) in f.params.iter().enumerate() {
                if matches!(param.ty, Type::MutRef(_)) {
                    if let Some(updated) = env.get_root(&param.name) {
                        args[i] = updated.clone();
                    }
                }
            }
        }

        result
    }

    fn eval_block(&self, block: &Block, env: &mut Env) -> Result<Value, EvalFlow> {
        env.push_scope();
        for stmt in &block.stmts {
            if let Err(flow) = self.eval_stmt(stmt, env) {
                env.pop_scope();
                return Err(flow);
            }
        }
        let val = match &block.tail {
            Some(tail) => match self.eval_expr(tail, env) {
                Ok(v) => v,
                Err(flow) => {
                    env.pop_scope();
                    return Err(flow);
                }
            },
            None => Value::Unit,
        };
        env.pop_scope();
        Ok(val)
    }

    fn eval_stmt(&self, stmt: &Stmt, env: &mut Env) -> Result<(), EvalFlow> {
        match stmt {
            Stmt::Let { name, init, .. } => {
                let val = self.eval_expr(init, env)?;
                env.define(name.clone(), val);
                Ok(())
            }
            Stmt::Assign { target, value, .. } => {
                let val = self.eval_expr(value, env)?;
                match target {
                    AssignTarget::Var(name, _) => {
                        let slot = env
                            .get_mut(name)
                            .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", name)))?;
                        *slot = val;
                    }
                    AssignTarget::Field { base, field, .. } => {
                        let slot = env
                            .get_mut(base)
                            .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", base)))?;
                        match slot {
                            Value::Struct { name, fields } => {
                                if let Some(fval) = fields.get_mut(field) {
                                    *fval = val;
                                } else {
                                    return Err(EvalFlow::Err(format!(
                                        "struct `{}` has no field `{}`",
                                        name, field
                                    )));
                                }
                            }
                            other => {
                                return Err(EvalFlow::Err(format!(
                                    "cannot assign field `{}` on non-struct value `{}`",
                                    field, other
                                )));
                            }
                        }
                    }
                    AssignTarget::Index { base, index, .. } => {
                        let idx_val = self.eval_expr(index, env)?;
                        let idx = expect_int(&idx_val, "array index")?;
                        let slot = env
                            .get_mut(base)
                            .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", base)))?;
                        match slot {
                            Value::Array(elems) => {
                                if idx < 0 || (idx as usize) >= elems.len() {
                                    return Err(EvalFlow::Err(format!(
                                        "index out of bounds: index {} for length {}",
                                        idx,
                                        elems.len()
                                    )));
                                }
                                elems[idx as usize] = val;
                            }
                            other => {
                                return Err(EvalFlow::Err(format!(
                                    "cannot index into non-array value `{}`",
                                    other
                                )));
                            }
                        }
                    }
                }
                Ok(())
            }
            Stmt::While { cond, body, .. } => {
                loop {
                    let c = self.eval_expr(cond, env)?;
                    if !expect_bool(&c, "while condition")? {
                        break;
                    }
                    match self.eval_block(body, env) {
                        Ok(_) => {}
                        Err(EvalFlow::Break) => break,
                        Err(EvalFlow::Continue) => continue,
                        Err(other) => return Err(other),
                    }
                }
                Ok(())
            }
            Stmt::Break(_) => Err(EvalFlow::Break),
            Stmt::Continue(_) => Err(EvalFlow::Continue),
            Stmt::Assert { expr, .. } => {
                let v = self.eval_expr(expr, env)?;
                if !expect_bool(&v, "assert")? {
                    return Err(EvalFlow::Err("assertion failed".to_string()));
                }
                Ok(())
            }
            Stmt::Return { value, .. } => {
                let v = match value {
                    Some(e) => self.eval_expr(e, env)?,
                    None => Value::Unit,
                };
                Err(EvalFlow::Return(v))
            }
            Stmt::Expr { expr, .. } => {
                self.eval_expr(expr, env)?;
                Ok(())
            }
        }
    }

    fn eval_expr(&self, expr: &Expr, env: &mut Env) -> Result<Value, EvalFlow> {
        match &expr.kind {
            ExprKind::IntLit(n) => Ok(Value::Int(*n)),
            ExprKind::BoolLit(b) => Ok(Value::Bool(*b)),
            ExprKind::StrLit(s) => Ok(Value::Str(s.clone())),
            ExprKind::UnitLit => Ok(Value::Unit),
            ExprKind::Var(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", name))),
            ExprKind::Result => Err(EvalFlow::Err(
                "`result` cannot be evaluated at runtime".to_string(),
            )),
            ExprKind::Old(_) => Err(EvalFlow::Err(
                "`old(...)` cannot be evaluated at runtime".to_string(),
            )),
            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    let v = self.eval_expr(inner, env)?;
                    let n = expect_int(&v, "unary `-`")?;
                    n.checked_neg()
                        .map(Value::Int)
                        .ok_or_else(|| EvalFlow::Err("integer overflow in negation".to_string()))
                }
                UnaryOp::Not => {
                    let v = self.eval_expr(inner, env)?;
                    let b = expect_bool(&v, "unary `!`")?;
                    Ok(Value::Bool(!b))
                }
                UnaryOp::Ref | UnaryOp::MutRef | UnaryOp::Deref => self.eval_expr(inner, env),
            },
            ExprKind::Binary { op, lhs, rhs } => self.eval_binary(*op, lhs, rhs, env),
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let c = self.eval_expr(cond, env)?;
                if expect_bool(&c, "if condition")? {
                    self.eval_block(then_block, env)
                } else if let Some(eb) = else_block {
                    self.eval_block(eb, env)
                } else {
                    Ok(Value::Unit)
                }
            }
            ExprKind::Call { callee, args } => self.eval_call(callee, args, env),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => self.eval_method_call(receiver, method, args, env),
            ExprKind::Match { scrutinee, arms } => self.eval_match(scrutinee, arms, env),
            ExprKind::Block(b) => self.eval_block(b, env),
            other => self.eval_other_expr(other, env),
        }
    }

    #[inline(never)]
    fn eval_binary(
        &self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        env: &mut Env,
    ) -> Result<Value, EvalFlow> {
        match op {
            BinOp::And => {
                let lv = self.eval_expr(lhs, env)?;
                if !expect_bool(&lv, "`&&`")? {
                    return Ok(Value::Bool(false));
                }
                let rv = self.eval_expr(rhs, env)?;
                Ok(Value::Bool(expect_bool(&rv, "`&&`")?))
            }
            BinOp::Or => {
                let lv = self.eval_expr(lhs, env)?;
                if expect_bool(&lv, "`||`")? {
                    return Ok(Value::Bool(true));
                }
                let rv = self.eval_expr(rhs, env)?;
                Ok(Value::Bool(expect_bool(&rv, "`||`")?))
            }
            BinOp::Implies => {
                let lv = self.eval_expr(lhs, env)?;
                if !expect_bool(&lv, "`==>`")? {
                    return Ok(Value::Bool(true));
                }
                let rv = self.eval_expr(rhs, env)?;
                Ok(Value::Bool(expect_bool(&rv, "`==>`")?))
            }
            BinOp::Eq => {
                let lv = self.eval_expr(lhs, env)?;
                let rv = self.eval_expr(rhs, env)?;
                Ok(Value::Bool(lv == rv))
            }
            BinOp::Ne => {
                let lv = self.eval_expr(lhs, env)?;
                let rv = self.eval_expr(rhs, env)?;
                Ok(Value::Bool(lv != rv))
            }
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge => {
                let lv = self.eval_expr(lhs, env)?;
                let rv = self.eval_expr(rhs, env)?;
                let a = expect_int(&lv, &format!("`{}`", op))?;
                let b = expect_int(&rv, &format!("`{}`", op))?;
                match op {
                    BinOp::Add => a
                        .checked_add(b)
                        .map(Value::Int)
                        .ok_or_else(|| EvalFlow::Err("integer overflow in `+`".to_string())),
                    BinOp::Sub => a
                        .checked_sub(b)
                        .map(Value::Int)
                        .ok_or_else(|| EvalFlow::Err("integer overflow in `-`".to_string())),
                    BinOp::Mul => a
                        .checked_mul(b)
                        .map(Value::Int)
                        .ok_or_else(|| EvalFlow::Err("integer overflow in `*`".to_string())),
                    BinOp::Div => {
                        if b == 0 {
                            return Err(EvalFlow::Err("division by zero".to_string()));
                        }
                        a.checked_div(b)
                            .map(Value::Int)
                            .ok_or_else(|| EvalFlow::Err("integer overflow in `/`".to_string()))
                    }
                    BinOp::Mod => {
                        if b == 0 {
                            return Err(EvalFlow::Err("modulo by zero".to_string()));
                        }
                        a.checked_rem(b)
                            .map(Value::Int)
                            .ok_or_else(|| EvalFlow::Err("integer overflow in `%`".to_string()))
                    }
                    BinOp::BitAnd => Ok(Value::Int(a & b)),
                    BinOp::BitOr => Ok(Value::Int(a | b)),
                    BinOp::BitXor => Ok(Value::Int(a ^ b)),
                    BinOp::Shl => Ok(Value::Int((a as u64).wrapping_shl(b as u32) as i128)),
                    BinOp::Shr => Ok(Value::Int((a as u64).wrapping_shr(b as u32) as i128)),
                    BinOp::Lt => Ok(Value::Bool(a < b)),
                    BinOp::Le => Ok(Value::Bool(a <= b)),
                    BinOp::Gt => Ok(Value::Bool(a > b)),
                    BinOp::Ge => Ok(Value::Bool(a >= b)),
                    _ => unreachable!(),
                }
            }
        }
    }

    #[inline(never)]
    fn eval_other_expr(&self, kind: &ExprKind, env: &mut Env) -> Result<Value, EvalFlow> {
        match kind {
            ExprKind::Field { base, field } => {
                let b = self.eval_expr(base, env)?;
                match b {
                    Value::Struct { name, fields } => fields.get(field).cloned().ok_or_else(|| {
                        EvalFlow::Err(format!("struct `{}` has no field `{}`", name, field))
                    }),
                    other => Err(EvalFlow::Err(format!(
                        "cannot access field `{}` on non-struct value `{}`",
                        field, other
                    ))),
                }
            }
            ExprKind::Index { base, index } => {
                let b = self.eval_expr(base, env)?;
                let idx_val = self.eval_expr(index, env)?;
                let idx = expect_int(&idx_val, "array index")?;
                match b {
                    Value::Array(elems) => {
                        if idx < 0 || (idx as usize) >= elems.len() {
                            return Err(EvalFlow::Err(format!(
                                "index out of bounds: index {} for length {}",
                                idx,
                                elems.len()
                            )));
                        }
                        Ok(elems[idx as usize].clone())
                    }
                    other => Err(EvalFlow::Err(format!(
                        "cannot index into non-array value `{}`",
                        other
                    ))),
                }
            }
            ExprKind::StructInit { name, fields } => {
                let mut map = BTreeMap::new();
                for (fname, fexpr) in fields {
                    let fval = self.eval_expr(fexpr, env)?;
                    map.insert(fname.clone(), fval);
                }
                Ok(Value::Struct {
                    name: name.clone(),
                    fields: map,
                })
            }
            ExprKind::ArrayLit(elems) => {
                let mut vals = Vec::with_capacity(elems.len());
                for e in elems {
                    vals.push(self.eval_expr(e, env)?);
                }
                Ok(Value::Array(vals))
            }
            ExprKind::VecNew | ExprKind::ArenaNew => Ok(Value::Array(Vec::new())),
            ExprKind::MapNew => Ok(Value::Map(BTreeMap::new())),
            ExprKind::OptSome(inner) => Ok(Value::OptSome(Box::new(self.eval_expr(inner, env)?))),
            ExprKind::OptNone => Ok(Value::OptNone),
            ExprKind::ResOk(inner) => Ok(Value::ResOk(Box::new(self.eval_expr(inner, env)?))),
            ExprKind::ResErr(inner) => Ok(Value::ResErr(Box::new(self.eval_expr(inner, env)?))),
            ExprKind::FsReadToString(path) => {
                let pv = self.eval_expr(path, env)?;
                let p = match pv {
                    Value::Str(s) => s,
                    other => {
                        return Err(EvalFlow::Err(format!(
                            "expected `str` path in `fs::read_to_string`, found `{}`",
                            other
                        )));
                    }
                };
                match std::fs::read_to_string(&p) {
                    Ok(content) => Ok(Value::ResOk(Box::new(Value::Str(content)))),
                    Err(e) => Ok(Value::ResErr(Box::new(Value::Str(e.to_string())))),
                }
            }
            ExprKind::FsWrite { path, content } => {
                let pv = self.eval_expr(path, env)?;
                let cv = self.eval_expr(content, env)?;
                let (p, c) = match (pv, cv) {
                    (Value::Str(p), Value::Str(c)) => (p, c),
                    _ => {
                        return Err(EvalFlow::Err(
                            "expected `str` path and content in `fs::write`".to_string(),
                        ));
                    }
                };
                match std::fs::write(&p, &c) {
                    Ok(()) => Ok(Value::ResOk(Box::new(Value::Unit))),
                    Err(e) => Ok(Value::ResErr(Box::new(Value::Str(e.to_string())))),
                }
            }
            ExprKind::FsWriteExe { path, bytes } => {
                let pv = self.eval_expr(path, env)?;
                let bv = self.eval_expr(bytes, env)?;
                let p = match pv {
                    Value::Str(p) => p,
                    _ => {
                        return Err(EvalFlow::Err(
                            "expected `str` path in `fs::write_exe`".to_string(),
                        ));
                    }
                };
                let elems = match bv {
                    Value::Array(arr) => arr,
                    _ => {
                        return Err(EvalFlow::Err(
                            "expected `Vec<u8>` bytes in `fs::write_exe`".to_string(),
                        ));
                    }
                };
                let mut packed = Vec::with_capacity(elems.len());
                for elem in elems {
                    let b = expect_int(&elem, "`fs::write_exe` byte")?;
                    packed.push(b as u8);
                }
                match crate::elf64::write_executable(std::path::Path::new(&p), &packed) {
                    Ok(()) => Ok(Value::ResOk(Box::new(Value::Unit))),
                    Err(e) => Ok(Value::ResErr(Box::new(Value::Str(e.to_string())))),
                }
            }
            ExprKind::EnvArgs => {
                let args: Vec<Value> = std::env::args().map(Value::Str).collect();
                Ok(Value::Array(args))
            }
            ExprKind::ProcessExit(code) => {
                let cv = self.eval_expr(code, env)?;
                let c = expect_int(&cv, "`process::exit`")?;
                Err(EvalFlow::Exit(c as i32))
            }
            ExprKind::StringNew => Ok(Value::Str(String::new())),
            ExprKind::StringFrom(inner) => match self.eval_expr(inner, env)? {
                Value::Str(s) => Ok(Value::Str(s)),
                other => Err(EvalFlow::Err(format!(
                    "expected `str` in `String::from`, found `{}`",
                    other
                ))),
            },
            ExprKind::Cast { expr: inner, .. } => {
                let v = self.eval_expr(inner, env)?;
                match v {
                    Value::Int(n) => Ok(Value::Int(n)),
                    Value::Bool(b) => Ok(Value::Int(if b { 1 } else { 0 })),
                    other => Err(EvalFlow::Err(format!("cannot cast `{}`", other))),
                }
            }
            ExprKind::EnumInit {
                enum_name,
                variant,
                args,
            } => {
                let mut fields = Vec::with_capacity(args.len());
                for a in args {
                    fields.push(self.eval_expr(a, env)?);
                }
                Ok(Value::Enum {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields,
                })
            }
            ExprKind::Forall { .. } => Err(EvalFlow::Err(
                "`forall` is specification-only and cannot be evaluated at runtime".to_string(),
            )),
            _ => unreachable!("handled in eval_expr"),
        }
    }

    #[inline(never)]
    fn eval_call(&self, callee: &str, args: &[Expr], env: &mut Env) -> Result<Value, EvalFlow> {
        if callee == "println" {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(self.eval_expr(a, env)?);
            }
            if vals.is_empty() {
                println!();
            } else {
                let rendered: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
                println!("{}", rendered.join(" "));
            }
            return Ok(Value::Unit);
        }
        if callee == "eprintln" {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(self.eval_expr(a, env)?);
            }
            if vals.is_empty() {
                eprintln!();
            } else {
                let rendered: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
                eprintln!("{}", rendered.join(" "));
            }
            return Ok(Value::Unit);
        }
        if callee == "panic" {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(self.eval_expr(a, env)?);
            }
            let msg = if vals.is_empty() {
                "panic".to_string()
            } else {
                let rendered: Vec<String> = vals.iter().map(|v| v.to_string()).collect();
                format!("panic: {}", rendered.join(" "))
            };
            return Err(EvalFlow::Err(msg));
        }

        let callee_fn = *self
            .functions
            .get(callee)
            .ok_or_else(|| EvalFlow::Err(format!("undefined function `{}`", callee)))?;

        let mut arg_vals = Vec::with_capacity(args.len());
        let mut mut_targets: Vec<Option<String>> = Vec::with_capacity(args.len());

        for (i, arg) in args.iter().enumerate() {
            let is_mut_param = callee_fn
                .params
                .get(i)
                .map(|p| matches!(p.ty, Type::MutRef(_)))
                .unwrap_or(false);

            let target_var = if is_mut_param {
                match &arg.kind {
                    ExprKind::Unary {
                        op: UnaryOp::MutRef,
                        expr: inner,
                    } => match &inner.kind {
                        ExprKind::Var(v) => Some(v.clone()),
                        _ => None,
                    },
                    ExprKind::Var(v) => Some(v.clone()),
                    _ => None,
                }
            } else {
                None
            };

            arg_vals.push(self.eval_expr(arg, env)?);
            mut_targets.push(target_var);
        }

        let ret = self
            .call_fn(callee, &mut arg_vals)
            .map_err(EvalFlow::Err)?;

        for (target, updated_val) in mut_targets.into_iter().zip(arg_vals.into_iter()) {
            if let Some(var_name) = target {
                if let Some(slot) = env.get_mut(&var_name) {
                    *slot = updated_val;
                }
            }
        }

        Ok(ret)
    }

    #[inline(never)]
    fn eval_method_call(
        &self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        env: &mut Env,
    ) -> Result<Value, EvalFlow> {
        if (method == "push" || method == "alloc") && args.len() == 1 {
            let val = self.eval_expr(&args[0], env)?;
            let vname = match &receiver.kind {
                ExprKind::Var(v) => v.clone(),
                _ => {
                    return Err(EvalFlow::Err(format!(
                        "`{}` receiver must be a variable",
                        method
                    )));
                }
            };
            let slot = env
                .get_mut(&vname)
                .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", vname)))?;
            match slot {
                Value::Array(elems) => {
                    let id = elems.len();
                    elems.push(val);
                    return if method == "alloc" {
                        Ok(Value::Int(id as i128))
                    } else {
                        Ok(Value::Unit)
                    };
                }
                other => {
                    return Err(EvalFlow::Err(format!(
                        "value `{}` has no method `{}`",
                        other, method
                    )));
                }
            }
        }
        if method == "insert" && args.len() == 2 {
            let kv = self.eval_expr(&args[0], env)?;
            let key = match kv {
                Value::Str(s) => s,
                other => {
                    return Err(EvalFlow::Err(format!(
                        "expected `str` key in `insert`, found `{}`",
                        other
                    )));
                }
            };
            let val = self.eval_expr(&args[1], env)?;
            let vname = match &receiver.kind {
                ExprKind::Var(v) => v.clone(),
                _ => {
                    return Err(EvalFlow::Err(
                        "`insert` receiver must be a variable".to_string(),
                    ));
                }
            };
            let slot = env
                .get_mut(&vname)
                .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", vname)))?;
            match slot {
                Value::Map(m) => {
                    m.insert(key, val);
                    return Ok(Value::Unit);
                }
                other => {
                    return Err(EvalFlow::Err(format!(
                        "value `{}` has no method `insert`",
                        other
                    )));
                }
            }
        }
        if method == "pop" && args.is_empty() {
            let vname = match &receiver.kind {
                ExprKind::Var(v) => v.clone(),
                _ => {
                    return Err(EvalFlow::Err(
                        "`pop` receiver must be a variable".to_string(),
                    ));
                }
            };
            let slot = env
                .get_mut(&vname)
                .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", vname)))?;
            match slot {
                Value::Array(elems) => {
                    return elems
                        .pop()
                        .ok_or_else(|| EvalFlow::Err("pop on empty Vec".to_string()));
                }
                other => {
                    return Err(EvalFlow::Err(format!(
                        "value `{}` has no method `pop`",
                        other
                    )));
                }
            }
        }
        if method == "push_byte" && args.len() == 1 {
            let val = self.eval_expr(&args[0], env)?;
            let b = expect_int(&val, "`push_byte`")?;
            let vname = match &receiver.kind {
                ExprKind::Var(v) => v.clone(),
                _ => {
                    return Err(EvalFlow::Err(
                        "`push_byte` receiver must be a variable".to_string(),
                    ));
                }
            };
            let slot = env
                .get_mut(&vname)
                .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", vname)))?;
            match slot {
                Value::Str(s) => {
                    s.push((b as u8) as char);
                    return Ok(Value::Unit);
                }
                other => {
                    return Err(EvalFlow::Err(format!(
                        "value `{}` has no method `push_byte`",
                        other
                    )));
                }
            }
        }
        if method == "push_str" && args.len() == 1 {
            let val = self.eval_expr(&args[0], env)?;
            let add = match val {
                Value::Str(s) => s,
                other => {
                    return Err(EvalFlow::Err(format!(
                        "expected `str` in `push_str`, found `{}`",
                        other
                    )));
                }
            };
            let vname = match &receiver.kind {
                ExprKind::Var(v) => v.clone(),
                _ => {
                    return Err(EvalFlow::Err(
                        "`push_str` receiver must be a variable".to_string(),
                    ));
                }
            };
            let slot = env
                .get_mut(&vname)
                .ok_or_else(|| EvalFlow::Err(format!("undefined variable `{}`", vname)))?;
            match slot {
                Value::Str(s) => {
                    s.push_str(&add);
                    return Ok(Value::Unit);
                }
                other => {
                    return Err(EvalFlow::Err(format!(
                        "value `{}` has no method `push_str`",
                        other
                    )));
                }
            }
        }
        let recv = self.eval_expr(receiver, env)?;
        match method {
            "len" if args.is_empty() => match recv {
                Value::Array(elems) => Ok(Value::Int(elems.len() as i128)),
                Value::Map(m) => Ok(Value::Int(m.len() as i128)),
                Value::Str(s) => Ok(Value::Int(s.len() as i128)),
                other => Err(EvalFlow::Err(format!(
                    "value `{}` has no method `len`",
                    other
                ))),
            },
            "is_empty" if args.is_empty() => match recv {
                Value::Array(elems) => Ok(Value::Bool(elems.is_empty())),
                Value::Map(m) => Ok(Value::Bool(m.is_empty())),
                Value::Str(s) => Ok(Value::Bool(s.is_empty())),
                other => Err(EvalFlow::Err(format!(
                    "value `{}` has no method `is_empty`",
                    other
                ))),
            },
            "is_some" if args.is_empty() => Ok(Value::Bool(matches!(recv, Value::OptSome(_)))),
            "is_none" if args.is_empty() => Ok(Value::Bool(matches!(recv, Value::OptNone))),
            "is_ok" if args.is_empty() => Ok(Value::Bool(matches!(recv, Value::ResOk(_)))),
            "is_err" if args.is_empty() => Ok(Value::Bool(matches!(recv, Value::ResErr(_)))),
            "unwrap" if args.is_empty() => match recv {
                Value::OptSome(v) | Value::ResOk(v) => Ok(*v),
                other => Err(EvalFlow::Err(format!("unwrap failed on `{}`", other))),
            },
            "unwrap_err" if args.is_empty() => match recv {
                Value::ResErr(e) => Ok(*e),
                other => Err(EvalFlow::Err(format!("unwrap_err failed on `{}`", other))),
            },
            "contains" if args.len() == 1 => {
                let kv = self.eval_expr(&args[0], env)?;
                let key = match kv {
                    Value::Str(s) => s,
                    other => {
                        return Err(EvalFlow::Err(format!(
                            "expected `str` key in `contains`, found `{}`",
                            other
                        )));
                    }
                };
                match recv {
                    Value::Map(m) => Ok(Value::Bool(m.contains_key(&key))),
                    other => Err(EvalFlow::Err(format!(
                        "value `{}` has no method `contains`",
                        other
                    ))),
                }
            }
            "get" if args.len() == 1 => {
                let arg = self.eval_expr(&args[0], env)?;
                match recv {
                    Value::Array(elems) => {
                        let idx = expect_int(&arg, "`get` index")?;
                        if idx < 0 || (idx as usize) >= elems.len() {
                            return Err(EvalFlow::Err(format!(
                                "arena index out of bounds: {} for length {}",
                                idx,
                                elems.len()
                            )));
                        }
                        Ok(elems[idx as usize].clone())
                    }
                    Value::Map(m) => {
                        let key = match arg {
                            Value::Str(s) => s,
                            other => {
                                return Err(EvalFlow::Err(format!(
                                    "expected `str` key in `get`, found `{}`",
                                    other
                                )));
                            }
                        };
                        match m.get(&key) {
                            Some(v) => Ok(Value::OptSome(Box::new(v.clone()))),
                            None => Ok(Value::OptNone),
                        }
                    }
                    other => Err(EvalFlow::Err(format!(
                        "value `{}` has no method `get`",
                        other
                    ))),
                }
            }
            "as_str" if args.is_empty() => match recv {
                Value::Str(s) => Ok(Value::Str(s)),
                other => Err(EvalFlow::Err(format!(
                    "value `{}` has no method `as_str`",
                    other
                ))),
            },
            "byte_at" if args.len() == 1 => {
                let idx_val = self.eval_expr(&args[0], env)?;
                let idx = expect_int(&idx_val, "`byte_at` index")?;
                match recv {
                    Value::Str(s) => {
                        let bytes = s.as_bytes();
                        if idx < 0 || (idx as usize) >= bytes.len() {
                            return Err(EvalFlow::Err(format!(
                                "byte index out of bounds: {} for length {}",
                                idx,
                                bytes.len()
                            )));
                        }
                        Ok(Value::Int(bytes[idx as usize] as i128))
                    }
                    other => Err(EvalFlow::Err(format!(
                        "value `{}` has no method `byte_at`",
                        other
                    ))),
                }
            }
            _ => Err(EvalFlow::Err(format!(
                "unknown method `{}` on `{}`",
                method, recv
            ))),
        }
    }

    #[inline(never)]
    fn eval_match(
        &self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        env: &mut Env,
    ) -> Result<Value, EvalFlow> {
        let val = self.eval_expr(scrutinee, env)?;
        for arm in arms {
            match &arm.pattern {
                Pattern::Wildcard => {
                    return self.eval_expr(&arm.body, env);
                }
                Pattern::BoolLit(b) => {
                    if matches!(val, Value::Bool(vb) if vb == *b) {
                        return self.eval_expr(&arm.body, env);
                    }
                }
                Pattern::IntLit(n) => {
                    if matches!(val, Value::Int(vi) if vi == *n) {
                        return self.eval_expr(&arm.body, env);
                    }
                }
                Pattern::OptSome(bname) => {
                    if let Value::OptSome(inner) = &val {
                        env.push_scope();
                        env.define(bname.clone(), (**inner).clone());
                        let res = self.eval_expr(&arm.body, env);
                        env.pop_scope();
                        return res;
                    }
                }
                Pattern::OptNone => {
                    if matches!(val, Value::OptNone) {
                        return self.eval_expr(&arm.body, env);
                    }
                }
                Pattern::ResOk(bname) => {
                    if let Value::ResOk(inner) = &val {
                        env.push_scope();
                        env.define(bname.clone(), (**inner).clone());
                        let res = self.eval_expr(&arm.body, env);
                        env.pop_scope();
                        return res;
                    }
                }
                Pattern::ResErr(bname) => {
                    if let Value::ResErr(inner) = &val {
                        env.push_scope();
                        env.define(bname.clone(), (**inner).clone());
                        let res = self.eval_expr(&arm.body, env);
                        env.pop_scope();
                        return res;
                    }
                }
                Pattern::EnumVariant {
                    enum_name,
                    variant,
                    bindings,
                } => {
                    if let Value::Enum {
                        enum_name: ven,
                        variant: vv,
                        fields,
                    } = &val
                    {
                        if ven == enum_name && vv == variant {
                            env.push_scope();
                            for (bname, fv) in bindings.iter().zip(fields.iter()) {
                                env.define(bname.clone(), fv.clone());
                            }
                            let res = self.eval_expr(&arm.body, env);
                            env.pop_scope();
                            return res;
                        }
                    }
                }
            }
        }
        Err(EvalFlow::Err(format!("non-exhaustive match on `{}`", val)))
    }
}

fn expect_int(v: &Value, ctx: &str) -> Result<i128, EvalFlow> {
    match v {
        Value::Int(n) => Ok(*n),
        other => Err(EvalFlow::Err(format!(
            "expected integer in {}, found `{}`",
            ctx, other
        ))),
    }
}

fn expect_bool(v: &Value, ctx: &str) -> Result<bool, EvalFlow> {
    match v {
        Value::Bool(b) => Ok(*b),
        other => Err(EvalFlow::Err(format!(
            "expected bool in {}, found `{}`",
            ctx, other
        ))),
    }
}

pub fn eval_fn(prog: &Program, fn_name: &str, mut args: Vec<Value>) -> Result<Value, String> {
    let interp = Interpreter::new(prog);
    interp.call_fn(fn_name, &mut args)
}

pub fn run_program(prog: &Program) -> Result<Value, String> {
    if !prog.functions.iter().any(|f| f.name == "main") {
        return Err("no `main` function found in program".to_string());
    }
    eval_fn(prog, "main", Vec::new())
}
