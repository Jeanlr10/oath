use crate::ast::*;
use crate::typecheck::CheckedProgram;
use std::collections::HashMap;
use std::fmt::Write;

#[derive(Debug, Clone)]
pub struct MirProgram {
    pub funcs: Vec<MirFn>,
    pub strings: Vec<String>,
    pub struct_layouts: HashMap<String, Vec<String>>,
    pub enum_layouts: HashMap<String, Vec<(String, usize)>>,
}

#[derive(Debug, Clone)]
pub struct MirFn {
    pub name: String,
    pub params: Vec<usize>,
    pub num_locals: usize,
    pub blocks: Vec<MirBlock>,
}

#[derive(Debug, Clone)]
pub struct MirBlock {
    pub id: usize,
    pub insts: Vec<MirInst>,
    pub term: MirTerm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirUnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirBinOp {
    Add,
    Sub,
    Mul,
    SDiv,
    UDiv,
    SMod,
    UMod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    SShr,
    UShr,
    Eq,
    Ne,
    SLt,
    SLe,
    SGt,
    SGe,
    ULt,
    ULe,
    UGt,
    UGe,
    StrEq,
    StrNe,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrintKind {
    Str,
    I64,
    U64,
    Bool,
}

#[derive(Debug, Clone)]
pub enum MirInst {
    ConstInt { dst: usize, val: i64 },
    ConstStr { dst: usize, str_id: usize },
    Copy { dst: usize, src: usize },
    Unary { dst: usize, op: MirUnaryOp, src: usize },
    Binary { dst: usize, op: MirBinOp, lhs: usize, rhs: usize },
    AllocBuf { dst: usize, bytes: usize },
    Load { dst: usize, ptr: usize, offset: i32 },
    Store { ptr: usize, offset: i32, val: usize },
    LoadElem { dst: usize, vec_hdr: usize, idx: usize },
    StoreElem { vec_hdr: usize, idx: usize, val: usize },
    AddrOfLocal { dst: usize, local: usize },
    LoadIndirect { dst: usize, ptr: usize },
    StoreIndirect { ptr: usize, val: usize },
    VecNew { dst: usize },
    VecLen { dst: usize, vec_hdr: usize },
    VecPush { vec_hdr: usize, val: usize },
    VecPop { dst: usize, vec_hdr: usize },
    ArenaAlloc { dst: usize, vec_hdr: usize, val: usize },
    StrNew { dst: usize },
    StrFrom { dst: usize, src: usize },
    StrLen { dst: usize, str_hdr: usize },
    StrByteAt { dst: usize, str_hdr: usize, idx: usize },
    StrPushByte { str_hdr: usize, byte: usize },
    StrPushStr { str_hdr: usize, other: usize },
    MapNew { dst: usize },
    MapLen { dst: usize, map_hdr: usize },
    MapInsert { map_hdr: usize, key: usize, val: usize },
    MapContains { dst: usize, map_hdr: usize, key: usize },
    MapGet { dst: usize, map_hdr: usize, key: usize },
    OptSome { dst: usize, val: usize },
    OptNone { dst: usize },
    ResOk { dst: usize, val: usize },
    ResErr { dst: usize, val: usize },
    TagOf { dst: usize, ptr: usize },
    PayloadOf { dst: usize, ptr: usize },
    Call { dst: Option<usize>, callee: String, args: Vec<usize> },
    Print { fd: i64, kind: PrintKind, val: usize },
    PrintNewline { fd: i64 },
    FsReadToString { dst: usize, path: usize },
    FsWrite { dst: usize, path: usize, content: usize },
    FsWriteExe { dst: usize, path: usize, bytes: usize },
    EnvArgs { dst: usize },
    Exit { code: usize },
}

#[derive(Debug, Clone)]
pub enum MirTerm {
    Goto(usize),
    Branch { cond: usize, then_bb: usize, else_bb: usize },
    Return(Option<usize>),
    Unreachable,
}

fn is_unsigned_type(ty: &Type) -> bool {
    matches!(
        ty.strip_ref(),
        Type::U8 | Type::U32 | Type::U64 | Type::Usize
    )
}

fn is_primitive_type(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Unit
            | Type::Bool
            | Type::U8
            | Type::U32
            | Type::U64
            | Type::I32
            | Type::I64
            | Type::Usize
    )
}

fn is_mut_ref_to_prim(ty: &Type) -> bool {
    match ty {
        Type::MutRef(inner) => is_primitive_type(inner),
        _ => false,
    }
}

pub fn lower_program(prog: &Program, checked: &CheckedProgram) -> MirProgram {
    let mut struct_layouts: HashMap<String, Vec<String>> = HashMap::new();
    for s in &prog.structs {
        struct_layouts.insert(
            s.name.clone(),
            s.fields.iter().map(|f| f.name.clone()).collect(),
        );
    }
    let mut enum_layouts: HashMap<String, Vec<(String, usize)>> = HashMap::new();
    for e in &prog.enums {
        enum_layouts.insert(
            e.name.clone(),
            e.variants
                .iter()
                .map(|v| (v.name.clone(), v.fields.len()))
                .collect(),
        );
    }

    let mut strings = Vec::new();
    let mut str_map = HashMap::new();
    let mut funcs = Vec::new();

    for f in &prog.functions {
        if f.is_spec {
            continue;
        }
        let mut lowerer = FnLowerer {
            checked,
            struct_layouts: &struct_layouts,
            enum_layouts: &enum_layouts,
            strings: &mut strings,
            str_map: &mut str_map,
            blocks: Vec::new(),
            cur_bb: 0,
            num_locals: 0,
            scopes: vec![HashMap::new()],
            var_types: HashMap::new(),
            loop_targets: Vec::new(),
        };
        funcs.push(lowerer.lower_fn(f));
    }

    MirProgram {
        funcs,
        strings,
        struct_layouts,
        enum_layouts,
    }
}

struct FnLowerer<'a> {
    checked: &'a CheckedProgram,
    struct_layouts: &'a HashMap<String, Vec<String>>,
    enum_layouts: &'a HashMap<String, Vec<(String, usize)>>,
    strings: &'a mut Vec<String>,
    str_map: &'a mut HashMap<String, usize>,
    blocks: Vec<MirBlock>,
    cur_bb: usize,
    num_locals: usize,
    scopes: Vec<HashMap<String, usize>>,
    var_types: HashMap<String, Type>,
    loop_targets: Vec<(usize, usize)>, // (continue_bb, break_bb)
}

impl<'a> FnLowerer<'a> {
    fn new_local(&mut self) -> usize {
        let id = self.num_locals;
        self.num_locals += 1;
        id
    }

    fn new_block(&mut self) -> usize {
        let id = self.blocks.len();
        self.blocks.push(MirBlock {
            id,
            insts: Vec::new(),
            term: MirTerm::Unreachable,
        });
        id
    }

    fn emit(&mut self, inst: MirInst) {
        self.blocks[self.cur_bb].insts.push(inst);
    }

    fn terminate(&mut self, term: MirTerm) {
        self.blocks[self.cur_bb].term = term;
    }

    fn is_terminated(&self) -> bool {
        !matches!(self.blocks[self.cur_bb].term, MirTerm::Unreachable)
    }

    fn intern_str(&mut self, s: &str) -> usize {
        if let Some(&id) = self.str_map.get(s) {
            id
        } else {
            let id = self.strings.len();
            self.strings.push(s.to_string());
            self.str_map.insert(s.to_string(), id);
            id
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn define_var(&mut self, name: String, slot: usize, ty: Type) {
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name.clone(), slot);
        }
        self.var_types.insert(name, ty);
    }

    fn lookup_var(&self, name: &str) -> usize {
        for sc in self.scopes.iter().rev() {
            if let Some(&slot) = sc.get(name) {
                return slot;
            }
        }
        0
    }

    fn field_offset(&self, struct_name: &str, field: &str) -> i32 {
        if let Some(fields) = self.struct_layouts.get(struct_name) {
            if let Some(idx) = fields.iter().position(|f| f == field) {
                return (idx * 8) as i32;
            }
        }
        0
    }

    fn variant_index(&self, enum_name: &str, variant: &str) -> usize {
        self.enum_layouts
            .get(enum_name)
            .and_then(|vs| vs.iter().position(|(n, _)| n == variant))
            .unwrap_or(0)
    }

    fn infer_type(&self, expr: &Expr) -> Type {
        match &expr.kind {
            ExprKind::IntLit(_) => Type::I64,
            ExprKind::BoolLit(_) => Type::Bool,
            ExprKind::StrLit(_) => Type::Str,
            ExprKind::UnitLit => Type::Unit,
            ExprKind::Var(v) => self.var_types.get(v).cloned().unwrap_or(Type::I64),
            ExprKind::StringNew | ExprKind::StringFrom(_) => Type::String,
            ExprKind::VecNew => Type::Vec(Box::new(Type::I64)),
            ExprKind::ArenaNew => Type::Arena(Box::new(Type::I64)),
            ExprKind::MapNew => Type::Map(Box::new(Type::I64)),
            ExprKind::OptSome(e) => Type::Option(Box::new(self.infer_type(e))),
            ExprKind::OptNone => Type::Option(Box::new(Type::Unit)),
            ExprKind::ResOk(e) => Type::Result(Box::new(self.infer_type(e)), Box::new(Type::String)),
            ExprKind::ResErr(e) => Type::Result(Box::new(Type::Unit), Box::new(self.infer_type(e))),
            ExprKind::FsReadToString(_) => {
                Type::Result(Box::new(Type::String), Box::new(Type::String))
            }
            ExprKind::FsWrite { .. } => Type::Result(Box::new(Type::Unit), Box::new(Type::String)),
            ExprKind::FsWriteExe { .. } => Type::Result(Box::new(Type::Unit), Box::new(Type::String)),
            ExprKind::EnvArgs => Type::Vec(Box::new(Type::String)),
            ExprKind::ProcessExit(_) => Type::Unit,
            ExprKind::Cast { ty, .. } => ty.clone(),
            ExprKind::StructInit { name, .. } => Type::Struct(name.clone()),
            ExprKind::EnumInit { enum_name, .. } => Type::Enum(enum_name.clone()),
            ExprKind::ArrayLit(elems) => {
                let et = elems.first().map(|e| self.infer_type(e)).unwrap_or(Type::I64);
                Type::Array(Box::new(et), elems.len())
            }
            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Not => Type::Bool,
                UnaryOp::Deref => inner_strip_ref(self.infer_type(inner)),
                UnaryOp::Ref => Type::Ref(Box::new(self.infer_type(inner))),
                UnaryOp::MutRef => Type::MutRef(Box::new(self.infer_type(inner))),
                UnaryOp::Neg => self.infer_type(inner),
            },
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => Type::Bool,
                BinOp::Shl | BinOp::Shr => self.infer_type(lhs),
                _ => {
                    if matches!(lhs.kind, ExprKind::IntLit(_)) {
                        self.infer_type(rhs)
                    } else {
                        self.infer_type(lhs)
                    }
                }
            },
            ExprKind::Field { base, field } => {
                let bty = self.infer_type(base);
                if let Type::Struct(sname) = bty.strip_ref() {
                    if let Some(sdef) = self.checked.structs.get(sname) {
                        if let Some(fd) = sdef.fields.iter().find(|f| &f.name == field) {
                            return fd.ty.clone();
                        }
                    }
                }
                Type::I64
            }
            ExprKind::Index { base, .. } => match self.infer_type(base).strip_ref() {
                Type::Array(t, _) | Type::Slice(t) | Type::Vec(t) => (**t).clone(),
                _ => Type::I64,
            },
            ExprKind::Call { callee, .. } => self
                .checked
                .fn_sigs
                .get(callee)
                .map(|s| s.ret_ty.clone())
                .unwrap_or(Type::Unit),
            ExprKind::MethodCall {
                receiver, method, ..
            } => match method.as_str() {
                "len" | "alloc" => Type::Usize,
                "is_empty" | "is_some" | "is_none" | "is_ok" | "is_err" | "contains" => Type::Bool,
                "byte_at" => Type::U8,
                "as_str" => Type::Str,
                "pop" => match self.infer_type(receiver).strip_ref() {
                    Type::Vec(t) => (**t).clone(),
                    _ => Type::I64,
                },
                "get" => match self.infer_type(receiver).strip_ref() {
                    Type::Arena(t) => (**t).clone(),
                    Type::Map(v) => Type::Option(v.clone()),
                    _ => Type::I64,
                },
                "unwrap" => match self.infer_type(receiver).strip_ref() {
                    Type::Option(t) | Type::Result(t, _) => (**t).clone(),
                    _ => Type::I64,
                },
                "unwrap_err" => match self.infer_type(receiver).strip_ref() {
                    Type::Result(_, e) => (**e).clone(),
                    _ => Type::String,
                },
                _ => Type::Unit,
            },
            ExprKind::If { then_block, .. } => {
                then_block.tail.as_ref().map(|t| self.infer_type(t)).unwrap_or(Type::Unit)
            }
            ExprKind::Match { arms, .. } => {
                arms.first().map(|a| self.infer_type(&a.body)).unwrap_or(Type::Unit)
            }
            ExprKind::Block(b) => b.tail.as_ref().map(|t| self.infer_type(t)).unwrap_or(Type::Unit),
            _ => Type::Unit,
        }
    }

    fn lower_fn(&mut self, f: &FnDef) -> MirFn {
        let entry = self.new_block();
        self.cur_bb = entry;
        let mut params = Vec::new();
        for p in &f.params {
            let slot = self.new_local();
            params.push(slot);
            self.define_var(p.name.clone(), slot, p.ty.clone());
        }
        let ret = self.lower_block(&f.body);
        if !self.is_terminated() {
            if f.ret_ty == Type::Unit {
                self.terminate(MirTerm::Return(None));
            } else {
                self.terminate(MirTerm::Return(Some(ret)));
            }
        }
        MirFn {
            name: f.name.clone(),
            params,
            num_locals: self.num_locals,
            blocks: std::mem::take(&mut self.blocks),
        }
    }

    fn lower_block(&mut self, block: &Block) -> usize {
        self.push_scope();
        for stmt in &block.stmts {
            if self.is_terminated() {
                break;
            }
            self.lower_stmt(stmt);
        }
        let res = if !self.is_terminated() {
            if let Some(tail) = &block.tail {
                self.lower_expr(tail)
            } else {
                let d = self.new_local();
                self.emit(MirInst::ConstInt { dst: d, val: 0 });
                d
            }
        } else {
            let d = self.new_local();
            d
        };
        self.pop_scope();
        res
    }

    fn lower_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let {
                name, ty, init, ..
            } => {
                let inferred = ty.clone().unwrap_or_else(|| self.infer_type(init));
                let val_slot = self.lower_expr(init);
                let slot = self.new_local();
                self.emit(MirInst::Copy {
                    dst: slot,
                    src: val_slot,
                });
                self.define_var(name.clone(), slot, inferred);
            }
            Stmt::Assign { target, value, .. } => {
                let val_slot = self.lower_expr(value);
                match target {
                    AssignTarget::Var(name, _) => {
                        let slot = self.lookup_var(name);
                        let vty = self.var_types.get(name).cloned().unwrap_or(Type::I64);
                        if is_mut_ref_to_prim(&vty) {
                            self.emit(MirInst::StoreIndirect {
                                ptr: slot,
                                val: val_slot,
                            });
                        } else {
                            self.emit(MirInst::Copy {
                                dst: slot,
                                src: val_slot,
                            });
                        }
                    }
                    AssignTarget::Field { base, field, .. } => {
                        let ptr = self.lookup_var(base);
                        let bty = self
                            .var_types
                            .get(base)
                            .map(|t| t.strip_ref().clone())
                            .unwrap_or(Type::Unit);
                        if let Type::Struct(sname) = bty {
                            let off = self.field_offset(&sname, field);
                            self.emit(MirInst::Store {
                                ptr,
                                offset: off,
                                val: val_slot,
                            });
                        }
                    }
                    AssignTarget::Index { base, index, .. } => {
                        let hdr = self.lookup_var(base);
                        let idx = self.lower_expr(index);
                        self.emit(MirInst::StoreElem {
                            vec_hdr: hdr,
                            idx,
                            val: val_slot,
                        });
                    }
                }
            }
            Stmt::While { cond, body, .. } => {
                let cond_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();

                self.terminate(MirTerm::Goto(cond_bb));

                self.cur_bb = cond_bb;
                let cv = self.lower_expr(cond);
                self.terminate(MirTerm::Branch {
                    cond: cv,
                    then_bb: body_bb,
                    else_bb: exit_bb,
                });

                self.loop_targets.push((cond_bb, exit_bb));
                self.cur_bb = body_bb;
                self.lower_block(body);
                if !self.is_terminated() {
                    self.terminate(MirTerm::Goto(cond_bb));
                }
                self.loop_targets.pop();

                self.cur_bb = exit_bb;
            }
            Stmt::Break(_) => {
                if let Some(&(_, exit_bb)) = self.loop_targets.last() {
                    self.terminate(MirTerm::Goto(exit_bb));
                }
            }
            Stmt::Continue(_) => {
                if let Some(&(cond_bb, _)) = self.loop_targets.last() {
                    self.terminate(MirTerm::Goto(cond_bb));
                }
            }
            Stmt::Assert { .. } => {
                // Statically proved at compile time by oathc verifier!
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    let s = self.lower_expr(v);
                    self.terminate(MirTerm::Return(Some(s)));
                } else {
                    self.terminate(MirTerm::Return(None));
                }
            }
            Stmt::Expr { expr, .. } => {
                self.lower_expr(expr);
            }
        }
    }

    fn lower_expr(&mut self, expr: &Expr) -> usize {
        match &expr.kind {
            ExprKind::IntLit(n) => {
                let d = self.new_local();
                self.emit(MirInst::ConstInt {
                    dst: d,
                    val: *n as i64,
                });
                d
            }
            ExprKind::BoolLit(b) => {
                let d = self.new_local();
                self.emit(MirInst::ConstInt {
                    dst: d,
                    val: if *b { 1 } else { 0 },
                });
                d
            }
            ExprKind::UnitLit => {
                let d = self.new_local();
                self.emit(MirInst::ConstInt { dst: d, val: 0 });
                d
            }
            ExprKind::StrLit(s) => {
                let id = self.intern_str(s);
                let d = self.new_local();
                self.emit(MirInst::ConstStr { dst: d, str_id: id });
                d
            }
            ExprKind::Var(name) => self.lookup_var(name),
            ExprKind::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    let s = self.lower_expr(inner);
                    let d = self.new_local();
                    self.emit(MirInst::Unary {
                        dst: d,
                        op: MirUnaryOp::Neg,
                        src: s,
                    });
                    d
                }
                UnaryOp::Not => {
                    let s = self.lower_expr(inner);
                    let d = self.new_local();
                    self.emit(MirInst::Unary {
                        dst: d,
                        op: MirUnaryOp::Not,
                        src: s,
                    });
                    d
                }
                UnaryOp::Ref | UnaryOp::MutRef => {
                    if let ExprKind::Var(name) = &inner.kind {
                        let vty = self.var_types.get(name).cloned().unwrap_or(Type::I64);
                        if matches!(op, UnaryOp::MutRef) && is_primitive_type(&vty) {
                            let local = self.lookup_var(name);
                            let d = self.new_local();
                            self.emit(MirInst::AddrOfLocal { dst: d, local });
                            return d;
                        }
                        return self.lookup_var(name);
                    }
                    self.lower_expr(inner)
                }
                UnaryOp::Deref => {
                    if let ExprKind::Var(name) = &inner.kind {
                        let vty = self.var_types.get(name).cloned().unwrap_or(Type::I64);
                        if is_mut_ref_to_prim(&vty) {
                            let ptr = self.lookup_var(name);
                            let d = self.new_local();
                            self.emit(MirInst::LoadIndirect { dst: d, ptr });
                            return d;
                        }
                    }
                    self.lower_expr(inner)
                }
            },
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::And => {
                    let l = self.lower_expr(lhs);
                    let dst = self.new_local();
                    let rhs_bb = self.new_block();
                    let false_bb = self.new_block();
                    let join_bb = self.new_block();
                    self.terminate(MirTerm::Branch {
                        cond: l,
                        then_bb: rhs_bb,
                        else_bb: false_bb,
                    });
                    self.cur_bb = rhs_bb;
                    let r = self.lower_expr(rhs);
                    self.emit(MirInst::Copy { dst, src: r });
                    self.terminate(MirTerm::Goto(join_bb));
                    self.cur_bb = false_bb;
                    self.emit(MirInst::ConstInt { dst, val: 0 });
                    self.terminate(MirTerm::Goto(join_bb));
                    self.cur_bb = join_bb;
                    dst
                }
                BinOp::Or => {
                    let l = self.lower_expr(lhs);
                    let dst = self.new_local();
                    let true_bb = self.new_block();
                    let rhs_bb = self.new_block();
                    let join_bb = self.new_block();
                    self.terminate(MirTerm::Branch {
                        cond: l,
                        then_bb: true_bb,
                        else_bb: rhs_bb,
                    });
                    self.cur_bb = true_bb;
                    self.emit(MirInst::ConstInt { dst, val: 1 });
                    self.terminate(MirTerm::Goto(join_bb));
                    self.cur_bb = rhs_bb;
                    let r = self.lower_expr(rhs);
                    self.emit(MirInst::Copy { dst, src: r });
                    self.terminate(MirTerm::Goto(join_bb));
                    self.cur_bb = join_bb;
                    dst
                }
                BinOp::Implies => {
                    let l = self.lower_expr(lhs);
                    let dst = self.new_local();
                    let rhs_bb = self.new_block();
                    let true_bb = self.new_block();
                    let join_bb = self.new_block();
                    self.terminate(MirTerm::Branch {
                        cond: l,
                        then_bb: rhs_bb,
                        else_bb: true_bb,
                    });
                    self.cur_bb = rhs_bb;
                    let r = self.lower_expr(rhs);
                    self.emit(MirInst::Copy { dst, src: r });
                    self.terminate(MirTerm::Goto(join_bb));
                    self.cur_bb = true_bb;
                    self.emit(MirInst::ConstInt { dst, val: 1 });
                    self.terminate(MirTerm::Goto(join_bb));
                    self.cur_bb = join_bb;
                    dst
                }
                _ => {
                    let lty = self.infer_type(lhs);
                    let l = self.lower_expr(lhs);
                    let r = self.lower_expr(rhs);
                    let d = self.new_local();
                    let is_str = matches!(lty.strip_ref(), Type::Str | Type::String);
                    let is_enum = matches!(lty.strip_ref(), Type::Enum(_));
                    let (l, r) = if is_enum && matches!(op, BinOp::Eq | BinOp::Ne) {
                        let lt_tag = self.new_local();
                        let rt_tag = self.new_local();
                        self.emit(MirInst::TagOf { dst: lt_tag, ptr: l });
                        self.emit(MirInst::TagOf { dst: rt_tag, ptr: r });
                        (lt_tag, rt_tag)
                    } else {
                        (l, r)
                    };
                    let uns = is_unsigned_type(&lty);
                    let mop = match op {
                        BinOp::Add => MirBinOp::Add,
                        BinOp::Sub => MirBinOp::Sub,
                        BinOp::Mul => MirBinOp::Mul,
                        BinOp::Div => if uns { MirBinOp::UDiv } else { MirBinOp::SDiv },
                        BinOp::Mod => if uns { MirBinOp::UMod } else { MirBinOp::SMod },
                        BinOp::BitAnd => MirBinOp::BitAnd,
                        BinOp::BitOr => MirBinOp::BitOr,
                        BinOp::BitXor => MirBinOp::BitXor,
                        BinOp::Shl => MirBinOp::Shl,
                        BinOp::Shr => if uns { MirBinOp::UShr } else { MirBinOp::SShr },
                        BinOp::Eq => if is_str { MirBinOp::StrEq } else { MirBinOp::Eq },
                        BinOp::Ne => if is_str { MirBinOp::StrNe } else { MirBinOp::Ne },
                        BinOp::Lt => if uns { MirBinOp::ULt } else { MirBinOp::SLt },
                        BinOp::Le => if uns { MirBinOp::ULe } else { MirBinOp::SLe },
                        BinOp::Gt => if uns { MirBinOp::UGt } else { MirBinOp::SGt },
                        BinOp::Ge => if uns { MirBinOp::UGe } else { MirBinOp::SGe },
                        _ => unreachable!(),
                    };
                    self.emit(MirInst::Binary {
                        dst: d,
                        op: mop,
                        lhs: l,
                        rhs: r,
                    });
                    d
                }
            },
            ExprKind::Cast { expr: inner, .. } => self.lower_expr(inner),
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let c = self.lower_expr(cond);
                let dst = self.new_local();
                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate(MirTerm::Branch {
                    cond: c,
                    then_bb,
                    else_bb,
                });

                self.cur_bb = then_bb;
                let tv = self.lower_block(then_block);
                if !self.is_terminated() {
                    self.emit(MirInst::Copy { dst, src: tv });
                    self.terminate(MirTerm::Goto(join_bb));
                }

                self.cur_bb = else_bb;
                if let Some(eb) = else_block {
                    let ev = self.lower_block(eb);
                    if !self.is_terminated() {
                        self.emit(MirInst::Copy { dst, src: ev });
                        self.terminate(MirTerm::Goto(join_bb));
                    }
                } else {
                    self.emit(MirInst::ConstInt { dst, val: 0 });
                    self.terminate(MirTerm::Goto(join_bb));
                }

                self.cur_bb = join_bb;
                dst
            }
            ExprKind::Call { callee, args } => {
                if callee == "println" || callee == "eprintln" {
                    let fd = if callee == "println" { 1 } else { 2 };
                    for a in args {
                        let aty = self.infer_type(a);
                        let av = self.lower_expr(a);
                        let kind = match aty.strip_ref() {
                            Type::Str | Type::String => PrintKind::Str,
                            Type::Bool => PrintKind::Bool,
                            Type::U8 | Type::U32 | Type::U64 | Type::Usize => PrintKind::U64,
                            _ => PrintKind::I64,
                        };
                        self.emit(MirInst::Print { fd, kind, val: av });
                        self.emit(MirInst::PrintNewline { fd });
                    }
                    if args.is_empty() {
                        self.emit(MirInst::PrintNewline { fd });
                    }
                    let d = self.new_local();
                    self.emit(MirInst::ConstInt { dst: d, val: 0 });
                    return d;
                }
                if callee == "panic" {
                    for a in args {
                        let av = self.lower_expr(a);
                        self.emit(MirInst::Print {
                            fd: 2,
                            kind: PrintKind::Str,
                            val: av,
                        });
                        self.emit(MirInst::PrintNewline { fd: 2 });
                    }
                    let c = self.new_local();
                    self.emit(MirInst::ConstInt { dst: c, val: 101 });
                    self.emit(MirInst::Exit { code: c });
                    self.terminate(MirTerm::Unreachable);
                    return c;
                }
                let mut arg_slots = Vec::with_capacity(args.len());
                for a in args {
                    arg_slots.push(self.lower_expr(a));
                }
                let dst = self.new_local();
                self.emit(MirInst::Call {
                    dst: Some(dst),
                    callee: callee.clone(),
                    args: arg_slots,
                });
                dst
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                let rty = self.infer_type(receiver);
                let recv = self.lower_expr(receiver);
                match method.as_str() {
                    "len" => {
                        let d = self.new_local();
                        match rty.strip_ref() {
                            Type::Str | Type::String => {
                                self.emit(MirInst::StrLen { dst: d, str_hdr: recv });
                            }
                            Type::Map(_) => {
                                self.emit(MirInst::MapLen { dst: d, map_hdr: recv });
                            }
                            _ => {
                                self.emit(MirInst::VecLen { dst: d, vec_hdr: recv });
                            }
                        }
                        d
                    }
                    "is_empty" => {
                        let l = self.new_local();
                        match rty.strip_ref() {
                            Type::Str | Type::String => {
                                self.emit(MirInst::StrLen { dst: l, str_hdr: recv });
                            }
                            Type::Map(_) => {
                                self.emit(MirInst::MapLen { dst: l, map_hdr: recv });
                            }
                            _ => {
                                self.emit(MirInst::VecLen { dst: l, vec_hdr: recv });
                            }
                        }
                        let z = self.new_local();
                        self.emit(MirInst::ConstInt { dst: z, val: 0 });
                        let d = self.new_local();
                        self.emit(MirInst::Binary {
                            dst: d,
                            op: MirBinOp::Eq,
                            lhs: l,
                            rhs: z,
                        });
                        d
                    }
                    "push" => {
                        let v = self.lower_expr(&args[0]);
                        self.emit(MirInst::VecPush { vec_hdr: recv, val: v });
                        let d = self.new_local();
                        self.emit(MirInst::ConstInt { dst: d, val: 0 });
                        d
                    }
                    "pop" => {
                        let d = self.new_local();
                        self.emit(MirInst::VecPop { dst: d, vec_hdr: recv });
                        d
                    }
                    "alloc" => {
                        let v = self.lower_expr(&args[0]);
                        let d = self.new_local();
                        self.emit(MirInst::ArenaAlloc {
                            dst: d,
                            vec_hdr: recv,
                            val: v,
                        });
                        d
                    }
                    "get" => {
                        let a = self.lower_expr(&args[0]);
                        let d = self.new_local();
                        if matches!(rty.strip_ref(), Type::Map(_)) {
                            self.emit(MirInst::MapGet {
                                dst: d,
                                map_hdr: recv,
                                key: a,
                            });
                        } else {
                            self.emit(MirInst::LoadElem {
                                dst: d,
                                vec_hdr: recv,
                                idx: a,
                            });
                        }
                        d
                    }
                    "insert" => {
                        let k = self.lower_expr(&args[0]);
                        let v = self.lower_expr(&args[1]);
                        self.emit(MirInst::MapInsert {
                            map_hdr: recv,
                            key: k,
                            val: v,
                        });
                        let d = self.new_local();
                        self.emit(MirInst::ConstInt { dst: d, val: 0 });
                        d
                    }
                    "contains" => {
                        let k = self.lower_expr(&args[0]);
                        let d = self.new_local();
                        self.emit(MirInst::MapContains {
                            dst: d,
                            map_hdr: recv,
                            key: k,
                        });
                        d
                    }
                    "byte_at" => {
                        let idx = self.lower_expr(&args[0]);
                        let d = self.new_local();
                        self.emit(MirInst::StrByteAt {
                            dst: d,
                            str_hdr: recv,
                            idx,
                        });
                        d
                    }
                    "as_str" => recv,
                    "push_byte" => {
                        let b = self.lower_expr(&args[0]);
                        self.emit(MirInst::StrPushByte {
                            str_hdr: recv,
                            byte: b,
                        });
                        let d = self.new_local();
                        self.emit(MirInst::ConstInt { dst: d, val: 0 });
                        d
                    }
                    "push_str" => {
                        let o = self.lower_expr(&args[0]);
                        self.emit(MirInst::StrPushStr {
                            str_hdr: recv,
                            other: o,
                        });
                        let d = self.new_local();
                        self.emit(MirInst::ConstInt { dst: d, val: 0 });
                        d
                    }
                    "is_some" | "is_ok" => {
                        let d = self.new_local();
                        self.emit(MirInst::TagOf { dst: d, ptr: recv });
                        d
                    }
                    "is_none" | "is_err" => {
                        let t = self.new_local();
                        self.emit(MirInst::TagOf { dst: t, ptr: recv });
                        let d = self.new_local();
                        self.emit(MirInst::Unary {
                            dst: d,
                            op: MirUnaryOp::Not,
                            src: t,
                        });
                        d
                    }
                    "unwrap" | "unwrap_err" => {
                        let d = self.new_local();
                        self.emit(MirInst::PayloadOf { dst: d, ptr: recv });
                        d
                    }
                    _ => {
                        let d = self.new_local();
                        self.emit(MirInst::ConstInt { dst: d, val: 0 });
                        d
                    }
                }
            }
            ExprKind::Field { base, field } => {
                let bty = self.infer_type(base);
                let ptr = self.lower_expr(base);
                let d = self.new_local();
                if let Type::Struct(sname) = bty.strip_ref() {
                    let off = self.field_offset(sname, field);
                    self.emit(MirInst::Load {
                        dst: d,
                        ptr,
                        offset: off,
                    });
                }
                d
            }
            ExprKind::Index { base, index } => {
                let hdr = self.lower_expr(base);
                let idx = self.lower_expr(index);
                let d = self.new_local();
                self.emit(MirInst::LoadElem {
                    dst: d,
                    vec_hdr: hdr,
                    idx,
                });
                d
            }
            ExprKind::StructInit { name, fields } => {
                let nfields = self.struct_layouts.get(name).map(|v| v.len()).unwrap_or(fields.len());
                let ptr = self.new_local();
                self.emit(MirInst::AllocBuf {
                    dst: ptr,
                    bytes: nfields.max(1) * 8,
                });
                for (fname, fexpr) in fields {
                    let fv = self.lower_expr(fexpr);
                    let off = self.field_offset(name, fname);
                    self.emit(MirInst::Store {
                        ptr,
                        offset: off,
                        val: fv,
                    });
                }
                ptr
            }
            ExprKind::ArrayLit(elems) => {
                let hdr = self.new_local();
                self.emit(MirInst::VecNew { dst: hdr });
                for e in elems {
                    let ev = self.lower_expr(e);
                    self.emit(MirInst::VecPush { vec_hdr: hdr, val: ev });
                }
                hdr
            }
            ExprKind::VecNew | ExprKind::ArenaNew => {
                let d = self.new_local();
                self.emit(MirInst::VecNew { dst: d });
                d
            }
            ExprKind::MapNew => {
                let d = self.new_local();
                self.emit(MirInst::MapNew { dst: d });
                d
            }
            ExprKind::StringNew => {
                let d = self.new_local();
                self.emit(MirInst::StrNew { dst: d });
                d
            }
            ExprKind::StringFrom(inner) => {
                let s = self.lower_expr(inner);
                let d = self.new_local();
                self.emit(MirInst::StrFrom { dst: d, src: s });
                d
            }
            ExprKind::OptSome(inner) => {
                let v = self.lower_expr(inner);
                let d = self.new_local();
                self.emit(MirInst::OptSome { dst: d, val: v });
                d
            }
            ExprKind::OptNone => {
                let d = self.new_local();
                self.emit(MirInst::OptNone { dst: d });
                d
            }
            ExprKind::ResOk(inner) => {
                let v = self.lower_expr(inner);
                let d = self.new_local();
                self.emit(MirInst::ResOk { dst: d, val: v });
                d
            }
            ExprKind::ResErr(inner) => {
                let v = self.lower_expr(inner);
                let d = self.new_local();
                self.emit(MirInst::ResErr { dst: d, val: v });
                d
            }
            ExprKind::FsReadToString(path) => {
                let p = self.lower_expr(path);
                let d = self.new_local();
                self.emit(MirInst::FsReadToString { dst: d, path: p });
                d
            }
            ExprKind::FsWrite { path, content } => {
                let p = self.lower_expr(path);
                let c = self.lower_expr(content);
                let d = self.new_local();
                self.emit(MirInst::FsWrite {
                    dst: d,
                    path: p,
                    content: c,
                });
                d
            }
            ExprKind::FsWriteExe { path, bytes } => {
                let p = self.lower_expr(path);
                let b = self.lower_expr(bytes);
                let d = self.new_local();
                self.emit(MirInst::FsWriteExe {
                    dst: d,
                    path: p,
                    bytes: b,
                });
                d
            }
            ExprKind::EnvArgs => {
                let d = self.new_local();
                self.emit(MirInst::EnvArgs { dst: d });
                d
            }
            ExprKind::ProcessExit(code) => {
                let c = self.lower_expr(code);
                self.emit(MirInst::Exit { code: c });
                self.terminate(MirTerm::Unreachable);
                c
            }
            ExprKind::EnumInit {
                enum_name,
                variant,
                args,
            } => {
                let ptr = self.new_local();
                self.emit(MirInst::AllocBuf {
                    dst: ptr,
                    bytes: (1 + args.len()) * 8,
                });
                let tag_val = self.variant_index(enum_name, variant) as i64;
                let tag_slot = self.new_local();
                self.emit(MirInst::ConstInt {
                    dst: tag_slot,
                    val: tag_val,
                });
                self.emit(MirInst::Store {
                    ptr,
                    offset: 0,
                    val: tag_slot,
                });
                for (i, a) in args.iter().enumerate() {
                    let av = self.lower_expr(a);
                    self.emit(MirInst::Store {
                        ptr,
                        offset: ((i + 1) * 8) as i32,
                        val: av,
                    });
                }
                ptr
            }
            ExprKind::Match { scrutinee, arms } => {
                let sty = self.infer_type(scrutinee);
                let sv = self.lower_expr(scrutinee);
                let dst = self.new_local();
                let join_bb = self.new_block();

                for (i, arm) in arms.iter().enumerate() {
                    let is_last = i + 1 == arms.len();
                    match &arm.pattern {
                        Pattern::Wildcard => {
                            let val = self.lower_expr(&arm.body);
                            if !self.is_terminated() {
                                self.emit(MirInst::Copy { dst, src: val });
                                self.terminate(MirTerm::Goto(join_bb));
                            }
                            break;
                        }
                        _ => {
                            let cond = self.lower_pattern_cond(&arm.pattern, sv, &sty);
                            let arm_bb = self.new_block();
                            let next_bb = if is_last { join_bb } else { self.new_block() };
                            self.terminate(MirTerm::Branch {
                                cond,
                                then_bb: arm_bb,
                                else_bb: next_bb,
                            });
                            self.cur_bb = arm_bb;
                            self.push_scope();
                            self.bind_pattern_vars(&arm.pattern, sv, &sty);
                            let val = self.lower_expr(&arm.body);
                            self.pop_scope();
                            if !self.is_terminated() {
                                self.emit(MirInst::Copy { dst, src: val });
                                self.terminate(MirTerm::Goto(join_bb));
                            }
                            self.cur_bb = next_bb;
                        }
                    }
                }
                if self.cur_bb != join_bb && !self.is_terminated() {
                    self.terminate(MirTerm::Goto(join_bb));
                }
                self.cur_bb = join_bb;
                dst
            }
            ExprKind::Block(b) => self.lower_block(b),
            ExprKind::Result | ExprKind::Old(_) | ExprKind::Forall { .. } => {
                let d = self.new_local();
                self.emit(MirInst::ConstInt { dst: d, val: 0 });
                d
            }
        }
    }

    fn lower_pattern_cond(&mut self, pat: &Pattern, sv: usize, _sty: &Type) -> usize {
        match pat {
            Pattern::Wildcard => {
                let d = self.new_local();
                self.emit(MirInst::ConstInt { dst: d, val: 1 });
                d
            }
            Pattern::BoolLit(b) => {
                let c = self.new_local();
                self.emit(MirInst::ConstInt {
                    dst: c,
                    val: if *b { 1 } else { 0 },
                });
                let d = self.new_local();
                self.emit(MirInst::Binary {
                    dst: d,
                    op: MirBinOp::Eq,
                    lhs: sv,
                    rhs: c,
                });
                d
            }
            Pattern::IntLit(n) => {
                let c = self.new_local();
                self.emit(MirInst::ConstInt {
                    dst: c,
                    val: *n as i64,
                });
                let d = self.new_local();
                self.emit(MirInst::Binary {
                    dst: d,
                    op: MirBinOp::Eq,
                    lhs: sv,
                    rhs: c,
                });
                d
            }
            Pattern::OptSome(_) | Pattern::ResOk(_) => {
                let t = self.new_local();
                self.emit(MirInst::TagOf { dst: t, ptr: sv });
                t
            }
            Pattern::OptNone | Pattern::ResErr(_) => {
                let t = self.new_local();
                self.emit(MirInst::TagOf { dst: t, ptr: sv });
                let d = self.new_local();
                self.emit(MirInst::Unary {
                    dst: d,
                    op: MirUnaryOp::Not,
                    src: t,
                });
                d
            }
            Pattern::EnumVariant {
                enum_name, variant, ..
            } => {
                let t = self.new_local();
                self.emit(MirInst::Load {
                    dst: t,
                    ptr: sv,
                    offset: 0,
                });
                let expected = self.new_local();
                self.emit(MirInst::ConstInt {
                    dst: expected,
                    val: self.variant_index(enum_name, variant) as i64,
                });
                let d = self.new_local();
                self.emit(MirInst::Binary {
                    dst: d,
                    op: MirBinOp::Eq,
                    lhs: t,
                    rhs: expected,
                });
                d
            }
        }
    }

    fn bind_pattern_vars(&mut self, pat: &Pattern, sv: usize, sty: &Type) {
        match pat {
            Pattern::OptSome(b) => {
                let slot = self.new_local();
                self.emit(MirInst::PayloadOf { dst: slot, ptr: sv });
                let ty = match sty.strip_ref() {
                    Type::Option(i) => (**i).clone(),
                    _ => Type::I64,
                };
                self.define_var(b.clone(), slot, ty);
            }
            Pattern::ResOk(b) => {
                let slot = self.new_local();
                self.emit(MirInst::PayloadOf { dst: slot, ptr: sv });
                let ty = match sty.strip_ref() {
                    Type::Result(ok_t, _) => (**ok_t).clone(),
                    _ => Type::I64,
                };
                self.define_var(b.clone(), slot, ty);
            }
            Pattern::ResErr(b) => {
                let slot = self.new_local();
                self.emit(MirInst::PayloadOf { dst: slot, ptr: sv });
                let ty = match sty.strip_ref() {
                    Type::Result(_, err_t) => (**err_t).clone(),
                    _ => Type::String,
                };
                self.define_var(b.clone(), slot, ty);
            }
            Pattern::EnumVariant {
                enum_name,
                variant,
                bindings,
            } => {
                let field_tys = self
                    .checked
                    .enums
                    .get(enum_name)
                    .and_then(|e| e.variants.iter().find(|v| &v.name == variant))
                    .map(|v| v.fields.clone())
                    .unwrap_or_default();
                for (i, b) in bindings.iter().enumerate() {
                    let slot = self.new_local();
                    self.emit(MirInst::Load {
                        dst: slot,
                        ptr: sv,
                        offset: ((i + 1) * 8) as i32,
                    });
                    let ty = field_tys.get(i).cloned().unwrap_or(Type::I64);
                    self.define_var(b.clone(), slot, ty);
                }
            }
            _ => {}
        }
    }
}

fn inner_strip_ref(t: Type) -> Type {
    match t {
        Type::Ref(i) | Type::MutRef(i) => *i,
        other => other,
    }
}

pub fn format_mir(mir: &MirProgram) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "; Oath MIR ({} function(s), {} string literal(s))", mir.funcs.len(), mir.strings.len());
    for (i, s) in mir.strings.iter().enumerate() {
        let _ = writeln!(out, ";   str#{} = {:?}", i, s);
    }
    for f in &mir.funcs {
        let params: Vec<String> = f.params.iter().map(|p| format!("%{}", p)).collect();
        let _ = writeln!(out, "\nfn {}({}) [locals: {}] {{", f.name, params.join(", "), f.num_locals);
        for bb in &f.blocks {
            let _ = writeln!(out, "  bb{}:", bb.id);
            for inst in &bb.insts {
                let _ = writeln!(out, "    {:?}", inst);
            }
            let _ = writeln!(out, "    -> {:?}", bb.term);
        }
        out.push_str("}\n");
    }
    out
}
