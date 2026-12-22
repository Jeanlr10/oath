use crate::span::Span;
use std::fmt;

#[derive(Debug, Clone)]
pub struct Program {
    pub mods: Vec<(String, Span)>,
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    pub functions: Vec<FnDef>,
}

#[derive(Debug, Clone)]
pub struct EnumDef {
    pub name: String,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumVariant {
    pub name: String,
    pub fields: Vec<Type>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<FieldDef>,
    pub invariants: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FieldDef {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FnDef {
    pub is_spec: bool,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Type,
    pub does: Vec<(Effect, Span)>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Effect {
    IoStdout,
    IoStderr,
    IoStdin,
    IoFs,
    Alloc,
    Env,
    Exit,
    Diverge,
    Panic,
}

impl Effect {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "io::stdout" => Some(Effect::IoStdout),
            "io::stderr" => Some(Effect::IoStderr),
            "io::stdin" => Some(Effect::IoStdin),
            "io::fs" => Some(Effect::IoFs),
            "alloc" => Some(Effect::Alloc),
            "env" => Some(Effect::Env),
            "exit" => Some(Effect::Exit),
            "diverge" => Some(Effect::Diverge),
            "panic" => Some(Effect::Panic),
            _ => None,
        }
    }
}

impl fmt::Display for Effect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Effect::IoStdout => write!(f, "io::stdout"),
            Effect::IoStderr => write!(f, "io::stderr"),
            Effect::IoStdin => write!(f, "io::stdin"),
            Effect::IoFs => write!(f, "io::fs"),
            Effect::Alloc => write!(f, "alloc"),
            Effect::Env => write!(f, "env"),
            Effect::Exit => write!(f, "exit"),
            Effect::Diverge => write!(f, "diverge"),
            Effect::Panic => write!(f, "panic"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    Unit,
    Bool,
    U8,
    U32,
    U64,
    I32,
    I64,
    Usize,
    Str,
    String,
    Ref(Box<Type>),
    MutRef(Box<Type>),
    Slice(Box<Type>),
    Array(Box<Type>, usize),
    Vec(Box<Type>),
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
    Arena(Box<Type>),
    Map(Box<Type>),
    Struct(String),
    Enum(String),
}

impl Type {
    pub fn is_int(&self) -> bool {
        matches!(
            self,
            Type::U8 | Type::U32 | Type::U64 | Type::I32 | Type::I64 | Type::Usize
        )
    }

    pub fn int_bounds(&self) -> Option<(i128, i128)> {
        match self {
            Type::U8 => Some((0, u8::MAX as i128)),
            Type::U32 => Some((0, u32::MAX as i128)),
            Type::U64 => Some((0, u64::MAX as i128)),
            Type::Usize => Some((0, u64::MAX as i128)),
            Type::I32 => Some((i32::MIN as i128, i32::MAX as i128)),
            Type::I64 => Some((i64::MIN as i128, i64::MAX as i128)),
            _ => None,
        }
    }

    pub fn bit_width(&self) -> Option<u32> {
        match self {
            Type::U8 => Some(8),
            Type::U32 | Type::I32 => Some(32),
            Type::U64 | Type::I64 | Type::Usize => Some(64),
            _ => None,
        }
    }

    pub fn is_copy(&self) -> bool {
        match self {
            Type::Unit
            | Type::Bool
            | Type::U8
            | Type::U32
            | Type::U64
            | Type::I32
            | Type::I64
            | Type::Usize
            | Type::Str
            | Type::Ref(_)
            | Type::Slice(_) => true,
            Type::MutRef(_) => false,
            Type::Array(inner, _) => inner.is_copy(),
            Type::Vec(_)
            | Type::Option(_)
            | Type::Result(_, _)
            | Type::Arena(_)
            | Type::Map(_)
            | Type::String
            | Type::Enum(_)
            | Type::Struct(_) => false,
        }
    }

    pub fn strip_ref(&self) -> &Type {
        match self {
            Type::Ref(inner) | Type::MutRef(inner) => inner,
            other => other,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Unit => write!(f, "()"),
            Type::Bool => write!(f, "bool"),
            Type::U8 => write!(f, "u8"),
            Type::U32 => write!(f, "u32"),
            Type::U64 => write!(f, "u64"),
            Type::I32 => write!(f, "i32"),
            Type::I64 => write!(f, "i64"),
            Type::Usize => write!(f, "usize"),
            Type::Str => write!(f, "str"),
            Type::String => write!(f, "String"),
            Type::Ref(t) => write!(f, "&{}", t),
            Type::MutRef(t) => write!(f, "&mut {}", t),
            Type::Slice(t) => write!(f, "&[{}]", t),
            Type::Array(t, n) => write!(f, "[{}; {}]", t, n),
            Type::Vec(t) => write!(f, "Vec<{}>", t),
            Type::Option(t) => write!(f, "Option<{}>", t),
            Type::Result(t, e) => write!(f, "Result<{}, {}>", t, e),
            Type::Arena(t) => write!(f, "Arena<{}>", t),
            Type::Map(v) => write!(f, "Map<{}>", v),
            Type::Struct(s) => write!(f, "{}", s),
            Type::Enum(e) => write!(f, "{}", e),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let {
        name: String,
        mutable: bool,
        ty: Option<Type>,
        init: Expr,
        span: Span,
    },
    Assign {
        target: AssignTarget,
        value: Expr,
        span: Span,
    },
    While {
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Block,
        span: Span,
    },
    Assert {
        expr: Expr,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Break(Span),
    Continue(Span),
    Expr {
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub enum AssignTarget {
    Var(String, Span),
    Field {
        base: String,
        field: String,
        span: Span,
    },
    Index {
        base: String,
        index: Expr,
        span: Span,
    },
}

impl AssignTarget {
    pub fn root_var(&self) -> &str {
        match self {
            AssignTarget::Var(n, _) => n,
            AssignTarget::Field { base, .. } => base,
            AssignTarget::Index { base, .. } => base,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            AssignTarget::Var(_, s)
            | AssignTarget::Field { span: s, .. }
            | AssignTarget::Index { span: s, .. } => *s,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    IntLit(i128),
    BoolLit(bool),
    StrLit(String),
    UnitLit,
    Var(String),
    Result,
    Old(Box<Expr>),
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_block: Block,
        else_block: Option<Block>,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
    },
    Field {
        base: Box<Expr>,
        field: String,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    StructInit {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    ArrayLit(Vec<Expr>),
    VecNew,
    StringNew,
    StringFrom(Box<Expr>),
    OptSome(Box<Expr>),
    OptNone,
    ResOk(Box<Expr>),
    ResErr(Box<Expr>),
    ArenaNew,
    MapNew,
    FsReadToString(Box<Expr>),
    FsWrite {
        path: Box<Expr>,
        content: Box<Expr>,
    },
    FsWriteExe {
        path: Box<Expr>,
        bytes: Box<Expr>,
    },
    EnvArgs,
    ProcessExit(Box<Expr>),
    Cast {
        expr: Box<Expr>,
        ty: Type,
    },
    EnumInit {
        enum_name: String,
        variant: String,
        args: Vec<Expr>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Forall {
        var: String,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
    Block(Block),
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Wildcard,
    IntLit(i128),
    BoolLit(bool),
    OptSome(String),
    OptNone,
    ResOk(String),
    ResErr(String),
    EnumVariant {
        enum_name: String,
        variant: String,
        bindings: Vec<String>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    Ref,
    MutRef,
    Deref,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BinOp::Add => write!(f, "+"),
            BinOp::Sub => write!(f, "-"),
            BinOp::Mul => write!(f, "*"),
            BinOp::Div => write!(f, "/"),
            BinOp::Mod => write!(f, "%"),
            BinOp::BitAnd => write!(f, "&"),
            BinOp::BitOr => write!(f, "|"),
            BinOp::BitXor => write!(f, "^"),
            BinOp::Shl => write!(f, "<<"),
            BinOp::Shr => write!(f, ">>"),
            BinOp::Eq => write!(f, "=="),
            BinOp::Ne => write!(f, "!="),
            BinOp::Lt => write!(f, "<"),
            BinOp::Le => write!(f, "<="),
            BinOp::Gt => write!(f, ">"),
            BinOp::Ge => write!(f, ">="),
            BinOp::And => write!(f, "&&"),
            BinOp::Or => write!(f, "||"),
            BinOp::Implies => write!(f, "==>"),
        }
    }
}
