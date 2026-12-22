use crate::ast::*;
use crate::lexer::{Lexer, Token, TokenKind};
use crate::span::{DiagKind, Diagnostic, Span};
use std::collections::HashSet;

pub fn parse_program(src: &str) -> Result<Program, Diagnostic> {
    let mut lexer = Lexer::new(src);
    let tokens = lexer.tokenize()?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        allow_struct_lit: true,
    };
    let mut prog = parser.parse_program()?;
    resolve_enum_types(&mut prog);
    Ok(prog)
}

pub fn resolve_enum_types(prog: &mut Program) {
    let enum_names: HashSet<String> = prog.enums.iter().map(|e| e.name.clone()).collect();
    if enum_names.is_empty() {
        return;
    }
    for s in &mut prog.structs {
        for f in &mut s.fields {
            rewrite_type(&mut f.ty, &enum_names);
        }
        for inv in &mut s.invariants {
            rewrite_expr(inv, &enum_names);
        }
    }
    for e in &mut prog.enums {
        for v in &mut e.variants {
            for ft in &mut v.fields {
                rewrite_type(ft, &enum_names);
            }
        }
    }
    for f in &mut prog.functions {
        for p in &mut f.params {
            rewrite_type(&mut p.ty, &enum_names);
        }
        rewrite_type(&mut f.ret_ty, &enum_names);
        for req in &mut f.requires {
            rewrite_expr(req, &enum_names);
        }
        for ens in &mut f.ensures {
            rewrite_expr(ens, &enum_names);
        }
        if let Some(dec) = &mut f.decreases {
            rewrite_expr(dec, &enum_names);
        }
        rewrite_block(&mut f.body, &enum_names);
    }
}

fn rewrite_type(ty: &mut Type, enums: &HashSet<String>) {
    match ty {
        Type::Struct(name) => {
            if enums.contains(name) {
                *ty = Type::Enum(name.clone());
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
            rewrite_type(t, enums);
        }
        Type::Result(t, e) => {
            rewrite_type(t, enums);
            rewrite_type(e, enums);
        }
        _ => {}
    }
}

fn rewrite_block(block: &mut Block, enums: &HashSet<String>) {
    for stmt in &mut block.stmts {
        match stmt {
            Stmt::Let { ty, init, .. } => {
                if let Some(t) = ty {
                    rewrite_type(t, enums);
                }
                rewrite_expr(init, enums);
            }
            Stmt::Assign { target, value, .. } => {
                if let AssignTarget::Index { index, .. } = target {
                    rewrite_expr(index, enums);
                }
                rewrite_expr(value, enums);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
                ..
            } => {
                rewrite_expr(cond, enums);
                for inv in invariants {
                    rewrite_expr(inv, enums);
                }
                if let Some(d) = decreases {
                    rewrite_expr(d, enums);
                }
                rewrite_block(body, enums);
            }
            Stmt::Assert { expr, .. } => rewrite_expr(expr, enums),
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    rewrite_expr(v, enums);
                }
            }
            Stmt::Expr { expr, .. } => rewrite_expr(expr, enums),
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
    if let Some(t) = &mut block.tail {
        rewrite_expr(t, enums);
    }
}

fn rewrite_expr(expr: &mut Expr, enums: &HashSet<String>) {
    match &mut expr.kind {
        ExprKind::Old(inner)
        | ExprKind::StringFrom(inner)
        | ExprKind::OptSome(inner)
        | ExprKind::ResOk(inner)
        | ExprKind::ResErr(inner)
        | ExprKind::FsReadToString(inner)
        | ExprKind::ProcessExit(inner)
        | ExprKind::Unary { expr: inner, .. } => {
            rewrite_expr(inner, enums);
        }
        ExprKind::FsWrite { path, content } => {
            rewrite_expr(path, enums);
            rewrite_expr(content, enums);
        }
        ExprKind::FsWriteExe { path, bytes } => {
            rewrite_expr(path, enums);
            rewrite_expr(bytes, enums);
        }
        ExprKind::Cast { expr: inner, ty } => {
            rewrite_expr(inner, enums);
            rewrite_type(ty, enums);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            rewrite_expr(lhs, enums);
            rewrite_expr(rhs, enums);
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            rewrite_expr(cond, enums);
            rewrite_block(then_block, enums);
            if let Some(eb) = else_block {
                rewrite_block(eb, enums);
            }
        }
        ExprKind::Call { args, .. } | ExprKind::EnumInit { args, .. } => {
            for a in args {
                rewrite_expr(a, enums);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            rewrite_expr(receiver, enums);
            for a in args {
                rewrite_expr(a, enums);
            }
        }
        ExprKind::Field { base, .. } => rewrite_expr(base, enums),
        ExprKind::Index { base, index } => {
            rewrite_expr(base, enums);
            rewrite_expr(index, enums);
        }
        ExprKind::StructInit { fields, .. } => {
            for (_, v) in fields {
                rewrite_expr(v, enums);
            }
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                rewrite_expr(e, enums);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            rewrite_expr(scrutinee, enums);
            for arm in arms {
                rewrite_expr(&mut arm.body, enums);
            }
        }
        ExprKind::Forall { lo, hi, body, .. } => {
            rewrite_expr(lo, enums);
            rewrite_expr(hi, enums);
            rewrite_expr(body, enums);
        }
        ExprKind::Block(b) => rewrite_block(b, enums),
        _ => {}
    }
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    allow_struct_lit: bool,
}

impl Parser {
    fn cur(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek(&self, offset: usize) -> &Token {
        &self.tokens[(self.pos + offset).min(self.tokens.len() - 1)]
    }

    fn bump(&mut self) -> Token {
        let tok = self.cur().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn check(&self, kind: &TokenKind) -> bool {
        std::mem::discriminant(&self.cur().kind) == std::mem::discriminant(kind)
    }

    fn expect(&mut self, kind: &TokenKind, msg: &str) -> Result<Token, Diagnostic> {
        if self.check(kind) {
            Ok(self.bump())
        } else {
            Err(Diagnostic::new(
                DiagKind::ParseError,
                self.cur().span,
                format!("expected {}, found {:?}", msg, self.cur().kind),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::Ident(s) => {
                let sp = self.bump().span;
                Ok((s, sp))
            }
            _ => Err(Diagnostic::new(
                DiagKind::ParseError,
                self.cur().span,
                format!("expected identifier, found {:?}", self.cur().kind),
            )),
        }
    }

    fn parse_program(&mut self) -> Result<Program, Diagnostic> {
        let mut mods = Vec::new();
        let mut structs = Vec::new();
        let mut enums = Vec::new();
        let mut functions = Vec::new();
        while !matches!(self.cur().kind, TokenKind::Eof) {
            match self.cur().kind {
                TokenKind::Mod => {
                    let start = self.bump().span;
                    let (name, _) = self.expect_ident()?;
                    let end = self.expect(&TokenKind::Semi, "`;`")?.span;
                    mods.push((name, start.merge(end)));
                }
                TokenKind::Struct => structs.push(self.parse_struct()?),
                TokenKind::Enum => enums.push(self.parse_enum()?),
                TokenKind::Spec => {
                    self.bump();
                    functions.push(self.parse_fn(true)?);
                }
                TokenKind::Fn => functions.push(self.parse_fn(false)?),
                _ => {
                    return Err(Diagnostic::new(
                        DiagKind::ParseError,
                        self.cur().span,
                        format!(
                            "expected `mod`, `struct`, `enum`, or `fn`, found {:?}",
                            self.cur().kind
                        ),
                    ));
                }
            }
        }
        Ok(Program {
            mods,
            structs,
            enums,
            functions,
        })
    }

    fn parse_enum(&mut self) -> Result<EnumDef, Diagnostic> {
        let start = self.expect(&TokenKind::Enum, "`enum`")?.span;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut variants = Vec::new();
        while !matches!(self.cur().kind, TokenKind::RBrace | TokenKind::Eof) {
            let (vname, vstart) = self.expect_ident()?;
            let mut fields = Vec::new();
            let mut vend = vstart;
            if matches!(self.cur().kind, TokenKind::LParen) {
                self.bump();
                while !matches!(self.cur().kind, TokenKind::RParen | TokenKind::Eof) {
                    fields.push(self.parse_type()?);
                    if matches!(self.cur().kind, TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                vend = self.expect(&TokenKind::RParen, "`)`")?.span;
            }
            if matches!(self.cur().kind, TokenKind::Comma) {
                self.bump();
            }
            variants.push(EnumVariant {
                name: vname,
                fields,
                span: vstart.merge(vend),
            });
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?.span;
        Ok(EnumDef {
            name,
            variants,
            span: start.merge(end),
        })
    }

    fn parse_struct(&mut self) -> Result<StructDef, Diagnostic> {
        let start = self.expect(&TokenKind::Struct, "`struct`")?.span;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        let mut invariants = Vec::new();
        while !matches!(self.cur().kind, TokenKind::RBrace | TokenKind::Eof) {
            if matches!(self.cur().kind, TokenKind::Invariant) {
                self.bump();
                self.expect(&TokenKind::LBrace, "`{`")?;
                let inv = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "`}`")?;
                if matches!(self.cur().kind, TokenKind::Comma | TokenKind::Semi) {
                    self.bump();
                }
                invariants.push(inv);
            } else {
                let (fname, fspan) = self.expect_ident()?;
                self.expect(&TokenKind::Colon, "`:`")?;
                let ty = self.parse_type()?;
                if matches!(self.cur().kind, TokenKind::Comma) {
                    self.bump();
                }
                fields.push(FieldDef {
                    name: fname,
                    ty,
                    span: fspan,
                });
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?.span;
        Ok(StructDef {
            name,
            fields,
            invariants,
            span: start.merge(end),
        })
    }

    fn parse_fn(&mut self, is_spec: bool) -> Result<FnDef, Diagnostic> {
        let start = self.expect(&TokenKind::Fn, "`fn`")?.span;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        while !matches!(self.cur().kind, TokenKind::RParen | TokenKind::Eof) {
            let (pname, pspan) = self.expect_ident()?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let ty = self.parse_type()?;
            params.push(Param {
                name: pname,
                ty,
                span: pspan,
            });
            if matches!(self.cur().kind, TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;

        let ret_ty = if matches!(self.cur().kind, TokenKind::Arrow) {
            self.bump();
            self.parse_type()?
        } else {
            Type::Unit
        };

        let mut does = Vec::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut decreases = None;

        loop {
            match self.cur().kind {
                TokenKind::Does => {
                    self.bump();
                    self.expect(&TokenKind::LBracket, "`[`")?;
                    while !matches!(self.cur().kind, TokenKind::RBracket | TokenKind::Eof) {
                        let (first, fsp) = self.expect_ident()?;
                        let mut eff_name = first;
                        let mut eff_span = fsp;
                        while matches!(self.cur().kind, TokenKind::ColonColon) {
                            self.bump();
                            let (part, psp) = self.expect_ident()?;
                            eff_name.push_str("::");
                            eff_name.push_str(&part);
                            eff_span = eff_span.merge(psp);
                        }
                        let Some(eff) = Effect::parse(&eff_name) else {
                            return Err(Diagnostic::new(
                                DiagKind::ParseError,
                                eff_span,
                                format!(
                                    "unknown effect `{}` (valid: io::stdout, io::stderr, io::stdin, io::fs, alloc, env, exit, diverge, panic)",
                                    eff_name
                                ),
                            ));
                        };
                        does.push((eff, eff_span));
                        if matches!(self.cur().kind, TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBracket, "`]`")?;
                }
                TokenKind::Requires => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    requires.push(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "`}`")?;
                }
                TokenKind::Ensures => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    ensures.push(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "`}`")?;
                }
                TokenKind::Decreases => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    decreases = Some(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "`}`")?;
                }
                _ => break,
            }
        }

        let body = self.parse_block()?;
        let end = body.span;
        Ok(FnDef {
            is_spec,
            name,
            params,
            ret_ty,
            does,
            requires,
            ensures,
            decreases,
            body,
            span: start.merge(end),
        })
    }

    fn expect_gt(&mut self) -> Result<Token, Diagnostic> {
        if matches!(self.cur().kind, TokenKind::Gt) {
            return Ok(self.bump());
        }
        if matches!(self.cur().kind, TokenKind::Shr) {
            let sp = self.cur().span;
            self.tokens[self.pos] = Token {
                kind: TokenKind::Gt,
                span: Span::new(sp.start + 1, sp.end, sp.line, sp.col + 1),
            };
            return Ok(Token {
                kind: TokenKind::Gt,
                span: Span::new(sp.start, sp.start + 1, sp.line, sp.col),
            });
        }
        Err(Diagnostic::new(
            DiagKind::ParseError,
            self.cur().span,
            format!("expected `>`, found {:?}", self.cur().kind),
        ))
    }

    fn parse_type(&mut self) -> Result<Type, Diagnostic> {
        match self.cur().kind.clone() {
            TokenKind::LParen => {
                self.bump();
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(Type::Unit)
            }
            TokenKind::Amp => {
                self.bump();
                if matches!(self.cur().kind, TokenKind::Mut) {
                    self.bump();
                    let inner = self.parse_type()?;
                    Ok(Type::MutRef(Box::new(inner)))
                } else if matches!(self.cur().kind, TokenKind::LBracket) {
                    self.bump();
                    let elem = self.parse_type()?;
                    self.expect(&TokenKind::RBracket, "`]`")?;
                    Ok(Type::Slice(Box::new(elem)))
                } else {
                    let inner = self.parse_type()?;
                    Ok(Type::Ref(Box::new(inner)))
                }
            }
            TokenKind::LBracket => {
                self.bump();
                let elem = self.parse_type()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                let len = match self.cur().kind {
                    TokenKind::Int(n) if n >= 0 => {
                        self.bump();
                        n as usize
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            self.cur().span,
                            "expected non-negative integer array length",
                        ));
                    }
                };
                self.expect(&TokenKind::RBracket, "`]`")?;
                Ok(Type::Array(Box::new(elem), len))
            }
            TokenKind::Ident(s) => {
                self.bump();
                if s == "Vec" && matches!(self.cur().kind, TokenKind::Lt) {
                    self.bump();
                    let elem = self.parse_type()?;
                    self.expect_gt()?;
                    return Ok(Type::Vec(Box::new(elem)));
                }
                if s == "Option" && matches!(self.cur().kind, TokenKind::Lt) {
                    self.bump();
                    let inner = self.parse_type()?;
                    self.expect_gt()?;
                    return Ok(Type::Option(Box::new(inner)));
                }
                if s == "Result" && matches!(self.cur().kind, TokenKind::Lt) {
                    self.bump();
                    let ok_t = self.parse_type()?;
                    self.expect(&TokenKind::Comma, "`,`")?;
                    let err_t = self.parse_type()?;
                    self.expect_gt()?;
                    return Ok(Type::Result(Box::new(ok_t), Box::new(err_t)));
                }
                if s == "Arena" && matches!(self.cur().kind, TokenKind::Lt) {
                    self.bump();
                    let elem = self.parse_type()?;
                    self.expect_gt()?;
                    return Ok(Type::Arena(Box::new(elem)));
                }
                if s == "Map" && matches!(self.cur().kind, TokenKind::Lt) {
                    self.bump();
                    let val_t = self.parse_type()?;
                    self.expect_gt()?;
                    return Ok(Type::Map(Box::new(val_t)));
                }
                Ok(match s.as_str() {
                    "bool" => Type::Bool,
                    "u8" => Type::U8,
                    "u32" => Type::U32,
                    "u64" => Type::U64,
                    "i32" => Type::I32,
                    "i64" => Type::I64,
                    "usize" => Type::Usize,
                    "str" => Type::Str,
                    "String" => Type::String,
                    _ => Type::Struct(s),
                })
            }
            _ => Err(Diagnostic::new(
                DiagKind::ParseError,
                self.cur().span,
                format!("expected type, found {:?}", self.cur().kind),
            )),
        }
    }

    fn parse_block(&mut self) -> Result<Block, Diagnostic> {
        let start = self.expect(&TokenKind::LBrace, "`{`")?.span;
        let mut stmts = Vec::new();
        let mut tail = None;

        while !matches!(self.cur().kind, TokenKind::RBrace | TokenKind::Eof) {
            match self.cur().kind {
                TokenKind::Let => stmts.push(self.parse_let()?),
                TokenKind::While => stmts.push(self.parse_while()?),
                TokenKind::Assert => stmts.push(self.parse_assert()?),
                TokenKind::Return => stmts.push(self.parse_return()?),
                TokenKind::Break => {
                    let start = self.bump().span;
                    let end = self.expect(&TokenKind::Semi, "`;`")?.span;
                    stmts.push(Stmt::Break(start.merge(end)));
                }
                TokenKind::Continue => {
                    let start = self.bump().span;
                    let end = self.expect(&TokenKind::Semi, "`;`")?.span;
                    stmts.push(Stmt::Continue(start.merge(end)));
                }
                _ => {
                    // Check for assignment: ident = ..., ident.field = ..., ident[idx] = ...
                    if let Some(assign) = self.try_parse_assign()? {
                        stmts.push(assign);
                    } else {
                        let expr = self.parse_expr()?;
                        if matches!(self.cur().kind, TokenKind::Semi) {
                            let semi = self.bump().span;
                            let sp = expr.span.merge(semi);
                            stmts.push(Stmt::Expr { expr, span: sp });
                        } else if matches!(self.cur().kind, TokenKind::RBrace) {
                            tail = Some(Box::new(expr));
                            break;
                        } else if matches!(
                            expr.kind,
                            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_)
                        ) {
                            let sp = expr.span;
                            stmts.push(Stmt::Expr { expr, span: sp });
                        } else {
                            return Err(Diagnostic::new(
                                DiagKind::ParseError,
                                self.cur().span,
                                "expected `;` or `}` after expression",
                            ));
                        }
                    }
                }
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?.span;
        Ok(Block {
            stmts,
            tail,
            span: start.merge(end),
        })
    }

    fn parse_let(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(&TokenKind::Let, "`let`")?.span;
        let mutable = if matches!(self.cur().kind, TokenKind::Mut) {
            self.bump();
            true
        } else {
            false
        };
        let (name, _) = self.expect_ident()?;
        let ty = if matches!(self.cur().kind, TokenKind::Colon) {
            self.bump();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(&TokenKind::Eq, "`=`")?;
        let init = self.parse_expr()?;
        let end = self.expect(&TokenKind::Semi, "`;`")?.span;
        Ok(Stmt::Let {
            name,
            mutable,
            ty,
            init,
            span: start.merge(end),
        })
    }

    fn parse_while(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(&TokenKind::While, "`while`")?.span;
        let prev = self.allow_struct_lit;
        self.allow_struct_lit = false;
        let cond = self.parse_expr()?;
        self.allow_struct_lit = prev;
        let mut invariants = Vec::new();
        let mut decreases = None;
        loop {
            match self.cur().kind {
                TokenKind::Invariant => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    invariants.push(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "`}`")?;
                }
                TokenKind::Decreases => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "`{`")?;
                    decreases = Some(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "`}`")?;
                }
                _ => break,
            }
        }
        let body = self.parse_block()?;
        let end = body.span;
        Ok(Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            span: start.merge(end),
        })
    }

    fn parse_assert(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(&TokenKind::Assert, "`assert`")?.span;
        if matches!(self.cur().kind, TokenKind::Bang) {
            self.bump();
        }
        self.expect(&TokenKind::LParen, "`(`")?;
        let expr = self.parse_expr()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let end = self.expect(&TokenKind::Semi, "`;`")?.span;
        Ok(Stmt::Assert {
            expr,
            span: start.merge(end),
        })
    }

    fn parse_return(&mut self) -> Result<Stmt, Diagnostic> {
        let start = self.expect(&TokenKind::Return, "`return`")?.span;
        let value = if matches!(self.cur().kind, TokenKind::Semi) {
            None
        } else {
            Some(self.parse_expr()?)
        };
        let end = self.expect(&TokenKind::Semi, "`;`")?.span;
        Ok(Stmt::Return {
            value,
            span: start.merge(end),
        })
    }

    fn try_parse_assign(&mut self) -> Result<Option<Stmt>, Diagnostic> {
        let save = self.pos;
        if let TokenKind::Ident(name) = self.cur().kind.clone() {
            let start = self.bump().span;
            if matches!(self.cur().kind, TokenKind::Eq) {
                self.bump();
                let value = self.parse_expr()?;
                let end = self.expect(&TokenKind::Semi, "`;`")?.span;
                return Ok(Some(Stmt::Assign {
                    target: AssignTarget::Var(name, start),
                    value,
                    span: start.merge(end),
                }));
            } else if matches!(self.cur().kind, TokenKind::Dot) {
                if let TokenKind::Ident(field) = self.peek(1).kind.clone() {
                    if matches!(self.peek(2).kind, TokenKind::Eq) {
                        self.bump(); // .
                        let fsp = self.bump().span; // field
                        self.bump(); // =
                        let value = self.parse_expr()?;
                        let end = self.expect(&TokenKind::Semi, "`;`")?.span;
                        return Ok(Some(Stmt::Assign {
                            target: AssignTarget::Field {
                                base: name,
                                field,
                                span: start.merge(fsp),
                            },
                            value,
                            span: start.merge(end),
                        }));
                    }
                }
            } else if matches!(self.cur().kind, TokenKind::LBracket) {
                self.bump();
                if let Ok(index) = self.parse_expr() {
                    if matches!(self.cur().kind, TokenKind::RBracket) {
                        let rb = self.bump().span;
                        if matches!(self.cur().kind, TokenKind::Eq) {
                            self.bump();
                            let value = self.parse_expr()?;
                            let end = self.expect(&TokenKind::Semi, "`;`")?.span;
                            return Ok(Some(Stmt::Assign {
                                target: AssignTarget::Index {
                                    base: name,
                                    index,
                                    span: start.merge(rb),
                                },
                                value,
                                span: start.merge(end),
                            }));
                        }
                    }
                }
            }
        }
        self.pos = save;
        Ok(None)
    }

    fn parse_expr(&mut self) -> Result<Expr, Diagnostic> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_or()?;
        while matches!(self.cur().kind, TokenKind::Implies) {
            self.bump();
            let rhs = self.parse_implies()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Implies,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_or(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_and()?;
        while matches!(self.cur().kind, TokenKind::OrOr) {
            self.bump();
            let rhs = self.parse_and()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Or,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.cur().kind, TokenKind::AndAnd) {
            self.bump();
            let rhs = self.parse_cmp()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_bitor()?;
        loop {
            let op = match self.cur().kind {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::Ne => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_bitor()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.cur().kind, TokenKind::Pipe) {
            self.bump();
            let rhs = self.parse_bitxor()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitOr,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.cur().kind, TokenKind::Caret) {
            self.bump();
            let rhs = self.parse_bitand()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitXor,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_shift()?;
        while matches!(self.cur().kind, TokenKind::Amp) {
            self.bump();
            let rhs = self.parse_shift()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitAnd,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.cur().kind {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_add()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.cur().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_mul()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = match self.cur().kind {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Mod,
                _ => break,
            };
            self.bump();
            let rhs = self.parse_cast()?;
            let sp = lhs.span.merge(rhs.span);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_unary()?;
        while matches!(self.cur().kind, TokenKind::As) {
            self.bump();
            let ty = self.parse_type()?;
            let sp = expr.span;
            expr = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(expr),
                    ty,
                },
                span: sp,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, Diagnostic> {
        let sp = self.cur().span;
        match self.cur().kind {
            TokenKind::Minus => {
                self.bump();
                let e = self.parse_unary()?;
                let end = e.span;
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(e),
                    },
                    span: sp.merge(end),
                })
            }
            TokenKind::Bang => {
                self.bump();
                let e = self.parse_unary()?;
                let end = e.span;
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Not,
                        expr: Box::new(e),
                    },
                    span: sp.merge(end),
                })
            }
            TokenKind::Star => {
                self.bump();
                let e = self.parse_unary()?;
                let end = e.span;
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Deref,
                        expr: Box::new(e),
                    },
                    span: sp.merge(end),
                })
            }
            TokenKind::Amp => {
                self.bump();
                let op = if matches!(self.cur().kind, TokenKind::Mut) {
                    self.bump();
                    UnaryOp::MutRef
                } else {
                    UnaryOp::Ref
                };
                let e = self.parse_unary()?;
                let end = e.span;
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op,
                        expr: Box::new(e),
                    },
                    span: sp.merge(end),
                })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.cur().kind {
                TokenKind::Dot => {
                    self.bump();
                    let (field, fsp) = self.expect_ident()?;
                    if matches!(self.cur().kind, TokenKind::LParen) {
                        self.bump();
                        let mut args = Vec::new();
                        while !matches!(self.cur().kind, TokenKind::RParen | TokenKind::Eof) {
                            args.push(self.parse_expr()?);
                            if matches!(self.cur().kind, TokenKind::Comma) {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        let sp = expr.span.merge(end);
                        expr = Expr {
                            kind: ExprKind::MethodCall {
                                receiver: Box::new(expr),
                                method: field,
                                args,
                            },
                            span: sp,
                        };
                    } else {
                        let sp = expr.span.merge(fsp);
                        expr = Expr {
                            kind: ExprKind::Field {
                                base: Box::new(expr),
                                field,
                            },
                            span: sp,
                        };
                    }
                }
                TokenKind::LBracket => {
                    self.bump();
                    let index = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RBracket, "`]`")?.span;
                    let sp = expr.span.merge(end);
                    expr = Expr {
                        kind: ExprKind::Index {
                            base: Box::new(expr),
                            index: Box::new(index),
                        },
                        span: sp,
                    };
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, Diagnostic> {
        let tok = self.cur().clone();
        match tok.kind {
            TokenKind::Int(v) => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::IntLit(v),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::BoolLit(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::BoolLit(false),
                    span: tok.span,
                })
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::StrLit(s),
                    span: tok.span,
                })
            }
            TokenKind::ResultKw => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Result,
                    span: tok.span,
                })
            }
            TokenKind::Old => {
                self.bump();
                self.expect(&TokenKind::LParen, "`(`")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                Ok(Expr {
                    kind: ExprKind::Old(Box::new(inner)),
                    span: tok.span.merge(end),
                })
            }
            TokenKind::LParen => {
                self.bump();
                if matches!(self.cur().kind, TokenKind::RParen) {
                    let end = self.bump().span;
                    return Ok(Expr {
                        kind: ExprKind::UnitLit,
                        span: tok.span.merge(end),
                    });
                }
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokenKind::LBracket => {
                self.bump();
                let mut elems = Vec::new();
                while !matches!(self.cur().kind, TokenKind::RBracket | TokenKind::Eof) {
                    elems.push(self.parse_expr()?);
                    if matches!(self.cur().kind, TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RBracket, "`]`")?.span;
                Ok(Expr {
                    kind: ExprKind::ArrayLit(elems),
                    span: tok.span.merge(end),
                })
            }
            TokenKind::If => {
                self.bump();
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = false;
                let cond = self.parse_expr()?;
                self.allow_struct_lit = prev;
                let then_block = self.parse_block()?;
                let else_block = if matches!(self.cur().kind, TokenKind::Else) {
                    self.bump();
                    if matches!(self.cur().kind, TokenKind::If) {
                        let nested = self.parse_primary()?;
                        let sp = nested.span;
                        Some(Block {
                            stmts: Vec::new(),
                            tail: Some(Box::new(nested)),
                            span: sp,
                        })
                    } else {
                        Some(self.parse_block()?)
                    }
                } else {
                    None
                };
                let end = else_block.as_ref().map(|b| b.span).unwrap_or(then_block.span);
                Ok(Expr {
                    kind: ExprKind::If {
                        cond: Box::new(cond),
                        then_block,
                        else_block,
                    },
                    span: tok.span.merge(end),
                })
            }
            TokenKind::LBrace => {
                let block = self.parse_block()?;
                let sp = block.span;
                Ok(Expr {
                    kind: ExprKind::Block(block),
                    span: sp,
                })
            }
            TokenKind::Forall => {
                self.bump();
                let (var, _) = self.expect_ident()?;
                self.expect(&TokenKind::In, "`in`")?;
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = false;
                let lo = self.parse_expr()?;
                self.expect(&TokenKind::DotDot, "`..`")?;
                let hi = self.parse_expr()?;
                self.allow_struct_lit = prev;
                self.expect(&TokenKind::LBrace, "`{`")?;
                let body = self.parse_expr()?;
                let end = self.expect(&TokenKind::RBrace, "`}`")?.span;
                Ok(Expr {
                    kind: ExprKind::Forall {
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    },
                    span: tok.span.merge(end),
                })
            }
            TokenKind::Match => {
                self.bump();
                let prev = self.allow_struct_lit;
                self.allow_struct_lit = false;
                let scrutinee = self.parse_expr()?;
                self.allow_struct_lit = prev;
                self.expect(&TokenKind::LBrace, "`{`")?;
                let mut arms = Vec::new();
                while !matches!(self.cur().kind, TokenKind::RBrace | TokenKind::Eof) {
                    let pstart = self.cur().span;
                    let pattern = self.parse_pattern()?;
                    self.expect(&TokenKind::FatArrow, "`=>`")?;
                    let body = if matches!(self.cur().kind, TokenKind::LBrace) {
                        let blk = self.parse_block()?;
                        let sp = blk.span;
                        Expr {
                            kind: ExprKind::Block(blk),
                            span: sp,
                        }
                    } else {
                        self.parse_expr()?
                    };
                    let arm_sp = pstart.merge(body.span);
                    arms.push(MatchArm {
                        pattern,
                        body,
                        span: arm_sp,
                    });
                    if matches!(self.cur().kind, TokenKind::Comma) {
                        self.bump();
                    }
                }
                let end = self.expect(&TokenKind::RBrace, "`}`")?.span;
                Ok(Expr {
                    kind: ExprKind::Match {
                        scrutinee: Box::new(scrutinee),
                        arms,
                    },
                    span: tok.span.merge(end),
                })
            }
            TokenKind::Ident(name) => {
                self.bump();
                if name == "Vec" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc != "new" {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown associated function `Vec::{}` (expected `Vec::new`)", assoc),
                        ));
                    }
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::VecNew,
                        span: tok.span.merge(end),
                    });
                }
                if name == "String" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc == "new" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::StringNew,
                            span: tok.span.merge(end),
                        });
                    } else if assoc == "from" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let inner = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::StringFrom(Box::new(inner)),
                            span: tok.span.merge(end),
                        });
                    } else {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!(
                                "unknown associated function `String::{}` (expected `new` or `from`)",
                                assoc
                            ),
                        ));
                    }
                }
                if name == "Arena" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc != "new" {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown associated function `Arena::{}` (expected `new`)", assoc),
                        ));
                    }
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::ArenaNew,
                        span: tok.span.merge(end),
                    });
                }
                if name == "Map" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc != "new" {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown associated function `Map::{}` (expected `new`)", assoc),
                        ));
                    }
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::MapNew,
                        span: tok.span.merge(end),
                    });
                }
                if name == "fs" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc == "read_to_string" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let path = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::FsReadToString(Box::new(path)),
                            span: tok.span.merge(end),
                        });
                    } else if assoc == "write" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let path = self.parse_expr()?;
                        self.expect(&TokenKind::Comma, "`,`")?;
                        let content = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::FsWrite {
                                path: Box::new(path),
                                content: Box::new(content),
                            },
                            span: tok.span.merge(end),
                        });
                    } else if assoc == "write_exe" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let path = self.parse_expr()?;
                        self.expect(&TokenKind::Comma, "`,`")?;
                        let bytes = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::FsWriteExe {
                                path: Box::new(path),
                                bytes: Box::new(bytes),
                            },
                            span: tok.span.merge(end),
                        });
                    } else {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!(
                                "unknown function `fs::{}` (expected `read_to_string`, `write`, or `write_exe`)",
                                assoc
                            ),
                        ));
                    }
                }
                if name == "env" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc != "args" {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown function `env::{}` (expected `args`)", assoc),
                        ));
                    }
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::EnvArgs,
                        span: tok.span.merge(end),
                    });
                }
                if name == "process" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc != "exit" {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown function `process::{}` (expected `exit`)", assoc),
                        ));
                    }
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let code = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::ProcessExit(Box::new(code)),
                        span: tok.span.merge(end),
                    });
                }
                if name == "Option" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc == "Some" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let inner = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::OptSome(Box::new(inner)),
                            span: tok.span.merge(end),
                        });
                    } else if assoc == "None" {
                        return Ok(Expr {
                            kind: ExprKind::OptNone,
                            span: tok.span.merge(asp),
                        });
                    } else {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown `Option` variant `{}`", assoc),
                        ));
                    }
                }
                if name == "Result" && matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (assoc, asp) = self.expect_ident()?;
                    if assoc == "Ok" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let inner = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::ResOk(Box::new(inner)),
                            span: tok.span.merge(end),
                        });
                    } else if assoc == "Err" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let inner = self.parse_expr()?;
                        let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::ResErr(Box::new(inner)),
                            span: tok.span.merge(end),
                        });
                    } else {
                        return Err(Diagnostic::new(
                            DiagKind::ParseError,
                            asp,
                            format!("unknown `Result` variant `{}`", assoc),
                        ));
                    }
                }
                if name == "Some" && matches!(self.cur().kind, TokenKind::LParen) {
                    self.bump();
                    let inner = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::OptSome(Box::new(inner)),
                        span: tok.span.merge(end),
                    });
                }
                if name == "None" && !matches!(self.cur().kind, TokenKind::ColonColon) {
                    return Ok(Expr {
                        kind: ExprKind::OptNone,
                        span: tok.span,
                    });
                }
                if name == "Ok" && matches!(self.cur().kind, TokenKind::LParen) {
                    self.bump();
                    let inner = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::ResOk(Box::new(inner)),
                        span: tok.span.merge(end),
                    });
                }
                if name == "Err" && matches!(self.cur().kind, TokenKind::LParen) {
                    self.bump();
                    let inner = self.parse_expr()?;
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::ResErr(Box::new(inner)),
                        span: tok.span.merge(end),
                    });
                }
                if matches!(self.cur().kind, TokenKind::ColonColon) {
                    self.bump();
                    let (variant, vsp) = self.expect_ident()?;
                    let mut args = Vec::new();
                    let mut end = vsp;
                    if matches!(self.cur().kind, TokenKind::LParen) {
                        self.bump();
                        while !matches!(self.cur().kind, TokenKind::RParen | TokenKind::Eof) {
                            args.push(self.parse_expr()?);
                            if matches!(self.cur().kind, TokenKind::Comma) {
                                self.bump();
                            } else {
                                break;
                            }
                        }
                        end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    }
                    return Ok(Expr {
                        kind: ExprKind::EnumInit {
                            enum_name: name,
                            variant,
                            args,
                        },
                        span: tok.span.merge(end),
                    });
                }
                if matches!(self.cur().kind, TokenKind::LParen) {
                    self.bump();
                    let mut args = Vec::new();
                    while !matches!(self.cur().kind, TokenKind::RParen | TokenKind::Eof) {
                        args.push(self.parse_expr()?);
                        if matches!(self.cur().kind, TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RParen, "`)`")?.span;
                    Ok(Expr {
                        kind: ExprKind::Call { callee: name, args },
                        span: tok.span.merge(end),
                    })
                } else if self.allow_struct_lit
                    && matches!(self.cur().kind, TokenKind::LBrace)
                    && name.chars().next().map(|c| c.is_uppercase()).unwrap_or(false)
                {
                    self.bump();
                    let mut fields = Vec::new();
                    while !matches!(self.cur().kind, TokenKind::RBrace | TokenKind::Eof) {
                        let (fname, _) = self.expect_ident()?;
                        self.expect(&TokenKind::Colon, "`:`")?;
                        let val = self.parse_expr()?;
                        fields.push((fname, val));
                        if matches!(self.cur().kind, TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RBrace, "`}`")?.span;
                    Ok(Expr {
                        kind: ExprKind::StructInit { name, fields },
                        span: tok.span.merge(end),
                    })
                } else {
                    Ok(Expr {
                        kind: ExprKind::Var(name),
                        span: tok.span,
                    })
                }
            }
            _ => Err(Diagnostic::new(
                DiagKind::ParseError,
                tok.span,
                format!("unexpected token `{:?}` in expression", tok.kind),
            )),
        }
    }

    fn parse_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        let tok = self.cur().clone();
        match tok.kind {
            TokenKind::True => {
                self.bump();
                Ok(Pattern::BoolLit(true))
            }
            TokenKind::False => {
                self.bump();
                Ok(Pattern::BoolLit(false))
            }
            TokenKind::Int(n) => {
                self.bump();
                Ok(Pattern::IntLit(n))
            }
            TokenKind::Minus => {
                self.bump();
                match self.cur().kind {
                    TokenKind::Int(n) => {
                        self.bump();
                        Ok(Pattern::IntLit(-n))
                    }
                    _ => Err(Diagnostic::new(
                        DiagKind::ParseError,
                        self.cur().span,
                        "expected integer literal after `-` in pattern",
                    )),
                }
            }
            TokenKind::Ident(ref s) if s == "_" => {
                self.bump();
                Ok(Pattern::Wildcard)
            }
            TokenKind::Ident(ref s) if s == "None" && !matches!(self.peek(1).kind, TokenKind::ColonColon) => {
                self.bump();
                Ok(Pattern::OptNone)
            }
            TokenKind::Ident(ref s) if s == "Some" && matches!(self.peek(1).kind, TokenKind::LParen) => {
                self.bump();
                self.bump();
                let (bname, _) = self.expect_ident()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(Pattern::OptSome(bname))
            }
            TokenKind::Ident(ref s) if s == "Ok" && matches!(self.peek(1).kind, TokenKind::LParen) => {
                self.bump();
                self.bump();
                let (bname, _) = self.expect_ident()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(Pattern::ResOk(bname))
            }
            TokenKind::Ident(ref s) if s == "Err" && matches!(self.peek(1).kind, TokenKind::LParen) => {
                self.bump();
                self.bump();
                let (bname, _) = self.expect_ident()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(Pattern::ResErr(bname))
            }
            TokenKind::Ident(enum_name) => {
                self.bump();
                self.expect(&TokenKind::ColonColon, "`::`")?;
                let (variant, _) = self.expect_ident()?;
                if enum_name == "Option" {
                    if variant == "None" {
                        return Ok(Pattern::OptNone);
                    }
                    if variant == "Some" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let (bname, _) = self.expect_ident()?;
                        self.expect(&TokenKind::RParen, "`)`")?;
                        return Ok(Pattern::OptSome(bname));
                    }
                }
                if enum_name == "Result" {
                    if variant == "Ok" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let (bname, _) = self.expect_ident()?;
                        self.expect(&TokenKind::RParen, "`)`")?;
                        return Ok(Pattern::ResOk(bname));
                    }
                    if variant == "Err" {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let (bname, _) = self.expect_ident()?;
                        self.expect(&TokenKind::RParen, "`)`")?;
                        return Ok(Pattern::ResErr(bname));
                    }
                }
                let mut bindings = Vec::new();
                if matches!(self.cur().kind, TokenKind::LParen) {
                    self.bump();
                    while !matches!(self.cur().kind, TokenKind::RParen | TokenKind::Eof) {
                        let (bname, _) = self.expect_ident()?;
                        bindings.push(bname);
                        if matches!(self.cur().kind, TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "`)`")?;
                }
                Ok(Pattern::EnumVariant {
                    enum_name,
                    variant,
                    bindings,
                })
            }
            _ => Err(Diagnostic::new(
                DiagKind::ParseError,
                tok.span,
                format!("unexpected token `{:?}` in pattern", tok.kind),
            )),
        }
    }
}
