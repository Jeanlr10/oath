use crate::span::{DiagKind, Diagnostic, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Fn,
    Spec,
    Forall,
    In,
    Struct,
    Enum,
    Match,
    Mod,
    As,
    Break,
    Continue,
    Let,
    Mut,
    If,
    Else,
    While,
    Return,
    True,
    False,
    Requires,
    Ensures,
    Does,
    Invariant,
    Decreases,
    Assert,
    Old,
    ResultKw,

    // Identifiers & literals
    Ident(String),
    Int(i128),
    Str(String),

    // Punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semi,
    Colon,
    ColonColon,
    Dot,
    DotDot,     // ..
    Arrow,      // ->
    FatArrow,   // =>
    Implies,    // ==>

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Shl,        // <<
    Shr,        // >>
    AndAnd,
    OrOr,
    Bang,
    Amp,
    Pipe,       // |
    Caret,      // ^

    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub struct Lexer<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Self {
        Self {
            src: src.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.src.get(self.pos + offset).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let ch = self.peek()?;
        self.pos += 1;
        if ch == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(ch)
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), Diagnostic> {
        loop {
            while let Some(c) = self.peek() {
                if c.is_ascii_whitespace() {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'/') && self.peek_at(1) == Some(b'/') {
                while let Some(c) = self.bump() {
                    if c == b'\n' {
                        break;
                    }
                }
                continue;
            }
            if self.peek() == Some(b'/') && self.peek_at(1) == Some(b'*') {
                let start = self.pos;
                let line = self.line;
                let col = self.col;
                self.bump();
                self.bump();
                let mut closed = false;
                while let Some(c) = self.bump() {
                    if c == b'*' && self.peek() == Some(b'/') {
                        self.bump();
                        closed = true;
                        break;
                    }
                }
                if !closed {
                    return Err(Diagnostic::new(
                        DiagKind::ParseError,
                        Span::new(start, self.pos, line, col),
                        "unterminated block comment",
                    ));
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    pub fn tokenize(&mut self) -> Result<Vec<Token>, Diagnostic> {
        let mut tokens = Vec::new();
        loop {
            self.skip_ws_and_comments()?;
            let start = self.pos;
            let line = self.line;
            let col = self.col;
            let Some(c) = self.peek() else {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span: Span::new(start, start, line, col),
                });
                break;
            };

            if c.is_ascii_alphabetic() || c == b'_' {
                while let Some(ch) = self.peek() {
                    if ch.is_ascii_alphanumeric() || ch == b'_' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let text = std::str::from_utf8(&self.src[start..self.pos]).unwrap();
                let kind = match text {
                    "fn" => TokenKind::Fn,
                    "spec" => TokenKind::Spec,
                    "forall" => TokenKind::Forall,
                    "in" => TokenKind::In,
                    "struct" => TokenKind::Struct,
                    "enum" => TokenKind::Enum,
                    "match" => TokenKind::Match,
                    "mod" => TokenKind::Mod,
                    "as" => TokenKind::As,
                    "break" => TokenKind::Break,
                    "continue" => TokenKind::Continue,
                    "let" => TokenKind::Let,
                    "mut" => TokenKind::Mut,
                    "if" => TokenKind::If,
                    "else" => TokenKind::Else,
                    "while" => TokenKind::While,
                    "return" => TokenKind::Return,
                    "true" => TokenKind::True,
                    "false" => TokenKind::False,
                    "requires" => TokenKind::Requires,
                    "ensures" => TokenKind::Ensures,
                    "does" => TokenKind::Does,
                    "invariant" => TokenKind::Invariant,
                    "decreases" => TokenKind::Decreases,
                    "assert" => TokenKind::Assert,
                    "old" => TokenKind::Old,
                    "result" => TokenKind::ResultKw,
                    _ => TokenKind::Ident(text.to_string()),
                };
                tokens.push(Token {
                    kind,
                    span: Span::new(start, self.pos, line, col),
                });
                continue;
            }

            if c.is_ascii_digit() {
                let (radix, digit_start) = if c == b'0'
                    && matches!(self.peek_at(1), Some(b'x') | Some(b'X'))
                {
                    self.bump();
                    self.bump();
                    while let Some(ch) = self.peek() {
                        if ch.is_ascii_hexdigit() || ch == b'_' {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    (16, start + 2)
                } else if c == b'0' && matches!(self.peek_at(1), Some(b'b') | Some(b'B')) {
                    self.bump();
                    self.bump();
                    while let Some(ch) = self.peek() {
                        if ch == b'0' || ch == b'1' || ch == b'_' {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    (2, start + 2)
                } else {
                    while let Some(ch) = self.peek() {
                        if ch.is_ascii_digit() || ch == b'_' {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    (10, start)
                };
                let raw = std::str::from_utf8(&self.src[digit_start..self.pos])
                    .unwrap()
                    .replace('_', "");
                let val: i128 = i128::from_str_radix(&raw, radix).map_err(|_| {
                    Diagnostic::new(
                        DiagKind::ParseError,
                        Span::new(start, self.pos, line, col),
                        format!("invalid integer literal `{}`", raw),
                    )
                })?;
                tokens.push(Token {
                    kind: TokenKind::Int(val),
                    span: Span::new(start, self.pos, line, col),
                });
                continue;
            }

            if c == b'"' {
                self.bump();
                let mut s = String::new();
                let mut closed = false;
                while let Some(ch) = self.bump() {
                    if ch == b'"' {
                        closed = true;
                        break;
                    } else if ch == b'\\' {
                        match self.bump() {
                            Some(b'n') => s.push('\n'),
                            Some(b't') => s.push('\t'),
                            Some(b'"') => s.push('"'),
                            Some(b'\\') => s.push('\\'),
                            Some(other) => s.push(other as char),
                            None => break,
                        }
                    } else {
                        s.push(ch as char);
                    }
                }
                if !closed {
                    return Err(Diagnostic::new(
                        DiagKind::ParseError,
                        Span::new(start, self.pos, line, col),
                        "unterminated string literal",
                    ));
                }
                tokens.push(Token {
                    kind: TokenKind::Str(s),
                    span: Span::new(start, self.pos, line, col),
                });
                continue;
            }

            // Multi-char operators
            if c == b'=' && self.peek_at(1) == Some(b'=') && self.peek_at(2) == Some(b'>') {
                self.bump();
                self.bump();
                self.bump();
                tokens.push(Token {
                    kind: TokenKind::Implies,
                    span: Span::new(start, self.pos, line, col),
                });
                continue;
            }

            self.bump();
            let kind = match (c, self.peek()) {
                (b'=', Some(b'=')) => {
                    self.bump();
                    TokenKind::EqEq
                }
                (b'=', Some(b'>')) => {
                    self.bump();
                    TokenKind::FatArrow
                }
                (b'!', Some(b'=')) => {
                    self.bump();
                    TokenKind::Ne
                }
                (b'<', Some(b'=')) => {
                    self.bump();
                    TokenKind::Le
                }
                (b'<', Some(b'<')) => {
                    self.bump();
                    TokenKind::Shl
                }
                (b'>', Some(b'=')) => {
                    self.bump();
                    TokenKind::Ge
                }
                (b'>', Some(b'>')) => {
                    self.bump();
                    TokenKind::Shr
                }
                (b'.', Some(b'.')) => {
                    self.bump();
                    TokenKind::DotDot
                }
                (b'&', Some(b'&')) => {
                    self.bump();
                    TokenKind::AndAnd
                }
                (b'|', Some(b'|')) => {
                    self.bump();
                    TokenKind::OrOr
                }
                (b'-', Some(b'>')) => {
                    self.bump();
                    TokenKind::Arrow
                }
                (b':', Some(b':')) => {
                    self.bump();
                    TokenKind::ColonColon
                }
                (b'(', _) => TokenKind::LParen,
                (b')', _) => TokenKind::RParen,
                (b'{', _) => TokenKind::LBrace,
                (b'}', _) => TokenKind::RBrace,
                (b'[', _) => TokenKind::LBracket,
                (b']', _) => TokenKind::RBracket,
                (b',', _) => TokenKind::Comma,
                (b';', _) => TokenKind::Semi,
                (b':', _) => TokenKind::Colon,
                (b'.', _) => TokenKind::Dot,
                (b'+', _) => TokenKind::Plus,
                (b'-', _) => TokenKind::Minus,
                (b'*', _) => TokenKind::Star,
                (b'/', _) => TokenKind::Slash,
                (b'%', _) => TokenKind::Percent,
                (b'=', _) => TokenKind::Eq,
                (b'<', _) => TokenKind::Lt,
                (b'>', _) => TokenKind::Gt,
                (b'!', _) => TokenKind::Bang,
                (b'&', _) => TokenKind::Amp,
                (b'|', _) => TokenKind::Pipe,
                (b'^', _) => TokenKind::Caret,
                _ => {
                    return Err(Diagnostic::new(
                        DiagKind::ParseError,
                        Span::new(start, self.pos, line, col),
                        format!("unexpected character `{}`", c as char),
                    ));
                }
            };
            tokens.push(Token {
                kind,
                span: Span::new(start, self.pos, line, col),
            });
        }
        Ok(tokens)
    }
}
