use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

impl Span {
    pub fn new(start: usize, end: usize, line: usize, col: usize) -> Self {
        Self {
            start,
            end,
            line,
            col,
        }
    }

    pub fn merge(self, other: Span) -> Span {
        Span {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
            line: self.line,
            col: self.col,
        }
    }
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub kind: DiagKind,
    pub span: Span,
    pub message: String,
    pub note: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagKind {
    ParseError,
    TypeError,
    BorrowError,
    EffectError,
    UnderpromiseError,
    VerificationError,
}

impl fmt::Display for DiagKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DiagKind::ParseError => write!(f, "parse error"),
            DiagKind::TypeError => write!(f, "type error"),
            DiagKind::BorrowError => write!(f, "borrow error"),
            DiagKind::EffectError => write!(f, "effect error"),
            DiagKind::UnderpromiseError => write!(f, "underpromise error"),
            DiagKind::VerificationError => write!(f, "verification error"),
        }
    }
}

impl Diagnostic {
    pub fn new(kind: DiagKind, span: Span, message: impl Into<String>) -> Self {
        Self {
            kind,
            span,
            message: message.into(),
            note: None,
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }

    pub fn render_with_source(&self, filename: &str, src: &str) -> String {
        let mut out = format!("error[{}]: {}\n", self.kind, self.message);
        let line_num = self.span.line.max(1);
        let col_num = self.span.col.max(1);
        let gutter_width = line_num.to_string().len();
        out.push_str(&format!(
            "{}--> {}:{}:{}\n",
            " ".repeat(gutter_width),
            filename,
            line_num,
            col_num
        ));
        if let Some(line_text) = src.lines().nth(line_num - 1) {
            let pad = " ".repeat(gutter_width);
            out.push_str(&format!("{} |\n", pad));
            out.push_str(&format!("{} | {}\n", line_num, line_text));
            let caret_pad = " ".repeat(col_num.saturating_sub(1));
            let span_len = if self.span.end > self.span.start {
                let raw = self.span.end - self.span.start;
                let max_on_line = line_text.len().saturating_sub(col_num.saturating_sub(1));
                raw.min(max_on_line).max(1)
            } else {
                1
            };
            let carets = "^".repeat(span_len);
            out.push_str(&format!("{} | {}{}\n", pad, caret_pad, carets));
        }
        if let Some(note) = &self.note {
            out.push_str(&format!("{} = note: {}\n", " ".repeat(gutter_width), note));
        }
        out
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] at {}: {}", self.kind, self.span, self.message)?;
        if let Some(note) = &self.note {
            write!(f, "\n  note: {}", note)?;
        }
        Ok(())
    }
}
