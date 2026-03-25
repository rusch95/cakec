use hax_lib as hax;

// C89 token types — hax-extractable for Lean verification.
// No String, no Vec in the core types.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum Keyword {
    Auto,
    Break,
    Case,
    Char,
    Const,
    Continue,
    Default,
    Do,
    Double,
    Else,
    Enum,
    Extern,
    Float,
    For,
    Goto,
    If,
    Int,
    Long,
    Register,
    Return,
    Short,
    Signed,
    Sizeof,
    Static,
    Struct,
    Switch,
    Typedef,
    Union,
    Unsigned,
    Void,
    Volatile,
    While,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum Punct {
    // Single-char
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Semicolon,
    Comma,
    Dot,
    Tilde,
    Question,
    Colon,

    // Arithmetic
    Plus,
    Minus,
    Star,
    Slash,
    Percent,

    // Bitwise
    Amp,
    Pipe,
    Caret,

    // Relational
    Less,
    Greater,
    LessEq,
    GreaterEq,
    EqEq,
    BangEq,

    // Logical
    AmpAmp,
    PipePipe,
    Bang,

    // Assignment
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    LessLessEq,
    GreaterGreaterEq,

    // Shift
    LessLess,
    GreaterGreater,

    // Misc
    Arrow,
    PlusPlus,
    MinusMinus,
    Ellipsis,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum TokenKind {
    Keyword(Keyword),
    Punct(Punct),
    IntLiteral(i64),
    Identifier,
    Eof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub offset: u32,
    pub len: u16,
}

#[derive(Debug, Clone, Copy)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

// Keyword lookup — fixed-size, no HashMap.
#[hax_lib::lean::before("@[simp, spec]")]
pub fn classify_keyword(s: &[u8]) -> Option<Keyword> {
    match s {
        b"auto" => Some(Keyword::Auto),
        b"break" => Some(Keyword::Break),
        b"case" => Some(Keyword::Case),
        b"char" => Some(Keyword::Char),
        b"const" => Some(Keyword::Const),
        b"continue" => Some(Keyword::Continue),
        b"default" => Some(Keyword::Default),
        b"do" => Some(Keyword::Do),
        b"double" => Some(Keyword::Double),
        b"else" => Some(Keyword::Else),
        b"enum" => Some(Keyword::Enum),
        b"extern" => Some(Keyword::Extern),
        b"float" => Some(Keyword::Float),
        b"for" => Some(Keyword::For),
        b"goto" => Some(Keyword::Goto),
        b"if" => Some(Keyword::If),
        b"int" => Some(Keyword::Int),
        b"long" => Some(Keyword::Long),
        b"register" => Some(Keyword::Register),
        b"return" => Some(Keyword::Return),
        b"short" => Some(Keyword::Short),
        b"signed" => Some(Keyword::Signed),
        b"sizeof" => Some(Keyword::Sizeof),
        b"static" => Some(Keyword::Static),
        b"struct" => Some(Keyword::Struct),
        b"switch" => Some(Keyword::Switch),
        b"typedef" => Some(Keyword::Typedef),
        b"union" => Some(Keyword::Union),
        b"unsigned" => Some(Keyword::Unsigned),
        b"void" => Some(Keyword::Void),
        b"volatile" => Some(Keyword::Volatile),
        b"while" => Some(Keyword::While),
        _ => None,
    }
}

impl Keyword {
    pub fn as_str(self) -> &'static str {
        match self {
            Keyword::Auto => "auto",
            Keyword::Break => "break",
            Keyword::Case => "case",
            Keyword::Char => "char",
            Keyword::Const => "const",
            Keyword::Continue => "continue",
            Keyword::Default => "default",
            Keyword::Do => "do",
            Keyword::Double => "double",
            Keyword::Else => "else",
            Keyword::Enum => "enum",
            Keyword::Extern => "extern",
            Keyword::Float => "float",
            Keyword::For => "for",
            Keyword::Goto => "goto",
            Keyword::If => "if",
            Keyword::Int => "int",
            Keyword::Long => "long",
            Keyword::Register => "register",
            Keyword::Return => "return",
            Keyword::Short => "short",
            Keyword::Signed => "signed",
            Keyword::Sizeof => "sizeof",
            Keyword::Static => "static",
            Keyword::Struct => "struct",
            Keyword::Switch => "switch",
            Keyword::Typedef => "typedef",
            Keyword::Union => "union",
            Keyword::Unsigned => "unsigned",
            Keyword::Void => "void",
            Keyword::Volatile => "volatile",
            Keyword::While => "while",
        }
    }
}
