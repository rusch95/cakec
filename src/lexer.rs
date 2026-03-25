use hax_lib as hax;

use crate::token::{classify_keyword, Punct, Span, Token, TokenKind};

#[derive(Debug)]
pub struct LexError {
    pub offset: u32,
    pub message: &'static str,
}

// The lexer operates on a byte slice with a position cursor.
// hax-extractable: no String, no Vec in the core loop.

#[hax_lib::lean::before("@[simp, spec]")]
pub fn is_alpha(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[hax_lib::lean::before("@[simp, spec]")]
pub fn is_alnum(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

#[hax_lib::lean::before("@[simp, spec]")]
pub fn is_digit(b: u8) -> bool {
    b.is_ascii_digit()
}

#[hax_lib::lean::before("@[simp, spec]")]
pub fn is_whitespace(b: u8) -> bool {
    b == b' ' || b == b'\t' || b == b'\n' || b == b'\r'
}

/// Lex a single token from `src` starting at `pos`.
/// Returns (token, new_pos) or an error.
#[hax_lib::lean::before("@[simp, spec]")]
pub fn lex_one(src: &[u8], pos: usize) -> Result<(Token, usize), LexError> {
    let mut p = pos;

    // Skip whitespace and comments
    loop {
        if p >= src.len() {
            return Ok((
                Token {
                    kind: TokenKind::Eof,
                    span: Span {
                        offset: p as u32,
                        len: 0,
                    },
                },
                p,
            ));
        }
        if is_whitespace(src[p]) {
            p += 1;
            continue;
        }
        // Line comment (C99 extension, widely accepted)
        if p + 1 < src.len() && src[p] == b'/' && src[p + 1] == b'/' {
            p += 2;
            while p < src.len() && src[p] != b'\n' {
                p += 1;
            }
            continue;
        }
        // Block comment
        if p + 1 < src.len() && src[p] == b'/' && src[p + 1] == b'*' {
            p += 2;
            loop {
                if p + 1 >= src.len() {
                    return Err(LexError {
                        offset: pos as u32,
                        message: "unterminated block comment",
                    });
                }
                if src[p] == b'*' && src[p + 1] == b'/' {
                    p += 2;
                    break;
                }
                p += 1;
            }
            continue;
        }
        break;
    }

    let start = p;

    // Integer literal
    if is_digit(src[p]) {
        let mut val: i64 = 0;
        // Hex
        if src[p] == b'0' && p + 1 < src.len() && (src[p + 1] == b'x' || src[p + 1] == b'X') {
            p += 2;
            if p >= src.len() || !src[p].is_ascii_hexdigit() {
                return Err(LexError {
                    offset: start as u32,
                    message: "invalid hex literal",
                });
            }
            while p < src.len() && src[p].is_ascii_hexdigit() {
                let d = match src[p] {
                    b'0'..=b'9' => (src[p] - b'0') as i64,
                    b'a'..=b'f' => (src[p] - b'a' + 10) as i64,
                    b'A'..=b'F' => (src[p] - b'A' + 10) as i64,
                    _ => unreachable!(),
                };
                val = val.wrapping_mul(16).wrapping_add(d);
                p += 1;
            }
        // Octal
        } else if src[p] == b'0' {
            while p < src.len() && src[p] >= b'0' && src[p] <= b'7' {
                val = val.wrapping_mul(8).wrapping_add((src[p] - b'0') as i64);
                p += 1;
            }
        // Decimal
        } else {
            while p < src.len() && is_digit(src[p]) {
                val = val.wrapping_mul(10).wrapping_add((src[p] - b'0') as i64);
                p += 1;
            }
        }
        // Skip integer suffixes (u, l, ul, etc.)
        while p < src.len() && matches!(src[p], b'u' | b'U' | b'l' | b'L') {
            p += 1;
        }
        return Ok((
            Token {
                kind: TokenKind::IntLiteral(val),
                span: Span {
                    offset: start as u32,
                    len: (p - start) as u16,
                },
            },
            p,
        ));
    }

    // Identifier or keyword
    if is_alpha(src[p]) {
        while p < src.len() && is_alnum(src[p]) {
            p += 1;
        }
        let word = &src[start..p];
        let kind = match classify_keyword(word) {
            Some(kw) => TokenKind::Keyword(kw),
            None => TokenKind::Identifier,
        };
        return Ok((
            Token {
                kind,
                span: Span {
                    offset: start as u32,
                    len: (p - start) as u16,
                },
            },
            p,
        ));
    }

    // Punctuation — ordered by length (3-char, 2-char, 1-char)
    let remaining = src.len() - p;

    // 3-char
    if remaining >= 3 {
        let tri = [src[p], src[p + 1], src[p + 2]];
        let punct3 = match &tri {
            b"..." => Some(Punct::Ellipsis),
            b"<<=" => Some(Punct::LessLessEq),
            b">>=" => Some(Punct::GreaterGreaterEq),
            _ => None,
        };
        if let Some(pct) = punct3 {
            return Ok((
                Token {
                    kind: TokenKind::Punct(pct),
                    span: Span {
                        offset: start as u32,
                        len: 3,
                    },
                },
                p + 3,
            ));
        }
    }

    // 2-char
    if remaining >= 2 {
        let di = [src[p], src[p + 1]];
        let punct2 = match &di {
            b"++" => Some(Punct::PlusPlus),
            b"--" => Some(Punct::MinusMinus),
            b"->" => Some(Punct::Arrow),
            b"<=" => Some(Punct::LessEq),
            b">=" => Some(Punct::GreaterEq),
            b"==" => Some(Punct::EqEq),
            b"!=" => Some(Punct::BangEq),
            b"&&" => Some(Punct::AmpAmp),
            b"||" => Some(Punct::PipePipe),
            b"<<" => Some(Punct::LessLess),
            b">>" => Some(Punct::GreaterGreater),
            b"+=" => Some(Punct::PlusEq),
            b"-=" => Some(Punct::MinusEq),
            b"*=" => Some(Punct::StarEq),
            b"/=" => Some(Punct::SlashEq),
            b"%=" => Some(Punct::PercentEq),
            b"&=" => Some(Punct::AmpEq),
            b"|=" => Some(Punct::PipeEq),
            b"^=" => Some(Punct::CaretEq),
            _ => None,
        };
        if let Some(pct) = punct2 {
            return Ok((
                Token {
                    kind: TokenKind::Punct(pct),
                    span: Span {
                        offset: start as u32,
                        len: 2,
                    },
                },
                p + 2,
            ));
        }
    }

    // 1-char
    let punct1 = match src[p] {
        b'(' => Some(Punct::LParen),
        b')' => Some(Punct::RParen),
        b'{' => Some(Punct::LBrace),
        b'}' => Some(Punct::RBrace),
        b'[' => Some(Punct::LBracket),
        b']' => Some(Punct::RBracket),
        b';' => Some(Punct::Semicolon),
        b',' => Some(Punct::Comma),
        b'.' => Some(Punct::Dot),
        b'~' => Some(Punct::Tilde),
        b'?' => Some(Punct::Question),
        b':' => Some(Punct::Colon),
        b'+' => Some(Punct::Plus),
        b'-' => Some(Punct::Minus),
        b'*' => Some(Punct::Star),
        b'/' => Some(Punct::Slash),
        b'%' => Some(Punct::Percent),
        b'&' => Some(Punct::Amp),
        b'|' => Some(Punct::Pipe),
        b'^' => Some(Punct::Caret),
        b'<' => Some(Punct::Less),
        b'>' => Some(Punct::Greater),
        b'!' => Some(Punct::Bang),
        b'=' => Some(Punct::Eq),
        _ => None,
    };

    match punct1 {
        Some(pct) => Ok((
            Token {
                kind: TokenKind::Punct(pct),
                span: Span {
                    offset: start as u32,
                    len: 1,
                },
            },
            p + 1,
        )),
        None => Err(LexError {
            offset: p as u32,
            message: "unexpected character",
        }),
    }
}

// Tokenize an entire source buffer. Returns a Vec (non-extractable wrapper
// around the extractable lex_one core).
pub fn tokenize(src: &[u8]) -> Result<Vec<Token>, LexError> {
    let mut tokens = Vec::new();
    let mut pos = 0;
    loop {
        let (tok, new_pos) = lex_one(src, pos)?;
        if tok.kind == TokenKind::Eof {
            tokens.push(tok);
            return Ok(tokens);
        }
        tokens.push(tok);
        pos = new_pos;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::token::{Keyword, Punct, TokenKind};

    fn kinds(src: &str) -> Vec<TokenKind> {
        let tokens = tokenize(src.as_bytes()).unwrap();
        tokens.iter().map(|t| t.kind).collect()
    }

    #[test]
    fn test_return_42() {
        let k = kinds("return 42;");
        assert_eq!(
            k,
            vec![
                TokenKind::Keyword(Keyword::Return),
                TokenKind::IntLiteral(42),
                TokenKind::Punct(Punct::Semicolon),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn test_all_c89_keywords() {
        let all = [
            "auto", "break", "case", "char", "const", "continue", "default", "do", "double",
            "else", "enum", "extern", "float", "for", "goto", "if", "int", "long", "register",
            "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
            "union", "unsigned", "void", "volatile", "while",
        ];
        for kw in all {
            let tokens = tokenize(kw.as_bytes()).unwrap();
            assert!(
                matches!(tokens[0].kind, TokenKind::Keyword(_)),
                "{kw} not recognized as keyword"
            );
        }
    }

    #[test]
    fn test_identifiers() {
        let k = kinds("foo bar_baz _x");
        assert_eq!(
            k,
            vec![
                TokenKind::Identifier,
                TokenKind::Identifier,
                TokenKind::Identifier,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn test_hex_octal() {
        let k = kinds("0xff 077 0");
        assert_eq!(
            k,
            vec![
                TokenKind::IntLiteral(255),
                TokenKind::IntLiteral(63),
                TokenKind::IntLiteral(0),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn test_operators() {
        let k = kinds("+ - * / % << >> == != <= >= && || ++ -- -> ...");
        assert_eq!(k.len(), 17); // 16 operators + Eof
        assert_eq!(k[0], TokenKind::Punct(Punct::Plus));
        assert_eq!(k[5], TokenKind::Punct(Punct::LessLess));
        assert_eq!(k[13], TokenKind::Punct(Punct::PlusPlus));
        assert_eq!(k[15], TokenKind::Punct(Punct::Ellipsis));
    }

    #[test]
    fn test_comments() {
        let k = kinds("42 /* comment */ 7 // line\n 3");
        assert_eq!(
            k,
            vec![
                TokenKind::IntLiteral(42),
                TokenKind::IntLiteral(7),
                TokenKind::IntLiteral(3),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn test_int_main_return() {
        let k = kinds("int main() { return 0; }");
        assert_eq!(
            k,
            vec![
                TokenKind::Keyword(Keyword::Int),
                TokenKind::Identifier, // main
                TokenKind::Punct(Punct::LParen),
                TokenKind::Punct(Punct::RParen),
                TokenKind::Punct(Punct::LBrace),
                TokenKind::Keyword(Keyword::Return),
                TokenKind::IntLiteral(0),
                TokenKind::Punct(Punct::Semicolon),
                TokenKind::Punct(Punct::RBrace),
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn test_empty_input() {
        let k = kinds("");
        assert_eq!(k, vec![TokenKind::Eof]);
    }

    #[test]
    fn test_unterminated_comment() {
        let result = tokenize(b"/* oops");
        assert!(result.is_err());
    }
}
