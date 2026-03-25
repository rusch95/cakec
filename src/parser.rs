use crate::ast::*;
use crate::token::*;

#[derive(Debug)]
pub struct ParseError {
    pub offset: u32,
    pub message: String,
}

pub struct Parser<'a> {
    tokens: &'a [Token],
    src: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    pub fn new(tokens: &'a [Token], src: &'a [u8]) -> Self {
        Parser {
            tokens,
            src,
            pos: 0,
        }
    }

    fn peek(&self) -> TokenKind {
        self.tokens[self.pos].kind
    }

    fn advance(&mut self) -> Token {
        let tok = self.tokens[self.pos];
        if tok.kind != TokenKind::Eof {
            self.pos += 1;
        }
        tok
    }

    fn expect_punct(&mut self, expected: Punct) -> Result<Token, ParseError> {
        let tok = self.tokens[self.pos];
        if tok.kind == TokenKind::Punct(expected) {
            self.advance();
            Ok(tok)
        } else {
            Err(ParseError {
                offset: tok.span.offset,
                message: format!("expected '{:?}', got {:?}", expected, tok.kind),
            })
        }
    }

    fn expect_keyword(&mut self, expected: Keyword) -> Result<Token, ParseError> {
        let tok = self.tokens[self.pos];
        if tok.kind == TokenKind::Keyword(expected) {
            self.advance();
            Ok(tok)
        } else {
            Err(ParseError {
                offset: tok.span.offset,
                message: format!("expected '{:?}', got {:?}", expected, tok.kind),
            })
        }
    }

    fn expect_ident(&mut self) -> Result<Ident, ParseError> {
        let tok = self.tokens[self.pos];
        if tok.kind == TokenKind::Identifier {
            self.advance();
            Ok(Ident {
                offset: tok.span.offset,
                len: tok.span.len,
            })
        } else {
            Err(ParseError {
                offset: tok.span.offset,
                message: format!("expected identifier, got {:?}", tok.kind),
            })
        }
    }

    fn ident_str(&self, id: Ident) -> &'a str {
        let start = id.offset as usize;
        let end = start + id.len as usize;
        std::str::from_utf8(&self.src[start..end]).unwrap()
    }

    // Expression parsing — precedence climbing (Pratt parser)

    fn parse_expr(&mut self, arena: &mut ExprArena) -> Result<ExprId, ParseError> {
        self.parse_expr_bp(arena, 0)
    }

    fn parse_expr_bp(
        &mut self,
        arena: &mut ExprArena,
        min_bp: u8,
    ) -> Result<ExprId, ParseError> {
        // Prefix
        let mut lhs = match self.peek() {
            TokenKind::IntLiteral(val) => {
                self.advance();
                arena.alloc(ExprNode::IntLit(val))
            }
            TokenKind::Identifier => {
                let ident = self.expect_ident()?;
                arena.alloc(ExprNode::Var(ident))
            }
            TokenKind::Punct(Punct::LParen) => {
                self.advance();
                let expr = self.parse_expr(arena)?;
                self.expect_punct(Punct::RParen)?;
                expr
            }
            TokenKind::Punct(Punct::Minus) => {
                self.advance();
                let operand = self.parse_expr_bp(arena, 14)?; // unary precedence
                arena.alloc(ExprNode::Unary(UnaryOp::Neg, operand))
            }
            TokenKind::Punct(Punct::Tilde) => {
                self.advance();
                let operand = self.parse_expr_bp(arena, 14)?;
                arena.alloc(ExprNode::Unary(UnaryOp::BitNot, operand))
            }
            TokenKind::Punct(Punct::Bang) => {
                self.advance();
                let operand = self.parse_expr_bp(arena, 14)?;
                arena.alloc(ExprNode::Unary(UnaryOp::LogNot, operand))
            }
            _ => {
                let tok = self.tokens[self.pos];
                return Err(ParseError {
                    offset: tok.span.offset,
                    message: format!("expected expression, got {:?}", tok.kind),
                });
            }
        };

        // Infix — precedence climbing
        loop {
            let (op, bp) = match self.peek() {
                TokenKind::Punct(Punct::PipePipe) => (BinOp::LogOr, (2, 3)),
                TokenKind::Punct(Punct::AmpAmp) => (BinOp::LogAnd, (4, 5)),
                TokenKind::Punct(Punct::Pipe) => (BinOp::BitOr, (6, 7)),
                TokenKind::Punct(Punct::Caret) => (BinOp::BitXor, (8, 9)),
                TokenKind::Punct(Punct::Amp) => (BinOp::BitAnd, (10, 11)),
                TokenKind::Punct(Punct::EqEq) => (BinOp::Eq, (12, 13)),
                TokenKind::Punct(Punct::BangEq) => (BinOp::Ne, (12, 13)),
                TokenKind::Punct(Punct::Less) => (BinOp::Lt, (14, 15)),
                TokenKind::Punct(Punct::LessEq) => (BinOp::Le, (14, 15)),
                TokenKind::Punct(Punct::Greater) => (BinOp::Gt, (14, 15)),
                TokenKind::Punct(Punct::GreaterEq) => (BinOp::Ge, (14, 15)),
                TokenKind::Punct(Punct::LessLess) => (BinOp::Shl, (16, 17)),
                TokenKind::Punct(Punct::GreaterGreater) => (BinOp::Shr, (16, 17)),
                TokenKind::Punct(Punct::Plus) => (BinOp::Add, (18, 19)),
                TokenKind::Punct(Punct::Minus) => (BinOp::Sub, (18, 19)),
                TokenKind::Punct(Punct::Star) => (BinOp::Mul, (20, 21)),
                TokenKind::Punct(Punct::Slash) => (BinOp::Div, (20, 21)),
                TokenKind::Punct(Punct::Percent) => (BinOp::Mod, (20, 21)),
                _ => break,
            };

            let (l_bp, _r_bp) = bp;
            if l_bp < min_bp {
                break;
            }

            self.advance();
            let rhs = self.parse_expr_bp(arena, bp.1)?;
            lhs = arena.alloc(ExprNode::Binary(op, lhs, rhs));
        }

        Ok(lhs)
    }

    // Statement parsing

    fn parse_type_spec(&mut self) -> Result<TypeSpec, ParseError> {
        match self.peek() {
            TokenKind::Keyword(Keyword::Void) => { self.advance(); Ok(TypeSpec::Void) }
            TokenKind::Keyword(Keyword::Char) => { self.advance(); Ok(TypeSpec::Char) }
            TokenKind::Keyword(Keyword::Short) => { self.advance(); Ok(TypeSpec::Short) }
            TokenKind::Keyword(Keyword::Int) => { self.advance(); Ok(TypeSpec::Int) }
            TokenKind::Keyword(Keyword::Long) => { self.advance(); Ok(TypeSpec::Long) }
            TokenKind::Keyword(Keyword::Unsigned) => { self.advance(); Ok(TypeSpec::Unsigned) }
            TokenKind::Keyword(Keyword::Signed) => { self.advance(); Ok(TypeSpec::Signed) }
            TokenKind::Keyword(Keyword::Float) => { self.advance(); Ok(TypeSpec::Float) }
            TokenKind::Keyword(Keyword::Double) => { self.advance(); Ok(TypeSpec::Double) }
            _ => {
                let tok = self.tokens[self.pos];
                Err(ParseError {
                    offset: tok.span.offset,
                    message: format!("expected type specifier, got {:?}", tok.kind),
                })
            }
        }
    }

    fn is_type_keyword(&self) -> bool {
        matches!(
            self.peek(),
            TokenKind::Keyword(Keyword::Void)
                | TokenKind::Keyword(Keyword::Char)
                | TokenKind::Keyword(Keyword::Short)
                | TokenKind::Keyword(Keyword::Int)
                | TokenKind::Keyword(Keyword::Long)
                | TokenKind::Keyword(Keyword::Unsigned)
                | TokenKind::Keyword(Keyword::Signed)
                | TokenKind::Keyword(Keyword::Float)
                | TokenKind::Keyword(Keyword::Double)
        )
    }

    fn parse_stmt(&mut self, arena: &mut ExprArena) -> Result<Stmt, ParseError> {
        match self.peek() {
            TokenKind::Keyword(Keyword::Return) => {
                self.advance();
                let expr = self.parse_expr(arena)?;
                self.expect_punct(Punct::Semicolon)?;
                Ok(Stmt::Return(expr))
            }
            _ if self.is_type_keyword() => {
                let ty = self.parse_type_spec()?;
                let name = self.expect_ident()?;
                let init = if self.peek() == TokenKind::Punct(Punct::Eq) {
                    self.advance();
                    Some(self.parse_expr(arena)?)
                } else {
                    None
                };
                self.expect_punct(Punct::Semicolon)?;
                Ok(Stmt::VarDecl { ty, name, init })
            }
            TokenKind::Keyword(Keyword::If) => {
                self.advance();
                self.expect_punct(Punct::LParen)?;
                let cond = self.parse_expr(arena)?;
                self.expect_punct(Punct::RParen)?;
                // For now, only block-style if
                // We'll store sub-statements inline via indices
                // Simplified: parse single stmt or block
                Err(ParseError {
                    offset: self.tokens[self.pos].span.offset,
                    message: "if/else not yet implemented in M2".to_string(),
                })
            }
            TokenKind::Keyword(Keyword::While) => {
                self.advance();
                Err(ParseError {
                    offset: self.tokens[self.pos].span.offset,
                    message: "while not yet implemented in M2".to_string(),
                })
            }
            TokenKind::Identifier => {
                // Could be assignment: ident = expr;
                // or expression statement
                let save_pos = self.pos;
                let ident = self.expect_ident()?;
                if self.peek() == TokenKind::Punct(Punct::Eq) {
                    self.advance();
                    let value = self.parse_expr(arena)?;
                    self.expect_punct(Punct::Semicolon)?;
                    Ok(Stmt::Assign {
                        name: ident,
                        value,
                    })
                } else {
                    // Rewind and parse as expression statement
                    self.pos = save_pos;
                    let expr = self.parse_expr(arena)?;
                    self.expect_punct(Punct::Semicolon)?;
                    Ok(Stmt::ExprStmt(expr))
                }
            }
            _ => {
                let expr = self.parse_expr(arena)?;
                self.expect_punct(Punct::Semicolon)?;
                Ok(Stmt::ExprStmt(expr))
            }
        }
    }

    fn parse_block(&mut self, arena: &mut ExprArena) -> Result<Vec<Stmt>, ParseError> {
        self.expect_punct(Punct::LBrace)?;
        let mut stmts = Vec::new();
        while self.peek() != TokenKind::Punct(Punct::RBrace) && self.peek() != TokenKind::Eof {
            stmts.push(self.parse_stmt(arena)?);
        }
        self.expect_punct(Punct::RBrace)?;
        Ok(stmts)
    }

    fn parse_func_def(&mut self) -> Result<FuncDef, ParseError> {
        let return_type = self.parse_type_spec()?;
        let name = self.expect_ident()?;
        self.expect_punct(Punct::LParen)?;
        // For M2: no parameters
        self.expect_punct(Punct::RParen)?;

        let mut exprs = ExprArena::new();
        let stmts = self.parse_block(&mut exprs)?;

        Ok(FuncDef {
            return_type,
            name,
            stmts,
            exprs,
        })
    }

    pub fn parse_translation_unit(&mut self) -> Result<TranslationUnit, ParseError> {
        let mut functions = Vec::new();
        while self.peek() != TokenKind::Eof {
            functions.push(self.parse_func_def()?);
        }
        Ok(TranslationUnit { functions })
    }
}

pub fn parse(src: &[u8], tokens: &[Token]) -> Result<TranslationUnit, ParseError> {
    let mut parser = Parser::new(tokens, src);
    parser.parse_translation_unit()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::tokenize;

    fn parse_src(src: &str) -> TranslationUnit {
        let tokens = tokenize(src.as_bytes()).unwrap();
        parse(src.as_bytes(), &tokens).unwrap()
    }

    fn parse_expr_src(src: &str) -> (ExprArena, ExprId) {
        // Wrap in a function to parse
        let full = format!("int f() {{ return {src}; }}");
        let tu = parse_src(&full);
        let func = &tu.functions[0];
        match func.stmts[0] {
            Stmt::Return(id) => {
                // We can't move exprs out, but we can verify the structure
                (ExprArena::new(), id) // placeholder
            }
            _ => panic!("expected return statement"),
        }
    }

    #[test]
    fn test_return_42() {
        let tu = parse_src("int main() { return 42; }");
        assert_eq!(tu.functions.len(), 1);
        let func = &tu.functions[0];
        assert_eq!(func.return_type, TypeSpec::Int);
        assert_eq!(func.stmts.len(), 1);
        match func.stmts[0] {
            Stmt::Return(id) => {
                assert!(matches!(func.exprs.get(id), ExprNode::IntLit(42)));
            }
            _ => panic!("expected return"),
        }
    }

    #[test]
    fn test_binary_expr() {
        let tu = parse_src("int main() { return 2 + 3 * 4; }");
        let func = &tu.functions[0];
        match func.stmts[0] {
            Stmt::Return(id) => {
                // Should be Add(2, Mul(3, 4)) — mul has higher precedence
                match func.exprs.get(id) {
                    ExprNode::Binary(BinOp::Add, lhs, rhs) => {
                        assert!(matches!(func.exprs.get(*lhs), ExprNode::IntLit(2)));
                        match func.exprs.get(*rhs) {
                            ExprNode::Binary(BinOp::Mul, a, b) => {
                                assert!(matches!(func.exprs.get(*a), ExprNode::IntLit(3)));
                                assert!(matches!(func.exprs.get(*b), ExprNode::IntLit(4)));
                            }
                            _ => panic!("expected mul"),
                        }
                    }
                    _ => panic!("expected add"),
                }
            }
            _ => panic!("expected return"),
        }
    }

    #[test]
    fn test_precedence_parens() {
        let tu = parse_src("int main() { return (2 + 3) * 4; }");
        let func = &tu.functions[0];
        match func.stmts[0] {
            Stmt::Return(id) => {
                match func.exprs.get(id) {
                    ExprNode::Binary(BinOp::Mul, lhs, rhs) => {
                        match func.exprs.get(*lhs) {
                            ExprNode::Binary(BinOp::Add, _, _) => {}
                            _ => panic!("expected add inside parens"),
                        }
                        assert!(matches!(func.exprs.get(*rhs), ExprNode::IntLit(4)));
                    }
                    _ => panic!("expected mul"),
                }
            }
            _ => panic!("expected return"),
        }
    }

    #[test]
    fn test_unary_neg() {
        let tu = parse_src("int main() { return -42; }");
        let func = &tu.functions[0];
        match func.stmts[0] {
            Stmt::Return(id) => {
                match func.exprs.get(id) {
                    ExprNode::Unary(UnaryOp::Neg, inner) => {
                        assert!(matches!(func.exprs.get(*inner), ExprNode::IntLit(42)));
                    }
                    _ => panic!("expected neg"),
                }
            }
            _ => panic!("expected return"),
        }
    }

    #[test]
    fn test_var_decl_and_assign() {
        let tu = parse_src("int main() { int x = 5; x = 10; return x; }");
        let func = &tu.functions[0];
        assert_eq!(func.stmts.len(), 3);
        assert!(matches!(func.stmts[0], Stmt::VarDecl { .. }));
        assert!(matches!(func.stmts[1], Stmt::Assign { .. }));
        assert!(matches!(func.stmts[2], Stmt::Return(_)));
    }

    #[test]
    fn test_multiple_operators() {
        let tu = parse_src("int main() { return 1 + 2 - 3; }");
        let func = &tu.functions[0];
        match func.stmts[0] {
            Stmt::Return(id) => {
                // Left-associative: (1 + 2) - 3
                match func.exprs.get(id) {
                    ExprNode::Binary(BinOp::Sub, lhs, rhs) => {
                        assert!(matches!(func.exprs.get(*rhs), ExprNode::IntLit(3)));
                        match func.exprs.get(*lhs) {
                            ExprNode::Binary(BinOp::Add, a, b) => {
                                assert!(matches!(func.exprs.get(*a), ExprNode::IntLit(1)));
                                assert!(matches!(func.exprs.get(*b), ExprNode::IntLit(2)));
                            }
                            _ => panic!("expected add"),
                        }
                    }
                    _ => panic!("expected sub"),
                }
            }
            _ => panic!("expected return"),
        }
    }

    #[test]
    fn test_comparison_and_logical() {
        let tu = parse_src("int main() { return 1 < 2 && 3 > 4; }");
        let func = &tu.functions[0];
        match func.stmts[0] {
            Stmt::Return(id) => {
                // && has lower precedence than <, >
                assert!(matches!(
                    func.exprs.get(id),
                    ExprNode::Binary(BinOp::LogAnd, _, _)
                ));
            }
            _ => panic!("expected return"),
        }
    }
}
