use hax_lib as hax;

// C89 AST — hax-extractable.
// Uses fixed-size arrays and indices instead of Box/Vec for extractability.
// For M2 subset: int main() { <stmts> } with expressions.

pub const MAX_EXPR_NODES: usize = 256;
pub const MAX_STMTS: usize = 64;
pub const MAX_PARAMS: usize = 16;
pub const MAX_IDENT_LEN: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ident {
    pub offset: u32,
    pub len: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum TypeSpec {
    Void,
    Char,
    Short,
    Int,
    Long,
    Unsigned,
    Signed,
    Float,
    Double,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum UnaryOp {
    Neg,
    BitNot,
    LogNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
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
    LogAnd,
    LogOr,
}

/// Expression node index — points into an ExprArena.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExprId(pub u16);

/// Expressions stored in a flat arena for extractability.
#[derive(Debug, Clone, Copy)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum ExprNode {
    IntLit(i64),
    Var(Ident),
    Unary(UnaryOp, ExprId),
    Binary(BinOp, ExprId, ExprId),
}

#[derive(Debug)]
pub struct ExprArena {
    pub nodes: [ExprNode; MAX_EXPR_NODES],
    pub count: usize,
}

impl ExprArena {
    pub fn new() -> Self {
        ExprArena {
            nodes: [ExprNode::IntLit(0); MAX_EXPR_NODES],
            count: 0,
        }
    }

    pub fn alloc(&mut self, node: ExprNode) -> ExprId {
        let id = ExprId(self.count as u16);
        self.nodes[self.count] = node;
        self.count += 1;
        id
    }

    pub fn get(&self, id: ExprId) -> &ExprNode {
        &self.nodes[id.0 as usize]
    }
}

#[derive(Debug, Clone, Copy)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum Stmt {
    Return(ExprId),
    ExprStmt(ExprId),
    VarDecl {
        ty: TypeSpec,
        name: Ident,
        init: Option<ExprId>,
    },
    Assign {
        name: Ident,
        value: ExprId,
    },
    If {
        cond: ExprId,
        then_start: u16,
        then_count: u16,
        else_start: u16,
        else_count: u16,
    },
    While {
        cond: ExprId,
        body_start: u16,
        body_count: u16,
    },
}

#[derive(Debug)]
pub struct FuncDef {
    pub return_type: TypeSpec,
    pub name: Ident,
    pub stmts: Vec<Stmt>,
    pub exprs: ExprArena,
}

#[derive(Debug)]
pub struct TranslationUnit {
    pub functions: Vec<FuncDef>,
}
