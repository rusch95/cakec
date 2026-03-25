use hax_lib as hax;

use crate::ast::*;
use crate::ir::*;

// AST → IR lowering — hax-extractable core.
// Translates expressions to three-address code.

#[derive(Debug)]
pub struct LowerError {
    pub message: String,
}

struct LowerCtx<'a> {
    src: &'a [u8],
    func: IrFunc,
    // Simple name→vreg mapping for local variables (no HashMap for extractability)
    var_names: Vec<(u32, u16, VReg)>, // (offset, len, vreg)
}

impl<'a> LowerCtx<'a> {
    fn lookup_var(&self, name: Ident) -> Option<VReg> {
        let name_bytes = &self.src[name.offset as usize..(name.offset as usize + name.len as usize)];
        for &(off, len, vreg) in &self.var_names {
            let var_bytes = &self.src[off as usize..(off as usize + len as usize)];
            if name_bytes == var_bytes {
                return Some(vreg);
            }
        }
        None
    }

    fn define_var(&mut self, name: Ident, vreg: VReg) {
        // Check if already defined, update if so
        let name_bytes = &self.src[name.offset as usize..(name.offset as usize + name.len as usize)];
        for entry in &mut self.var_names {
            let var_bytes = &self.src[entry.0 as usize..(entry.0 as usize + entry.1 as usize)];
            if name_bytes == var_bytes {
                entry.2 = vreg;
                return;
            }
        }
        self.var_names.push((name.offset, name.len, vreg));
    }
}

#[hax_lib::lean::before("@[simp, spec]")]
fn lower_binop(op: BinOp) -> IrBinOp {
    match op {
        BinOp::Add => IrBinOp::Add,
        BinOp::Sub => IrBinOp::Sub,
        BinOp::Mul => IrBinOp::Mul,
        BinOp::Div => IrBinOp::Div,
        BinOp::Mod => IrBinOp::Mod,
        BinOp::BitAnd => IrBinOp::BitAnd,
        BinOp::BitOr => IrBinOp::BitOr,
        BinOp::BitXor => IrBinOp::BitXor,
        BinOp::Shl => IrBinOp::Shl,
        BinOp::Shr => IrBinOp::Shr,
        BinOp::Eq => IrBinOp::Eq,
        BinOp::Ne => IrBinOp::Ne,
        BinOp::Lt => IrBinOp::Lt,
        BinOp::Le => IrBinOp::Le,
        BinOp::Gt => IrBinOp::Gt,
        BinOp::Ge => IrBinOp::Ge,
        BinOp::LogAnd => IrBinOp::BitAnd, // simplified: non-short-circuit for now
        BinOp::LogOr => IrBinOp::BitOr,
    }
}

#[hax_lib::lean::before("@[simp, spec]")]
fn lower_unaryop(op: UnaryOp) -> IrUnaryOp {
    match op {
        UnaryOp::Neg => IrUnaryOp::Neg,
        UnaryOp::BitNot => IrUnaryOp::BitNot,
        UnaryOp::LogNot => IrUnaryOp::LogNot,
    }
}

fn lower_expr(
    ctx: &mut LowerCtx,
    arena: &ExprArena,
    id: ExprId,
) -> Result<VReg, LowerError> {
    match arena.get(id) {
        ExprNode::IntLit(val) => {
            let dst = ctx.func.alloc_vreg();
            ctx.func.emit(IrInstr::LoadImm(dst, *val));
            Ok(dst)
        }
        ExprNode::Var(name) => {
            match ctx.lookup_var(*name) {
                Some(vreg) => {
                    let dst = ctx.func.alloc_vreg();
                    ctx.func.emit(IrInstr::Copy(dst, vreg));
                    Ok(dst)
                }
                None => {
                    let name_str = std::str::from_utf8(
                        &ctx.src[name.offset as usize..(name.offset as usize + name.len as usize)]
                    ).unwrap_or("?");
                    Err(LowerError {
                        message: format!("undefined variable: {}", name_str),
                    })
                }
            }
        }
        ExprNode::Unary(op, inner) => {
            let src = lower_expr(ctx, arena, *inner)?;
            let dst = ctx.func.alloc_vreg();
            ctx.func.emit(IrInstr::UnaryOp(dst, lower_unaryop(*op), src));
            Ok(dst)
        }
        ExprNode::Binary(op, lhs, rhs) => {
            let l = lower_expr(ctx, arena, *lhs)?;
            let r = lower_expr(ctx, arena, *rhs)?;
            let dst = ctx.func.alloc_vreg();
            ctx.func.emit(IrInstr::BinOp(dst, lower_binop(*op), l, r));
            Ok(dst)
        }
    }
}

fn lower_stmt(ctx: &mut LowerCtx, arena: &ExprArena, stmt: &Stmt) -> Result<(), LowerError> {
    match stmt {
        Stmt::Return(expr) => {
            let val = lower_expr(ctx, arena, *expr)?;
            ctx.func.emit(IrInstr::Ret(val));
            Ok(())
        }
        Stmt::ExprStmt(expr) => {
            let _ = lower_expr(ctx, arena, *expr)?;
            Ok(())
        }
        Stmt::VarDecl { ty: _, name, init } => {
            let vreg = if let Some(init_expr) = init {
                lower_expr(ctx, arena, *init_expr)?
            } else {
                let v = ctx.func.alloc_vreg();
                ctx.func.emit(IrInstr::LoadImm(v, 0));
                v
            };
            ctx.define_var(*name, vreg);
            Ok(())
        }
        Stmt::Assign { name, value } => {
            let val = lower_expr(ctx, arena, *value)?;
            ctx.define_var(*name, val);
            Ok(())
        }
        Stmt::If { .. } | Stmt::While { .. } => Err(LowerError {
            message: "control flow not yet implemented".to_string(),
        }),
    }
}

pub fn lower_func(func: &FuncDef, src: &[u8]) -> Result<IrFunc, LowerError> {
    let mut ctx = LowerCtx {
        src,
        func: IrFunc::new(func.name.offset, func.name.len),
        var_names: Vec::new(),
    };

    for stmt in &func.stmts {
        lower_stmt(&mut ctx, &func.exprs, stmt)?;
    }

    Ok(ctx.func)
}

pub fn lower(tu: &TranslationUnit, src: &[u8]) -> Result<IrModule, LowerError> {
    let mut functions = Vec::new();
    for func in &tu.functions {
        functions.push(lower_func(func, src)?);
    }
    Ok(IrModule { functions })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::tokenize;
    use crate::parser::parse;

    fn lower_src(src: &str) -> IrModule {
        let tokens = tokenize(src.as_bytes()).unwrap();
        let tu = parse(src.as_bytes(), &tokens).unwrap();
        lower(&tu, src.as_bytes()).unwrap()
    }

    #[test]
    fn test_lower_return_42() {
        let module = lower_src("int main() { return 42; }");
        assert_eq!(module.functions.len(), 1);
        let func = &module.functions[0];
        assert_eq!(func.instrs.len(), 2); // LoadImm + Ret
        assert!(matches!(func.instrs[0], IrInstr::LoadImm(_, 42)));
        assert!(matches!(func.instrs[1], IrInstr::Ret(_)));
    }

    #[test]
    fn test_lower_arithmetic() {
        let module = lower_src("int main() { return 2 + 3; }");
        let func = &module.functions[0];
        // LoadImm(v0, 2), LoadImm(v1, 3), BinOp(v2, Add, v0, v1), Ret(v2)
        assert_eq!(func.instrs.len(), 4);
        assert!(matches!(func.instrs[2], IrInstr::BinOp(_, IrBinOp::Add, _, _)));
    }

    #[test]
    fn test_lower_var() {
        let module = lower_src("int main() { int x = 5; return x; }");
        let func = &module.functions[0];
        // LoadImm(v0, 5), Copy(v1, v0), Ret(v1)
        assert_eq!(func.instrs.len(), 3);
    }

    #[test]
    fn test_lower_var_reassign() {
        let module = lower_src("int main() { int x = 5; x = 10; return x; }");
        let func = &module.functions[0];
        // LoadImm(v0, 5), LoadImm(v1, 10), Copy(v2, v1), Ret(v2)
        assert_eq!(func.instrs.len(), 4);
    }
}
