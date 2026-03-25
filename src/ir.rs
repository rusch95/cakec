use hax_lib as hax;

// Flat IR for the compiler — hax-extractable.
// Three-address code with virtual registers.

pub const MAX_IR_INSTRS: usize = 1024;

/// Virtual register.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VReg(pub u16);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum IrBinOp {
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
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum IrUnaryOp {
    Neg,
    BitNot,
    LogNot,
}

#[derive(Debug, Clone, Copy)]
#[hax_lib::lean::before("@[simp, spec]")]
pub enum IrInstr {
    /// dst = immediate
    LoadImm(VReg, i64),
    /// dst = src
    Copy(VReg, VReg),
    /// dst = op(lhs, rhs)
    BinOp(VReg, IrBinOp, VReg, VReg),
    /// dst = op(src)
    UnaryOp(VReg, IrUnaryOp, VReg),
    /// return src
    Ret(VReg),
}

#[derive(Debug)]
pub struct IrFunc {
    pub name_offset: u32,
    pub name_len: u16,
    pub instrs: Vec<IrInstr>,
    pub next_vreg: u16,
}

impl IrFunc {
    pub fn new(name_offset: u32, name_len: u16) -> Self {
        IrFunc {
            name_offset,
            name_len,
            instrs: Vec::new(),
            next_vreg: 0,
        }
    }

    pub fn alloc_vreg(&mut self) -> VReg {
        let v = VReg(self.next_vreg);
        self.next_vreg += 1;
        v
    }

    pub fn emit(&mut self, instr: IrInstr) {
        self.instrs.push(instr);
    }
}

#[derive(Debug)]
pub struct IrModule {
    pub functions: Vec<IrFunc>,
}
