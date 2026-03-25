/-
  CakeC — IR Semantics Specification

  Defines the semantics of the compiler's intermediate representation:
  three-address code with virtual registers.
-/
import Grammar
import Semantics

-- ============================================================================
-- IR types
-- ============================================================================

abbrev VReg := Nat

inductive IrBinOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor | shl | shr
  | eq_ | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

inductive IrUnaryOp where
  | neg | bitNot | logNot
  deriving DecidableEq, Repr

inductive IrInstr where
  | loadImm (dst : VReg) (val : Int)
  | copy (dst src : VReg)
  | binOp (dst : VReg) (op : IrBinOp) (lhs rhs : VReg)
  | unaryOp (dst : VReg) (op : IrUnaryOp) (src : VReg)
  | ret (src : VReg)
  deriving Repr

structure IrFunc where
  nameIdx : Nat
  instrs : List IrInstr
  deriving Repr

-- ============================================================================
-- Register file
-- ============================================================================

def RegFile := Nat → Option Int

def emptyRegFile : RegFile := fun _ => none

def regRead (rf : RegFile) (r : VReg) : Option Int := rf r

def regWrite (rf : RegFile) (r : VReg) (v : Int) : RegFile :=
  fun n => if n = r then some v else rf n

theorem regWrite_read_same (rf : RegFile) (r : VReg) (v : Int) :
    regRead (regWrite rf r v) r = some v := by
  simp [regRead, regWrite]

theorem regWrite_read_other (rf : RegFile) (r other : VReg) (v : Int)
    (h : other ≠ r) :
    regRead (regWrite rf r v) other = regRead rf other := by
  simp [regRead, regWrite, h]

-- ============================================================================
-- IR operation semantics (over Int)
-- ============================================================================

def evalIrBinOp (op : IrBinOp) (l r : Int) : Option Int :=
  match op with
  | .add => some (l + r)
  | .sub => some (l - r)
  | .mul => some (l * r)
  | .div => if r = 0 then none else some (l / r)
  | .mod => if r = 0 then none else some (l % r)
  | .bitAnd => some (intBitAnd l r)
  | .bitOr  => some (intBitOr l r)
  | .bitXor => some (intBitXor l r)
  | .shl => some (l <<< r.toNat)
  | .shr => some (l >>> r.toNat)
  | .eq_ => some (if l = r then 1 else 0)
  | .ne  => some (if l ≠ r then 1 else 0)
  | .lt  => some (if l < r then 1 else 0)
  | .le  => some (if l ≤ r then 1 else 0)
  | .gt  => some (if l > r then 1 else 0)
  | .ge  => some (if l ≥ r then 1 else 0)

def evalIrUnaryOp (op : IrUnaryOp) (v : Int) : Int :=
  match op with
  | .neg    => -v
  | .bitNot => intBitNot v
  | .logNot => if v = 0 then 1 else 0

-- ============================================================================
-- IR execution (small-step)
-- ============================================================================

inductive IrStepResult where
  | next (rf : RegFile)
  | returned (val : Int)
  | stuck

def stepIr (rf : RegFile) : IrInstr → IrStepResult
  | .loadImm dst val => .next (regWrite rf dst val)
  | .copy dst src =>
    match regRead rf src with
    | some v => .next (regWrite rf dst v)
    | none => .stuck
  | .binOp dst op lhs rhs =>
    match regRead rf lhs, regRead rf rhs with
    | some l, some r =>
      match evalIrBinOp op l r with
      | some v => .next (regWrite rf dst v)
      | none => .stuck
    | _, _ => .stuck
  | .unaryOp dst op src =>
    match regRead rf src with
    | some v => .next (regWrite rf dst (evalIrUnaryOp op v))
    | none => .stuck
  | .ret src =>
    match regRead rf src with
    | some v => .returned v
    | none => .stuck

def runIr (rf : RegFile) : List IrInstr → IrStepResult
  | [] => .next rf
  | i :: rest =>
    match stepIr rf i with
    | .next rf' => runIr rf' rest
    | .returned v => .returned v
    | .stuck => .stuck

def evalIrFunc (f : IrFunc) : Option Int :=
  match runIr emptyRegFile f.instrs with
  | .returned v => some v
  | _ => none

-- ============================================================================
-- IR execution properties
-- ============================================================================

theorem loadImm_ret (v : Int) :
    evalIrFunc { nameIdx := 0, instrs := [.loadImm 0 v, .ret 0] }
    = some v := by
  simp [evalIrFunc, runIr, stepIr, regWrite, regRead]

-- ============================================================================
-- Correspondence between C89 and IR operations
-- ============================================================================

def c89ToIrBinOp : C89BinOp → Option IrBinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | .mod => some .mod
  | .bitAnd => some .bitAnd
  | .bitOr  => some .bitOr
  | .bitXor => some .bitXor
  | .shl => some .shl
  | .shr => some .shr
  | .eq_ => some .eq_
  | .ne  => some .ne
  | .lt  => some .lt
  | .le  => some .le
  | .gt  => some .gt
  | .ge  => some .ge
  | .logAnd => none  -- becomes control flow
  | .logOr  => none

def c89ToIrUnaryOp : C89UnaryOp → IrUnaryOp
  | .neg    => .neg
  | .bitNot => .bitNot
  | .logNot => .logNot

theorem binop_semantics_agree (op : C89BinOp) (irop : IrBinOp)
    (h : c89ToIrBinOp op = some irop) (l r : Int) :
    evalBinOp op l r = evalIrBinOp irop l r := by
  cases op <;> simp [c89ToIrBinOp] at h <;> subst h <;>
    simp [evalBinOp, evalIrBinOp]

theorem unaryop_semantics_agree (op : C89UnaryOp) (v : Int) :
    evalUnaryOp op v = evalIrUnaryOp (c89ToIrUnaryOp op) v := by
  cases op <;> simp [evalUnaryOp, evalIrUnaryOp, c89ToIrUnaryOp]
