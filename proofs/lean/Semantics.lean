/-
  CakeC — C89 Expression and Statement Semantics

  Big-step evaluation semantics for C89 integer expressions over Int.
  This defines what C89 programs MEAN — the source of truth that
  lowering and codegen must preserve.

  Key design decisions:
  - All arithmetic over Int (mathematical integers), not machine words.
  - Division by zero is undefined (evaluation gets stuck).
  - No side effects in M2 expressions.
-/
import Grammar

-- ============================================================================
-- Environment: maps variable names to values
-- ============================================================================

def Env := Nat → Option Int

def emptyEnv : Env := fun _ => none

def envLookup (env : Env) (name : Nat) : Option Int := env name

def envBind (env : Env) (name : Nat) (val : Int) : Env :=
  fun n => if n = name then some val else env n

-- ============================================================================
-- Environment properties
-- ============================================================================

theorem envBind_lookup_same (env : Env) (name : Nat) (val : Int) :
    envLookup (envBind env name val) name = some val := by
  simp [envLookup, envBind]

theorem envBind_lookup_other (env : Env) (name other : Nat) (val : Int)
    (h : other ≠ name) :
    envLookup (envBind env name val) other = envLookup env other := by
  simp [envLookup, envBind, h]

-- ============================================================================
-- Expression evaluation (big-step, over Int)
-- ============================================================================

-- Bitwise operations on Int via two's complement representation.
-- M2 subset focuses on arithmetic; bitwise ops deferred to M4.
-- For now we define them but they aren't exercised in M2 proofs.
def intBitAnd (l r : Int) : Int := Int.ofNat (l.toNat &&& r.toNat)
def intBitOr  (l r : Int) : Int := Int.ofNat (l.toNat ||| r.toNat)
def intBitXor (l r : Int) : Int := Int.ofNat (l.toNat ^^^ r.toNat)
def intBitNot (v : Int) : Int := -(v + 1)

def evalBinOp (op : C89BinOp) (l r : Int) : Option Int :=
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
  | .logAnd => some (if l ≠ 0 ∧ r ≠ 0 then 1 else 0)
  | .logOr  => some (if l ≠ 0 ∨ r ≠ 0 then 1 else 0)

def evalUnaryOp (op : C89UnaryOp) (v : Int) : Int :=
  match op with
  | .neg    => -v
  | .bitNot => intBitNot v
  | .logNot => if v = 0 then 1 else 0

def evalExpr (env : Env) : Expr → Option Int
  | .intLit val => some val
  | .var nameIdx => envLookup env nameIdx
  | .unary op e => do
    let v ← evalExpr env e
    pure (evalUnaryOp op v)
  | .binary op lhs rhs => do
    let l ← evalExpr env lhs
    let r ← evalExpr env rhs
    evalBinOp op l r

-- ============================================================================
-- Expression evaluation properties
-- ============================================================================

theorem eval_intLit (env : Env) (n : Int) :
    evalExpr env (.intLit n) = some n := by
  simp [evalExpr]

theorem eval_neg_involution (env : Env) (e : Expr) (v : Int)
    (h : evalExpr env e = some v) :
    evalExpr env (.unary .neg (.unary .neg e)) = some v := by
  simp [evalExpr, h, evalUnaryOp, Int.neg_neg]

theorem eval_add_zero (env : Env) (e : Expr) (v : Int)
    (h : evalExpr env e = some v) :
    evalExpr env (.binary .add e (.intLit 0)) = some v := by
  simp [evalExpr, h, evalBinOp, Int.add_zero]

theorem eval_mul_zero (env : Env) (e : Expr) (v : Int)
    (h : evalExpr env e = some v) :
    evalExpr env (.binary .mul e (.intLit 0)) = some 0 := by
  simp [evalExpr, h, evalBinOp, Int.mul_zero]

theorem eval_div_by_zero (env : Env) (e : Expr) (v : Int)
    (h : evalExpr env e = some v) :
    evalExpr env (.binary .div e (.intLit 0)) = none := by
  simp only [evalExpr, h, evalBinOp]
  rfl

-- ============================================================================
-- Statement evaluation (big-step)
-- ============================================================================

inductive StmtResult where
  | next (env : Env)
  | returned (val : Int)
  | stuck

def evalStmt (env : Env) : Stmt → StmtResult
  | .return_ e =>
    match evalExpr env e with
    | some v => .returned v
    | none => .stuck
  | .varDecl _ty nameIdx init =>
    match init with
    | some e =>
      match evalExpr env e with
      | some v => .next (envBind env nameIdx v)
      | none => .stuck
    | none => .next (envBind env nameIdx 0)
  | .assign nameIdx e =>
    match evalExpr env e with
    | some v => .next (envBind env nameIdx v)
    | none => .stuck
  | .exprStmt e =>
    match evalExpr env e with
    | some _ => .next env
    | none => .stuck

def evalStmts (env : Env) : List Stmt → StmtResult
  | [] => .next env
  | s :: rest =>
    match evalStmt env s with
    | .next env' => evalStmts env' rest
    | .returned v => .returned v
    | .stuck => .stuck

def evalFunc (f : FuncDef) : Option Int :=
  match evalStmts emptyEnv f.body with
  | .returned v => some v
  | _ => none

-- ============================================================================
-- Statement evaluation properties
-- ============================================================================

theorem return_42_evaluates :
    evalFunc { returnType := .int, nameIdx := 0, body := [.return_ (.intLit 42)] }
    = some 42 := by
  simp [evalFunc, evalStmts, evalStmt, evalExpr]

theorem return_2_plus_3_evaluates :
    evalFunc {
      returnType := .int, nameIdx := 0,
      body := [.return_ (.binary .add (.intLit 2) (.intLit 3))]
    } = some 5 := by
  native_decide

theorem var_decl_and_return :
    evalFunc {
      returnType := .int, nameIdx := 0,
      body := [
        .varDecl .int 1 (some (.intLit 42)),
        .return_ (.var 1)
      ]
    } = some 42 := by
  simp [evalFunc, evalStmts, evalStmt, evalExpr, envBind, envLookup]

-- ============================================================================
-- Semantic equivalence
-- ============================================================================

def semanticallyEquivalent (e1 e2 : Expr) : Prop :=
  ∀ (env : Env), evalExpr env e1 = evalExpr env e2

theorem double_neg_identity (e : Expr) :
    semanticallyEquivalent
      (.unary .neg (.unary .neg e))
      e := by
  intro env
  simp [evalExpr]
  cases evalExpr env e <;> simp [evalUnaryOp, Int.neg_neg]
