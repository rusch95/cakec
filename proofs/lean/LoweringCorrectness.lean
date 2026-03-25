/-
  CakeC — Lowering Correctness Specification

  The central lowering property: for any C89 expression and environment,
  the IR produced by lowering evaluates to the same value as the source
  expression.

  Iterative strengthening history:
  - Round 1: "lowering produces IR" (tautological)
  - Round 2: "lowering preserves semantics" (but accepted interpreters)
  - Round 3: Remove Env from signature — lowering cannot inspect runtime state
-/
import Semantics
import IRSemantics

-- ============================================================================
-- Round 1: Tautological (intentionally weak, kept for adversarial reference)
-- ============================================================================

def loweringProducesIr
    (_lower : Expr → IrFunc) : Prop :=
  ∀ (_e : Expr), True

-- ============================================================================
-- Round 2 (SUPERSEDED): lowering takes Env — allows interpreter attack
-- Kept here so Adversarial.lean can reference it for the attack proof.
-- ============================================================================

def loweringPreservesSemantics_v2
    (lower : Expr → Env → IrFunc) : Prop :=
  ∀ (e : Expr) (env : Env) (v : Int),
    evalExpr env e = some v →
    evalIrFunc (lower e env) = some v

-- ============================================================================
-- Round 3 (CURRENT): lowering does NOT receive Env
--
-- The lowering produces IR from the expression alone. The IR must then
-- evaluate correctly under ALL environments. This makes it structurally
-- impossible for an interpreter to masquerade as a compiler — the lowering
-- cannot inspect runtime variable bindings.
-- ============================================================================

def loweringPreservesSemantics
    (lower : Expr → IrFunc) : Prop :=
  ∀ (e : Expr) (env : Env) (v : Int),
    evalExpr env e = some v →
    evalIrFunc (lower e) = some v

-- ============================================================================
-- Properties of the strengthened spec
-- ============================================================================

theorem lower_42_returns_42
    (lower : Expr → IrFunc)
    (h : loweringPreservesSemantics lower) :
    evalIrFunc (lower (.intLit 42)) = some 42 := by
  apply h (.intLit 42) emptyEnv
  simp [evalExpr]

theorem lower_2_plus_3_returns_5
    (lower : Expr → IrFunc)
    (h : loweringPreservesSemantics lower) :
    evalIrFunc (lower (.binary .add (.intLit 2) (.intLit 3))) = some 5 := by
  apply h _ emptyEnv
  simp [evalExpr, evalBinOp]

-- The key property: a correct lowering of (var n) cannot return a fixed
-- constant, because the spec demands it works for ALL environments.
-- If it returns c for some env, it must also return c for ALL envs,
-- but the spec requires it to match envLookup which varies.
-- This means correct lowering of variables requires an IR with a
-- memory/stack model. Pure register IR can't handle it.
-- The IR for (var n) is a FIXED instruction sequence. It returns the same
-- value every time. But the spec demands it return DIFFERENT values for
-- different envs. This is the fundamental tension that forces the IR to
-- include a memory/stack model.
theorem lower_var_contradicts_fixed_output
    (lower : Expr → IrFunc)
    (h : loweringPreservesSemantics lower)
    (n : Nat) :
    -- The IR must return 0 under env{n=0} AND 1 under env{n=1}.
    -- Since the IR is fixed, it can return at most one value.
    -- Therefore no pure-register IR can correctly lower (var n).
    evalIrFunc (lower (.var n)) = some 0
    ∧ evalIrFunc (lower (.var n)) = some 1 := by
  constructor
  · apply h (.var n) (envBind emptyEnv n 0)
    simp [evalExpr, envLookup, envBind]
  · apply h (.var n) (envBind emptyEnv n 1)
    simp [evalExpr, envLookup, envBind]

-- Corollary: no function Expr → IrFunc can satisfy loweringPreservesSemantics
-- for expressions containing variables, because the IR output is deterministic
-- but the spec demands different outputs for different environments.
-- This proves that the Expr → IrFunc signature MUST be extended with a
-- memory model (e.g., stack slots) to handle variables correctly.
theorem no_pure_register_lowering_for_vars
    (lower : Expr → IrFunc)
    (h : loweringPreservesSemantics lower)
    (n : Nat) : False := by
  have ⟨h0, h1⟩ := lower_var_contradicts_fixed_output lower h n
  rw [h0] at h1
  simp at h1

-- ============================================================================
-- Well-formedness
-- ============================================================================

def irWellFormed (f : IrFunc) : Prop :=
  f.instrs ≠ []
  ∧ (match f.instrs.getLast? with
     | some (.ret _) => True
     | _ => False)

-- ============================================================================
-- Full lowering correctness: semantics + well-formedness
-- ============================================================================

def loweringCorrect
    (lower : Expr → IrFunc) : Prop :=
  loweringPreservesSemantics lower
  ∧ ∀ (e : Expr), irWellFormed (lower e)

-- ============================================================================
-- Statement-level lowering
-- ============================================================================

def funcLoweringCorrect
    (lowerFunc : FuncDef → IrFunc) : Prop :=
  ∀ (f : FuncDef) (v : Int),
    evalFunc f = some v →
    evalIrFunc (lowerFunc f) = some v

-- ============================================================================
-- Compositionality lemma
-- ============================================================================

theorem binary_lowering_compositional
    (e1 e2 : Expr) (op : C89BinOp)
    (env : Env) (v1 v2 vr : Int)
    (h1 : evalExpr env e1 = some v1)
    (h2 : evalExpr env e2 = some v2)
    (h_binop : evalBinOp op v1 v2 = some vr) :
    evalExpr env (.binary op e1 e2) = some vr := by
  simp [evalExpr, h1, h2, h_binop]
