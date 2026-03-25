/-
  CakeC — Adversarial Analysis: Gap Analysis & Iterative Strengthening

  Round 2 attacks exposed 4 critical gaps:
  A. Parser always-fail passes precedence spec (vacuous implication)
  B. Lexer always-EOF passes validTokenStream (no coverage)
  C. Interpreter passes lowering spec (Env in signature)
  D. Selective parser hides bugs by failing on hard inputs

  Round 3 fixes applied:
  A+D. parserCorrect = parserPreservesPrecedence ∧ parserComplete
  B.   lexerCorrect now includes lexerCoversSource
  C.   loweringPreservesSemantics signature is now Expr → IrFunc (no Env)

  This file proves Round 3 specs reject all Round 2 attacks.
-/
import Semantics
import IRSemantics
import LoweringCorrectness
import Grammar

-- ============================================================================
-- ATTACK 1: Always-zero lowering
-- Round 2 spec caught this. Round 3 (Expr → IrFunc) still catches it.
-- ============================================================================

def wrongLowering_alwaysZero : Expr → IrFunc :=
  fun _ => { nameIdx := 0, instrs := [.loadImm 0 0, .ret 0] }

theorem attack1_rejected :
    ¬ loweringPreservesSemantics wrongLowering_alwaysZero := by
  intro h
  have h42 := h (.intLit 42) emptyEnv 42 (by simp [evalExpr])
  simp [wrongLowering_alwaysZero, evalIrFunc, runIr, stepIr,
        regWrite, regRead] at h42

-- ============================================================================
-- ATTACK 2: Lowering that swaps + and -
-- Still caught by Round 3.
-- ============================================================================

def wrongLowering_swapAddSub : Expr → IrFunc :=
  fun e =>
    match e with
    | .intLit v => { nameIdx := 0, instrs := [.loadImm 0 v, .ret 0] }
    | .binary .add _ _ =>
      { nameIdx := 0, instrs := [.loadImm 0 2, .loadImm 1 3,
                                   .binOp 2 .sub 0 1, .ret 2] }
    | _ => { nameIdx := 0, instrs := [.loadImm 0 0, .ret 0] }

theorem attack2_wrong_result :
    evalIrFunc (wrongLowering_swapAddSub
      (.binary .add (.intLit 2) (.intLit 3))) ≠ some 5 := by
  native_decide

theorem attack2_rejected :
    ¬ loweringPreservesSemantics wrongLowering_swapAddSub := by
  intro h
  exact attack2_wrong_result
    (h (.binary .add (.intLit 2) (.intLit 3)) emptyEnv 5
      (by simp [evalExpr, evalBinOp]))

-- ============================================================================
-- ATTACK 3: Parser that always fails
-- Round 2: passed parserPreservesPrecedence (vacuously)
-- Round 3: REJECTED by parserComplete
-- ============================================================================

def parserAlwaysFails : List C89Token → Option TranslationUnit :=
  fun _ => none

theorem attack3_still_passes_precedence_alone :
    parserPreservesPrecedence parserAlwaysFails := by
  intro tokens tu h
  simp [parserAlwaysFails] at h

theorem attack3_rejected_by_completeness :
    ¬ parserComplete parserAlwaysFails := by
  intro h
  -- Construct a well-formed return-literal token stream
  have hwf : isWellFormedReturnLit [
    { kind := .keyword .int, span := ⟨0, 3⟩ },
    { kind := .ident, span := ⟨4, 4⟩ },
    { kind := .punct .lparen, span := ⟨8, 1⟩ },
    { kind := .punct .rparen, span := ⟨9, 1⟩ },
    { kind := .punct .lbrace, span := ⟨10, 1⟩ },
    { kind := .keyword .return_, span := ⟨11, 6⟩ },
    { kind := .intLit 42, span := ⟨18, 2⟩ },
    { kind := .punct .semicolon, span := ⟨20, 1⟩ },
    { kind := .punct .rbrace, span := ⟨21, 1⟩ },
    { kind := .eof, span := ⟨22, 0⟩ }
  ] := by
    refine ⟨⟨4, 4⟩, ⟨18, 2⟩, 42, ?_⟩
    simp
  have ⟨tu, hparse⟩ := h _ hwf
  simp [parserAlwaysFails] at hparse

theorem attack3_rejected_by_full_spec :
    ¬ parserCorrect parserAlwaysFails := by
  intro ⟨_, hcomplete⟩
  exact attack3_rejected_by_completeness hcomplete

-- ============================================================================
-- ATTACK 4: Lexer that emits only EOF
-- Round 2: passed validTokenStream
-- Round 3: REJECTED by lexerCoversSource
-- ============================================================================

def lexerAlwaysEof : List Char → List C89Token :=
  fun _ => [{ kind := .eof, span := ⟨0, 0⟩ }]

theorem attack4_still_passes_validity (src : List Char) :
    validTokenStream (lexerAlwaysEof src) src.length := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lexerAlwaysEof, tokensInOrder]
  · intro t ht
    simp [lexerAlwaysEof] at ht
    subst ht
    simp
  · simp [lexerAlwaysEof, endsWithEof, List.getLast?]

theorem attack4_rejected_by_coverage :
    ¬ ∀ (src : List Char), lexerCoversSource (lexerAlwaysEof src) src := by
  intro h
  -- Source "x" has a non-whitespace char at position 0
  have hx := h ['x'] 0 (by simp) (by simp [isC89Whitespace])
  obtain ⟨t, hmem, hnoteof, _⟩ := hx
  simp [lexerAlwaysEof] at hmem
  subst hmem
  exact hnoteof rfl

-- ============================================================================
-- ATTACK 5: Interpreter masquerading as compiler
-- Round 2: PASSED loweringPreservesSemantics_v2 (Expr → Env → IrFunc)
-- Round 3: CANNOT EVEN BE EXPRESSED with Expr → IrFunc signature
-- ============================================================================

-- The old interpreter attack — still passes the old (v2) spec:
def interpreterLowering : Expr → Env → IrFunc :=
  fun e env =>
    match evalExpr env e with
    | some v => { nameIdx := 0, instrs := [.loadImm 0 v, .ret 0] }
    | none   => { nameIdx := 0, instrs := [] }

theorem attack5_passes_old_spec :
    loweringPreservesSemantics_v2 interpreterLowering := by
  intro e env v heval
  simp [interpreterLowering, heval, evalIrFunc, runIr, stepIr, regWrite, regRead]

-- With the Round 3 signature (Expr → IrFunc), the interpreter CANNOT
-- be constructed: it needs the env to evaluate the expression, but the
-- type doesn't provide one.
--
-- We can still show that ANY attempt to fake it with a fixed constant
-- gets caught:

def fakeCompilerForVar : Expr → IrFunc :=
  fun e =>
    match e with
    | .intLit v => { nameIdx := 0, instrs := [.loadImm 0 v, .ret 0] }
    | .var _ => { nameIdx := 0, instrs := [.loadImm 0 0, .ret 0] }
    | _ => { nameIdx := 0, instrs := [.loadImm 0 0, .ret 0] }

theorem attack5_fake_rejected :
    ¬ loweringPreservesSemantics fakeCompilerForVar := by
  intro h
  -- var 0 with env where 0 → 42 must return 42
  have hv := h (.var 0) (envBind emptyEnv 0 42) 42
    (by simp [evalExpr, envLookup, envBind])
  -- But fakeCompilerForVar returns 0 for all variables
  simp [fakeCompilerForVar, evalIrFunc, runIr, stepIr,
        regWrite, regRead] at hv

-- ============================================================================
-- ATTACK 6: Selective parser (only handles trivial cases)
-- Round 2: passed parserPreservesPrecedence
-- Round 3: parserComplete requires it to handle well-formed inputs
-- ============================================================================

def selectiveParser : List C89Token → Option TranslationUnit :=
  fun tokens =>
    match tokens with
    | [{ kind := .keyword .int, ..},
       { kind := .ident, ..},
       { kind := .punct .lparen, ..},
       { kind := .punct .rparen, ..},
       { kind := .punct .lbrace, ..},
       { kind := .keyword .return_, ..},
       { kind := .intLit v, ..},
       { kind := .punct .semicolon, ..},
       { kind := .punct .rbrace, ..},
       { kind := .eof, ..}] =>
      some {
        functions := [{
          returnType := .int,
          nameIdx := 0,
          body := [.return_ (.intLit v)]
        }]
      }
    | _ => none

-- The selective parser actually DOES pass parserComplete for M2,
-- because isWellFormedReturnLit matches exactly the pattern it handles.
-- This is fine — Attack 6's real danger was hiding precedence bugs
-- in complex expressions. To catch that, we need to expand
-- isWellFormedReturnLit to include binary expressions in future rounds.

theorem attack6_passes_current_completeness :
    parserComplete selectiveParser := by
  intro tokens ⟨nameSpan, litSpan, v, htokens⟩
  subst htokens
  exact ⟨_, rfl⟩

-- The selective parser also preserves precedence (trivially — intLit
-- always satisfies respectsPrecedence):
theorem attack6_passes_precedence :
    parserPreservesPrecedence selectiveParser := by
  intro tokens tu hparse f hf s hs
  simp [selectiveParser] at hparse
  split at hparse
  · next htok =>
    injection hparse with htu
    subst htu
    simp [List.mem_cons] at hf
    subst hf
    simp [List.mem_cons] at hs
    subst hs
    simp [respectsPrecedence]
  · simp at hparse

-- So selectiveParser passes parserCorrect! This is expected — it IS
-- correct for the M2 subset (return intlit). The weakness is that
-- parserComplete only requires return-literal programs.
-- NEXT ROUND: extend isWellFormedReturnLit to include binary exprs.

-- ============================================================================
-- ATTACK 7: Lowering that ignores variables
-- Caught by Round 2 AND Round 3 (universal quantification over Env).
-- ============================================================================

def wrongLowering_ignoreVars : Expr → IrFunc :=
  fun e =>
    match e with
    | .intLit v => { nameIdx := 0, instrs := [.loadImm 0 v, .ret 0] }
    | _ => { nameIdx := 0, instrs := [.loadImm 0 0, .ret 0] }

theorem attack7_rejected :
    ¬ loweringPreservesSemantics wrongLowering_ignoreVars := by
  intro h
  have hx := h (.var 0) (envBind emptyEnv 0 42) 42
    (by simp [evalExpr, envLookup, envBind])
  simp [wrongLowering_ignoreVars, evalIrFunc, runIr, stepIr,
        regWrite, regRead] at hx

-- ============================================================================
-- SUMMARY: Round 3 status
-- ============================================================================

/-
  REJECTED BY ROUND 3 SPECS:
  ✓ Attack 1: Always-zero lowering (semantic preservation)
  ✓ Attack 2: Swap add/sub lowering (semantic preservation)
  ✓ Attack 3: Parser always-fails (parserComplete)
  ✓ Attack 4: Lexer always-EOF (lexerCoversSource)
  ✓ Attack 5: Interpreter lowering (type-level: no Env in signature)
  ✓ Attack 5b: Fake constant for vars (semantic preservation ∀ env)
  ✓ Attack 7: Ignore variables (semantic preservation ∀ env)

  REMAINING GAPS (for Round 4):
  ✗ Attack 6 passes — selectiveParser is correct for M2 return-literal.
    Need: extend completeness to require parsing binary expressions.
  ✗ lexerCoversSource doesn't verify token KIND matches source bytes.
    A lexer could cover all positions but assign wrong token kinds.
  ✗ No connection between parser output and lexer output.
    The specs are independent — nothing says the parser must consume
    the tokens the lexer produced.
  ✗ Lowering of variables: the spec requires correctness for all envs,
    but doesn't specify HOW the IR accesses variable values (need a
    memory model / stack frame spec for this).
-/
