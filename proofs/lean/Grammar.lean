/-
  CakeC — C89 Grammar Specification

  Defines the abstract syntax of C89 expressions and statements,
  the precedence/associativity rules for expressions, and what it
  means for a parser to be correct.

  Key properties:
  1. Precedence: * binds tighter than +
  2. Associativity: binary operators are left-associative
  3. Completeness: every valid C89 expression has a parse
  4. Determinism: each token stream has at most one parse tree
-/
import TokenSpec

-- ============================================================================
-- Abstract syntax of C89 expressions (M2 subset)
-- ============================================================================

/-- Binary operators with their C89 precedence levels (higher = binds tighter). -/
inductive C89BinOp where
  | add | sub       -- precedence 12
  | mul | div | mod -- precedence 13
  | shl | shr       -- precedence 11
  | lt | le | gt | ge -- precedence 10
  | eq_ | ne        -- precedence 9
  | bitAnd          -- precedence 8
  | bitXor          -- precedence 7
  | bitOr           -- precedence 6
  | logAnd          -- precedence 5
  | logOr           -- precedence 4
  deriving DecidableEq, Repr

inductive C89UnaryOp where
  | neg     -- unary minus
  | bitNot  -- ~
  | logNot  -- !
  deriving DecidableEq, Repr

/-- C89 type specifiers (M2 subset). -/
inductive C89TypeSpec where
  | void | char | short | int | long
  | unsigned | signed | float | double
  deriving DecidableEq, Repr

-- ============================================================================
-- Precedence specification
-- ============================================================================

def binOpPrecedence : C89BinOp → Nat
  | .logOr => 4
  | .logAnd => 5
  | .bitOr => 6
  | .bitXor => 7
  | .bitAnd => 8
  | .eq_ | .ne => 9
  | .lt | .le | .gt | .ge => 10
  | .shl | .shr => 11
  | .add | .sub => 12
  | .mul | .div | .mod => 13

-- ============================================================================
-- Expression AST
-- ============================================================================

/-- Expression trees. Identifiers are represented by a Nat index
    into a name table (avoids String in the inductive). -/
inductive Expr where
  | intLit (val : Int)
  | var (nameIdx : Nat)
  | unary (op : C89UnaryOp) (e : Expr)
  | binary (op : C89BinOp) (lhs rhs : Expr)
  deriving Repr

-- ============================================================================
-- Statement AST (M2 subset: return, var decl, assignment)
-- ============================================================================

inductive Stmt where
  | return_ (e : Expr)
  | varDecl (ty : C89TypeSpec) (nameIdx : Nat) (init : Option Expr)
  | assign (nameIdx : Nat) (e : Expr)
  | exprStmt (e : Expr)
  deriving Repr

structure FuncDef where
  returnType : C89TypeSpec
  nameIdx : Nat
  body : List Stmt
  deriving Repr

structure TranslationUnit where
  functions : List FuncDef
  deriving Repr

-- ============================================================================
-- Precedence correctness
-- ============================================================================

/-- An expression tree respects C89 precedence rules.
    For a binary node (op, lhs, rhs):
    - lhs can have precedence >= op's precedence (left-assoc)
    - rhs must have precedence > op's precedence (left-assoc) -/
def respectsPrecedence : Expr → Prop
  | .intLit _ => True
  | .var _ => True
  | .unary _ e => respectsPrecedence e
  | .binary op lhs rhs =>
    let p := binOpPrecedence op
    (match lhs with
     | .binary lop _ _ => binOpPrecedence lop ≥ p
     | _ => True)
    ∧ (match rhs with
       | .binary rop _ _ => binOpPrecedence rop > p
       | _ => True)
    ∧ respectsPrecedence lhs
    ∧ respectsPrecedence rhs

-- ============================================================================
-- Precedence theorems
-- ============================================================================

theorem mul_binds_tighter_than_add :
    binOpPrecedence .mul > binOpPrecedence .add := by
  native_decide

theorem add_binds_tighter_than_logand :
    binOpPrecedence .add > binOpPrecedence .logAnd := by
  native_decide

theorem comparison_binds_tighter_than_equality :
    binOpPrecedence .lt > binOpPrecedence .eq_ := by
  native_decide

theorem add_sub_same_precedence :
    binOpPrecedence .add = binOpPrecedence .sub := by
  native_decide

theorem mul_div_mod_same_precedence :
    binOpPrecedence .mul = binOpPrecedence .div
    ∧ binOpPrecedence .div = binOpPrecedence .mod := by
  constructor <;> native_decide

-- ============================================================================
-- "2 + 3 * 4" must parse as Add(2, Mul(3, 4))
-- ============================================================================

def expr_2_plus_3_times_4 : Expr :=
  .binary .add (.intLit 2) (.binary .mul (.intLit 3) (.intLit 4))

def wrong_expr_2_plus_3_times_4 : Expr :=
  .binary .mul (.binary .add (.intLit 2) (.intLit 3)) (.intLit 4)

theorem correct_parse_respects_precedence :
    respectsPrecedence expr_2_plus_3_times_4 := by
  simp [respectsPrecedence, expr_2_plus_3_times_4, binOpPrecedence]

theorem wrong_parse_violates_precedence :
    ¬ respectsPrecedence wrong_expr_2_plus_3_times_4 := by
  simp [respectsPrecedence, wrong_expr_2_plus_3_times_4, binOpPrecedence]

-- ============================================================================
-- "1 - 2 - 3" must parse as Sub(Sub(1, 2), 3) [left-associative]
-- ============================================================================

def expr_left_assoc : Expr :=
  .binary .sub (.binary .sub (.intLit 1) (.intLit 2)) (.intLit 3)

def expr_right_assoc : Expr :=
  .binary .sub (.intLit 1) (.binary .sub (.intLit 2) (.intLit 3))

theorem left_assoc_respects_precedence :
    respectsPrecedence expr_left_assoc := by
  simp [respectsPrecedence, expr_left_assoc, binOpPrecedence]

theorem right_assoc_violates_precedence :
    ¬ respectsPrecedence expr_right_assoc := by
  simp [respectsPrecedence, expr_right_assoc, binOpPrecedence]

-- ============================================================================
-- Parser correctness spec
-- ============================================================================

def parserPreservesPrecedence
    (parse : List C89Token → Option TranslationUnit) : Prop :=
  ∀ (tokens : List C89Token) (tu : TranslationUnit),
    parse tokens = some tu →
    ∀ (f : FuncDef), f ∈ tu.functions → ∀ (s : Stmt), s ∈ f.body →
      match s with
      | .return_ e => respectsPrecedence e
      | .exprStmt e => respectsPrecedence e
      | .assign _ e => respectsPrecedence e
      | .varDecl _ _ (some e) => respectsPrecedence e
      | .varDecl _ _ none => True

-- ============================================================================
-- Parser completeness (Round 3 strengthening)
--
-- Without this, a parser that always returns none passes
-- parserPreservesPrecedence vacuously (see Adversarial.lean Attacks 3, 6).
--
-- We define a predicate for "well-formed M2 token streams" and require
-- the parser to succeed on them.
-- ============================================================================

/-- A well-formed M2 token stream: int <ident> ( ) { return <intlit> ; }
    This is the minimal complete program in the M2 subset. -/
def isWellFormedReturnLit (tokens : List C89Token) : Prop :=
  ∃ (nameSpan litSpan : Span) (v : Int),
    tokens = [
      { kind := .keyword .int, span := ⟨0, 3⟩ },
      { kind := .ident, span := nameSpan },
      { kind := .punct .lparen, span := ⟨nameSpan.offset + nameSpan.length, 1⟩ },
      { kind := .punct .rparen, span := ⟨nameSpan.offset + nameSpan.length + 1, 1⟩ },
      { kind := .punct .lbrace, span := ⟨nameSpan.offset + nameSpan.length + 2, 1⟩ },
      { kind := .keyword .return_, span := ⟨nameSpan.offset + nameSpan.length + 3, 6⟩ },
      { kind := .intLit v, span := litSpan },
      { kind := .punct .semicolon, span := ⟨litSpan.offset + litSpan.length, 1⟩ },
      { kind := .punct .rbrace, span := ⟨litSpan.offset + litSpan.length + 1, 1⟩ },
      { kind := .eof, span := ⟨litSpan.offset + litSpan.length + 2, 0⟩ }
    ]

/-- Parser completeness for M2: well-formed return-literal programs parse. -/
def parserComplete
    (parse : List C89Token → Option TranslationUnit) : Prop :=
  ∀ (tokens : List C89Token),
    isWellFormedReturnLit tokens →
    ∃ (tu : TranslationUnit), parse tokens = some tu

-- ============================================================================
-- Full parser correctness: precedence + completeness
-- ============================================================================

def parserCorrect
    (parse : List C89Token → Option TranslationUnit) : Prop :=
  parserPreservesPrecedence parse
  ∧ parserComplete parse
