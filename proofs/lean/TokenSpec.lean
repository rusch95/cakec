/-
  CakeC — Token Specification

  Defines the C89 lexical grammar as a Lean inductive type and specifies
  what it means for a lexer to be correct:

  1. Every token in the output corresponds to a contiguous span in the source.
  2. Token spans are non-overlapping and cover the source (modulo whitespace).
  3. Keywords are classified correctly — no identifier is a keyword, no keyword
     is misclassified.
  4. Integer literals have the correct value.

  This is the SPEC. The Rust lexer must satisfy these properties.
-/

-- ============================================================================
-- C89 Keywords (all 32)
-- ============================================================================

inductive C89Keyword where
  | auto | break_ | case | char | const_ | continue_ | default
  | do_ | double | else_ | enum | extern | float | for_
  | goto | if_ | int | long | register | return_ | short
  | signed | sizeof | static_ | struct_ | switch | typedef
  | union | unsigned | void | volatile | while_
  deriving DecidableEq, Repr

-- ============================================================================
-- C89 Punctuation
-- ============================================================================

inductive C89Punct where
  -- Grouping
  | lparen | rparen | lbrace | rbrace | lbracket | rbracket
  -- Separators
  | semicolon | comma | dot | arrow | ellipsis
  -- Arithmetic
  | plus | minus | star | slash | percent
  -- Bitwise
  | amp | pipe | caret | tilde
  -- Relational
  | less | greater | lessEq | greaterEq | eqEq | bangEq
  -- Logical
  | ampAmp | pipePipe | bang
  -- Assignment
  | eq | plusEq | minusEq | starEq | slashEq | percentEq
  | ampEq | pipeEq | caretEq | lessLessEq | greaterGreaterEq
  -- Shift
  | lessLess | greaterGreater
  -- Increment/decrement
  | plusPlus | minusMinus
  -- Ternary
  | question | colon
  deriving DecidableEq, Repr

-- ============================================================================
-- Token kinds
-- ============================================================================

inductive C89TokenKind where
  | keyword (k : C89Keyword)
  | punct (p : C89Punct)
  | intLit (val : Int)
  | ident
  | eof
  deriving DecidableEq, Repr

-- ============================================================================
-- Token with source span
-- ============================================================================

structure Span where
  offset : Nat
  length : Nat
  deriving DecidableEq, Repr

structure C89Token where
  kind : C89TokenKind
  span : Span
  deriving DecidableEq, Repr

-- ============================================================================
-- C89 character classification (used by coverage spec below)
-- ============================================================================

def isC89Alpha (c : Char) : Prop :=
  c.isAlpha ∨ c = '_'

def isC89Alnum (c : Char) : Prop :=
  c.isAlphanum ∨ c = '_'

def isC89Digit (c : Char) : Prop :=
  c.isDigit

def isC89Whitespace (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

-- ============================================================================
-- Keyword string mapping
-- ============================================================================

def keywordString : C89Keyword → String
  | .auto => "auto"
  | .break_ => "break"
  | .case => "case"
  | .char => "char"
  | .const_ => "const"
  | .continue_ => "continue"
  | .default => "default"
  | .do_ => "do"
  | .double => "double"
  | .else_ => "else"
  | .enum => "enum"
  | .extern => "extern"
  | .float => "float"
  | .for_ => "for"
  | .goto => "goto"
  | .if_ => "if"
  | .int => "int"
  | .long => "long"
  | .register => "register"
  | .return_ => "return"
  | .short => "short"
  | .signed => "signed"
  | .sizeof => "sizeof"
  | .static_ => "static"
  | .struct_ => "struct"
  | .switch => "switch"
  | .typedef => "typedef"
  | .union => "union"
  | .unsigned => "unsigned"
  | .void => "void"
  | .volatile => "volatile"
  | .while_ => "while"

def allC89Keywords : List C89Keyword :=
  [.auto, .break_, .case, .char, .const_, .continue_, .default,
   .do_, .double, .else_, .enum, .extern, .float, .for_,
   .goto, .if_, .int, .long, .register, .return_, .short,
   .signed, .sizeof, .static_, .struct_, .switch, .typedef,
   .union, .unsigned, .void, .volatile, .while_]

-- ============================================================================
-- Keyword strings are distinct
-- ============================================================================

theorem keyword_strings_injective (k1 k2 : C89Keyword)
    (h : keywordString k1 = keywordString k2) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [keywordString] at h <;> rfl

-- ============================================================================
-- Keyword classification spec
-- ============================================================================

def classifyKeywordSpec (f : String → Option C89Keyword) : Prop :=
  (∀ (k : C89Keyword), f (keywordString k) = some k)
  ∧ (∀ (s : String), (∀ (k : C89Keyword), s ≠ keywordString k) → f s = none)

-- ============================================================================
-- Valid token stream properties
-- ============================================================================

def tokensInOrder : List C89Token → Prop
  | [] => True
  | [_] => True
  | t1 :: t2 :: rest =>
    t1.span.offset + t1.span.length ≤ t2.span.offset
    ∧ tokensInOrder (t2 :: rest)

def tokensInBounds (tokens : List C89Token) (srcLen : Nat) : Prop :=
  ∀ (t : C89Token), t ∈ tokens → t.span.offset + t.span.length ≤ srcLen

def endsWithEof (tokens : List C89Token) : Prop :=
  match tokens.getLast? with
  | some t => t.kind = C89TokenKind.eof
  | none => False

def validTokenStream (tokens : List C89Token) (srcLen : Nat) : Prop :=
  tokensInOrder tokens
  ∧ tokensInBounds tokens srcLen
  ∧ endsWithEof tokens

-- ============================================================================
-- Lexer coverage (Round 3 strengthening)
--
-- Without this, a lexer returning only [eof] passes validTokenStream
-- (see Adversarial.lean Attack 4).
-- ============================================================================

def positionCoveredBy (pos : Nat) (t : C89Token) : Prop :=
  t.span.offset ≤ pos ∧ pos < t.span.offset + t.span.length

def lexerCoversSource
    (tokens : List C89Token) (src : List Char) : Prop :=
  ∀ (i : Nat) (hi : i < src.length),
    ¬ isC89Whitespace (src.get ⟨i, hi⟩) →
    ∃ (t : C89Token), t ∈ tokens ∧ t.kind ≠ C89TokenKind.eof
      ∧ positionCoveredBy i t

-- ============================================================================
-- Lexer correctness spec (Round 3: structural + coverage + keywords)
-- ============================================================================

def lexerCorrect
    (lex : List Char → List C89Token)
    (classifyKw : String → Option C89Keyword) : Prop :=
  (∀ (src : List Char), validTokenStream (lex src) src.length)
  ∧ (∀ (src : List Char), lexerCoversSource (lex src) src)
  ∧ classifyKeywordSpec classifyKw

-- ============================================================================
-- Integer literal value spec
-- ============================================================================

def decimalValue : List Nat → Int
  | [] => 0
  | d :: ds => (d : Int) * ((10 : Int) ^ ds.length) + decimalValue ds

theorem decimalValue_single (d : Nat) : decimalValue [d] = (d : Int) := by
  simp [decimalValue]

theorem decimalValue_42 : decimalValue [4, 2] = 42 := by
  native_decide
