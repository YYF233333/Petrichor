/-
The operators of expressions and which of them takes its operands first: the table
of spec 01 §1.5, as data. A smaller rank binds tighter.
-/
module

public import Grammar.Read
import all Front.Syntax

public section

namespace Grammar
open Syntax SyntaxKinds

/-- What an operator does with what stands before and behind it. -/
inductive Role where
  /-- `.x`, `(...)`, `[...]`, `?`: goes on with what stands before it. -/
  | link
  /-- Before its operand, which it takes as far as the operators bind as tight as itself. -/
  | before (op : UnaryOp)
  /-- Before its operand, which it takes only up to a `?`. -/
  | await
  /-- Between two operands. Of several of one rank the first is applied first, but one `**` cannot follow another. -/
  | between (op : BinaryOp)
  /-- `is T`, `is not T`. -/
  | test (negated : Bool)
  /-- `a if c else b`. -/
  | choice
  /-- `e as T`. -/
  | cast
  deriving DecidableEq

structure Row where
  rank : Nat
  /-- The words that it is written with. -/
  words : List String
  role : Role

/-- [1.5], a row for each way to write an operator. -/
def table : List Row := [
  -- [1.5a]
  ⟨1, ["."], .link⟩, ⟨1, ["("], .link⟩, ⟨1, ["["], .link⟩,
  -- [1.5b]
  ⟨2, ["await"], .await⟩, ⟨2, ["?"], .link⟩,
  -- [1.5c]
  ⟨3, ["is"], .test false⟩, ⟨3, ["is", "not"], .test true⟩,
  -- [1.5d]
  ⟨4, ["**"], .between .power⟩,
  -- [1.5e]
  ⟨5, ["+"], .before .plus⟩, ⟨5, ["-"], .before .negate⟩, ⟨5, ["~"], .before .bitNot⟩,
  -- [1.5f]
  ⟨6, ["*"], .between .multiply⟩, ⟨6, ["/"], .between .divide⟩, ⟨6, ["%"], .between .modulo⟩,
  -- [1.5g]
  ⟨7, ["+"], .between .add⟩, ⟨7, ["-"], .between .subtract⟩,
  -- [1.5h]
  ⟨8, ["<<"], .between .shiftLeft⟩, ⟨8, [">>"], .between .shiftRight⟩,
  -- [1.5i], [1.5j], [1.5k]
  ⟨9, ["&"], .between .bitAnd⟩, ⟨10, ["^"], .between .bitXor⟩, ⟨11, ["|"], .between .bitOr⟩,
  -- [1.5l]
  ⟨12, ["=="], .between .equal⟩, ⟨12, ["!="], .between .notEqual⟩,
  ⟨12, ["<"], .between .less⟩, ⟨12, ["<="], .between .lessEqual⟩,
  ⟨12, [">"], .between .greater⟩, ⟨12, [">="], .between .greaterEqual⟩,
  -- [1.5m]
  ⟨13, ["in"], .between .in_⟩, ⟨13, ["not", "in"], .between .notIn⟩,
  -- [1.5n]
  ⟨14, ["not"], .before .not⟩, ⟨14, ["!"], .before .not⟩,
  -- [1.5o]
  ⟨15, ["and"], .between .and⟩, ⟨15, ["&&"], .between .and⟩,
  -- [1.5p]
  ⟨16, ["or"], .between .or⟩, ⟨16, ["||"], .between .or⟩,
  -- [1.5q]
  ⟨17, ["if"], .choice⟩,
  -- [1.5r]
  ⟨18, ["as"], .cast⟩]

/-- The rank that is looser than every operator: that of a whole expression. -/
def loosest : Nat := 19

/-- The tree's own table (`BinaryOp.level`) has the same ranks. -/
theorem table_level : table.all (fun row => match row.role with
    | .between op => row.rank == op.level
    | _ => true) := by decide

/-- [1.4.2] `assign_op` -/
def assignments : List (String × AssignOp) := [
  ("=", .equal), ("+=", .plusEqual), ("-=", .minusEqual), ("*=", .starEqual), ("/=", .slashEqual),
  ("%=", .percentEqual), ("**=", .starStarEqual), ("&=", .ampersandEqual), ("|=", .pipeEqual),
  ("^=", .caretEqual), ("<<=", .shiftLeftEqual), (">>=", .shiftRightEqual)]

/-- Operators that stand before an operand. -/
def Role.opens : Role → Bool
  | .before _ | .await => true
  | _ => false

/-- Operators that stand behind one, but for the links. -/
def Role.joins : Role → Bool
  | .between _ | .test _ | .choice | .cast => true
  | _ => false

/-- The operator that the next words are, among those of a role. `is not` and `not in`
are one. -/
def operator (role : Role → Bool) : Read (Option Row) := do
  let rows := table.filter (role ·.role)
  match (← next).text?, (← ahead 0).text? with
  | some first, some second =>
    return (rows.find? (·.words == [first, second])).or (rows.find? (·.words == [first]))
  | some first, none => return rows.find? (·.words == [first])
  | none, _ => return none

end Grammar
