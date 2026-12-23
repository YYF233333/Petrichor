import Problems.Table.Operators

/-
Examples for what an expression is worth as a constant (docs/spec 03 §3.6.3), as far as no row
has to be computed: which expressions are none and because of which part, conditions of which
only one arm counts, and literals that become what a place wants. How a single row is
computed has its examples in Problems/Table/Fold.lean.
-/

namespace Problems.Table.Constants
open Check Out Types Syntax SyntaxKinds Problems.Table.Walk Problems.Table.Calls Problems.Table.Operators
open Front (ConstVal)

inductive Worthy where
  | is (v : ConstVal)
  | not (n : UInt32)
  | fails (kind : String)
  | open_
  | wrong
  deriving DecidableEq

/-- What `e` is worth where a `goal` is wanted. -/
def worth (e : Expr) (goal : Option View := none) : Worthy :=
  let cx := context ⟨2, 3⟩ main none
  let s := ((cx.valueFor e.id (pure goal) (Check.Walk.expr cx e)).seq (.worth e.id (Constant.worth cx e goal))).run Operators.view {}
  if !s.reports.isEmpty then .wrong
  else match (s.slot e.id).worth with
    | .ok (.is v) => .is v
    | .ok (.not n) => .not n
    | .ok (.fails _ k) => .fails k
    | .ok (.uncomputed ..) => .open_
    | .error _ => .wrong

def op' (n : Nat) (o : BinaryOp) (a b : Expr) : Expr := .binary (l n) a [(o, b)]

#guard worth (int 0) = .is (.int 1)
#guard worth (.paren (l 0) (str 1)) = .is (.string "a")
#guard worth (null 0) (some (.option intT)) = .is .none
#guard worth (bool 0) = .is (.bool true)
#guard worth (.unary (l 0) .not (bool 1)) = .is (.bool false)
#guard worth (.unary (l 0) .negate (.literal (l 1) .twoTo63)) = .is (.int (-9223372036854775808))
#guard worth (int 0) (some (.option intT)) = .is (.some (.int 1))

-- A name with a value that changes is no constant, and the error stands there.
#guard worth (nm 0 "name") = .not 0
#guard worth (.array (l 0) [str 1, nm 2 "name"]) = .not 2
#guard worth (op .add (str 1) (nm 2 "name")) = .not 2
#guard worth (.postfix (l 0) (nm 1 "Pos") [call 2 [named 3 "x" (.postfix (l 4) (nm 5 "other") [dot 6 "hp"]), named 7 "y" (flt 8)]]) = .not 5

-- What stands before a link has a type of its own.
#guard worth (.postfix (l 0) (.paren (l 1) (.ternary (l 2) [(.postfix (l 3) (nm 4 "Pos") [call 5 [named 6 "x" (flt 7), named 15 "y" (flt 16)]], bool 8)]
  (.postfix (l 9) (nm 10 "Pos") [call 11 [named 12 "x" (flt 13), named 17 "y" (flt 18)]]))) [dot 14 "x"]) = .is (.float 0x3ff8000000000000)

-- Only the arm that counts is computed, but the other one has to be a constant too.
#guard worth (.ternary (l 0) [(int 1, bool 2)] (int 3 7)) = .is (.int 1)
#guard worth (.ternary (l 0) [(int 1, .unary (l 2) .not (bool 4))] (int 3 7)) = .is (.int 7)
#guard worth (.ternary (l 0) [(str 1, bool 2)] (nm 3 "name")) = .not 3
#guard worth (.binary (l 0) (bool 1) [(.or, op' 2 .equal (int 3) (int 4))]) = .is (.bool true)
#guard worth (.binary (l 0) (.unary (l 1) .not (bool 5)) [(.and, op' 2 .equal (int 3) (int 4))]) = .is (.bool false)

end Problems.Table.Constants
