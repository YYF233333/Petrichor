import Front.Check.Folded
import Ops

/-
One row on operands that are known (docs/spec 03 §3.6.3): its meaning before the program runs.
`Front.Check.Fold` puts rows together.
-/

namespace Check
open Types
open Front (ConstVal)

/-- The row runs no code of a program or of the engine, and depends on its operands alone. -/
def Row.isPure (_name : Lean.Name) : Bool := true

/-- The row changes its first operand, as `array.push` does. -/
def Row.changes (_name : Lean.Name) : Bool := false

/-- What the row gives on `vs`, and, if it changes its first operand, what stands there then. `ps`
and `r` are the types of the operands and of the result. -/
def Row.fold (name : Lean.Name) (_ps : List Ty) (_r : Ty) (_vs : List ConstVal) : Except Stop (ConstVal × ConstVal) :=
  .error (.missing name)

end Check
