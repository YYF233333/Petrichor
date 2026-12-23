import Front.Check.Fold

/-
P71: the rows of the library on operands that are known (docs/spec 03 §3.6.3).
-/

namespace Problems.P71
open Check Types
open Front (ConstVal)

/-- What a row gives where something is not known yet stays true once it is. With this,
`Form.fold_le` says the same of a whole expression. -/
def RowsGoal : Prop := RowsLe

def int : Ty := .builtin .int
def bool : Ty := .builtin .bool

/-- The value that the row gives. -/
def gives (name : Lean.Name) (ps : List Ty) (r : Ty) (vs : List ConstVal) : Except Stop ConstVal :=
  (Row.fold name ps r vs).map (·.1)

/-- The primitives of lean/Ops/Prims.lean, which the program runs with, are what is computed
here; a precondition of lean/Ops/Table.lean that does not hold is a failure. -/
def OpsGoal : Prop :=
  (∀ a b : Int64,
    gives `addInt [int, int] int [.int a, .int b] = .ok (.int (Ops.addInt a b)) ∧
    gives `subInt [int, int] int [.int a, .int b] = .ok (.int (Ops.subInt a b)) ∧
    gives `mulInt [int, int] int [.int a, .int b] = .ok (.int (Ops.mulInt a b)) ∧
    gives `divInt [int, int] int [.int a, .int b] = (if Ops.divisorOk b then .ok (.int (Ops.divInt a b)) else .error (.fails "IntDivByZero")) ∧
    gives `modInt [int, int] int [.int a, .int b] = (if Ops.divisorOk b then .ok (.int (Ops.modInt a b)) else .error (.fails "IntDivByZero")) ∧
    gives `negInt [int] int [.int a] = .ok (.int (Ops.negInt a)) ∧
    gives `eqInt [int, int] bool [.int a, .int b] = .ok (.bool (Ops.eqInt a b)) ∧
    gives `ltInt [int, int] bool [.int a, .int b] = .ok (.bool (Ops.ltInt a b)) ∧
    gives `leInt [int, int] bool [.int a, .int b] = .ok (.bool (Ops.leInt a b))) ∧
  (∀ a b : Bool,
    gives `notBool [bool] bool [.bool a] = .ok (.bool (Ops.notBool a)) ∧
    gives `eqBool [bool, bool] bool [.bool a, .bool b] = .ok (.bool (Ops.eqBool a b)))

/-- An operand that only loading tells never makes a row certain to fail for its own sake: a row
that fails with it fails with every value there, and with the same error, so the order of its
checks is fixed too. It follows from `RowsGoal`, and stands here as
the case that is easy to get wrong. -/
theorem fails_stays (h : RowsGoal) (name ps r) {vs ws : List ConstVal} (k : EarlyAll vs ws)
    {kind : String} (f : Row.fold name ps r vs = .error (.fails kind)) : Row.fold name ps r ws = .error (.fails kind) := by
  have := h name ps r vs ws k
  rw [f] at this
  generalize Row.fold name ps r ws = y at this
  cases this
  rfl

end Problems.P71
