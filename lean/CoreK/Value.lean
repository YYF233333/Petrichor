/-
Run-time values, and what Σ④'s primitives give on them.

The admission check reads the table too: a fact on literals alone is decided by
evaluating its primitive (`Fact.ground`).
-/
import CoreK.Syntax

namespace CoreK

inductive Value where
  | int (v : Int64)
  | bool (b : Bool)
  | obj (id : UInt64)
  | fault (n : Nat)
  | reason (n : Nat)
  | site
  | ticket (n : Nat)
  | empty
  | full (v : Value)
  deriving DecidableEq, Hashable, Repr, Inhabited

def Lit.value : Lit → Option Value
  | .int v => some (.int v)
  | .bool b => some (.bool b)
  | .loc _ => some .site
  | _ => Option.none

def Prim.eval : Prim → List Value → Option Value
  | .addInt, [.int a, .int b] => some (.int (a + b))
  | .subInt, [.int a, .int b] => some (.int (a - b))
  | .mulInt, [.int a, .int b] => some (.int (a * b))
  | .negInt, [.int a] => some (.int (-a))
  | .divInt, [.int a, .int b] => some (.int (a / b))
  | .eqInt, [.int a, .int b] => some (.bool (a == b))
  | .ltInt, [.int a, .int b] => some (.bool (a < b))
  | .leInt, [.int a, .int b] => some (.bool (a ≤ b))
  | .not, [.bool a] => some (.bool !a)
  | .and, [.bool a, .bool b] => some (.bool (a && b))
  | .or, [.bool a, .bool b] => some (.bool (a || b))
  | .divisorOk, [.int b] => some (.bool (b != 0))
  | _, _ => none

/-- The precondition of `q` holds of its operands `vs`. Outside it `q` still
has a value (`divInt a 0 = 0`), which no run may use. -/
def Prim.holds (q : Prim) (vs : List Value) : Bool :=
  match q.pre with
  | none => true
  | some pr => pr.check.eval (pr.args.map fun k => vs.getD k default) == some (.bool true)

end CoreK
