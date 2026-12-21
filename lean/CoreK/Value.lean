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
  /-- A reference of a `bound` class: the object and the binding it was formed
  with (§8.2.2). -/
  | bound (id : UInt64) (b : Nat)
  | fault (n : Nat)
  | reason (n : Nat)
  | site
  | ticket (n : Nat)
  /-- An execution context: `sync(i)` or `run(t)` (§8.2.1 point 6). -/
  | ctx (c : ExecCtx) (n : Nat)
  /-- The value of the empty product type `()`, which a zero-argument
  signal's ticket resumes with. -/
  | unit
  | empty
  | full (v : Value)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The object alone, without the binding a reference carries. -/
def Value.unbind : Value → Value
  | .bound o _ => .obj o
  | v => v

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
  | .modInt, [.int a, .int b] => some (.int (a % b))
  | .eqInt, [.int a, .int b] => some (.bool (a == b))
  | .ltInt, [.int a, .int b] => some (.bool (a < b))
  | .leInt, [.int a, .int b] => some (.bool (a ≤ b))
  | .notBool, [.bool a] => some (.bool !a)
  | .eqBool, [.bool a, .bool b] => some (.bool (a == b))
  | .divisorOk, [.int b] => some (.bool (b != 0))
  | .depthOk, [.int d] => some (.bool (d < 1024))
  | .isRun, [.ctx c _] => some (.bool (c == .run))
  | _, _ => none

/-- The precondition of `q` holds of its operands `vs`. Outside it `q` still
has a value (`divInt a 0 = 0`), which no run may use. -/
def Prim.holds (q : Prim) (vs : List Value) : Bool :=
  match q.pre with
  | none => true
  | some pr => pr.check.eval (pr.args.map fun k => vs.getD k default) == some (.bool true)

end CoreK
