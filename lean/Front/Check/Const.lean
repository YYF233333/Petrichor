module

public import Front.Check.State

public section

/-
What an expression is worth as a constant (docs/spec 03 §3.6.3), and who asks. Working it out is
`Front.Check.Constant`, which puts it at the node.

Two failures are kept apart. `1 / 0` is a constant expression and certain to fail, an error in
a `const` and none in a function (§3.6.3 point 2). `f()` is no constant.
-/

namespace Check
open Front (ConstVal)

namespace Worth

/-- What flow may rest on (§3.6.3 point 2, §3.7.1 point 5): a value known now. -/
def now? : Worth → Option ConstVal
  | .is .later | .not _ | .fails .. | .uncomputed .. => none
  | .is v => some v

def bool? (w : Worth) : Option Bool :=
  match w.now? with | some (.bool b) => some b | _ => none

end Worth

/-- The value of an expression that has to be a constant: a `const`, the number of a case, an
argument of an annotation, a key or value in a pattern, a path. -/
def constant (p : Out.Piece) (n : UInt32) : Out.Judge St ConstVal := do
  match ← look (.worth n) with
  | .is v => return v
  | .not m => .refuse .notConst ⟨p, .node m⟩
  | .fails s _ => .refuse .constFails ⟨p, .node (match s with | .node m | .name m | .operator m _ => m)⟩
  | .uncomputed .. => Check.unwritten "constants" ⟨p, .node n⟩

def knownConstant (p : Out.Piece) (n : UInt32) : Out.Judge St ConstVal := do
  let v ← constant p n
  if v matches .later | .preload .. | .script _ then .refuse .notConst ⟨p, .node n⟩
  return v

end Check
