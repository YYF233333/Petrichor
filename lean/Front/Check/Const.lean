import Front.Check.State
import Front.Check.Form
import Ops

/-
Computing with constants (§3.6.3).

An expression is a constant if all it is made of are constants and its operation runs
no code of a program or the engine. What it is worth is worked out from the operation
that was chosen for it, on its `Form`. A form is made of two kinds of steps:

- Primitives. Their meaning here is that of `Ops`, which the program runs with, so
  constants follow the rules of run time by construction.
- Requests and entries of the library that compute from their operands alone:
  `text.concat`, `array.new`, `array.push`, `value.eq`. They have a second meaning
  here, on `ConstVal` (`Form.pure?` lists them). Nothing in Lean holds the two
  together. tests/front/const.txt has cases worked out from the spec; they run through
  `fold`, and as programs against the library once it runs.

Any other request makes the expression no constant.

`ConstVal.later` is a value that only loading the script gives: what a function of the
engine computes, and what a resource holds (§3.6.3 point 2). A rule that has to know
the value now asks `Worth.now?`.

Two failures are kept apart. `1 / 0` is a constant expression and certain to fail,
an error in a `const` and none in a function (§3.6.3 point 2). `f()` is no constant.
-/

namespace Check
open Types
open Front (ConstVal)

inductive Folded where
  | known (v : ConstVal)
  /-- It raises a program error, whatever is loaded. -/
  | fails
  /-- It runs code of the program or the engine. -/
  | never
  deriving Inhabited

/-- The requests and entries of the library that compute from their operands alone, by
which an expression stays a constant that is known at compile time. -/
opaque Form.pure? (row : String) : Bool

/-- What the form gives on these operands. -/
opaque Form.fold (N : Names) {ps : List Ty} {t : Ty} (f : Form ps t) (args : List ConstVal) : Folded

/-- `v` of type `s` converted to `t` by the rule `k` (§3.1.1). -/
opaque ConstVal.convert (H : Hier) (k : ConvKind) (s t : Ty) (v : ConstVal) : Folded

/-- `==` and `<` (§4.4.2) on values that `Eqable` and `Orderable` let compare; `none` if
one of them is known only later. -/
opaque ConstVal.eq (a b : ConstVal) : Option Bool
opaque ConstVal.less (a b : ConstVal) : Option Bool

/-- The same key (§4.4.2), by which a dictionary pattern counts its keys (§3.8). -/
opaque ConstVal.sameKey (a b : ConstVal) : Option Bool

namespace Worth

/-- The worth of an operation at `at_`, node `n`, on operands of these worths: `not`
for the first that is none, so that the error stands at the smallest expression
that is no constant. -/
def of (N : Names) {ps : List Ty} {t : Ty} (f : Form ps t) (n : UInt32) (at_ : CoreK.Spot) (args : List Worth) : Worth :=
  go args []
where
  go : List Worth → List ConstVal → Worth
    | [], vs =>
      match f.fold N vs.reverse with
      | .known v => .is v
      | .fails => .fails at_
      | .never => .not n
    | .is v :: ws, vs => go ws (v :: vs)
    -- A later operand can still be no constant at all.
    | .fails s :: ws, _ => match ws.find? (· matches .not _) with | some w => w | none => .fails s
    | .not m :: _, _ => .not m

/-- `c`, `a` or `b` by a condition: all three have to be constants, and only the one
chosen is computed (§3.6.3 point 1). -/
def choose (c a b : Worth) : Worth :=
  match c, a, b with
  | .not n, _, _ | _, .not n, _ | _, _, .not n => .not n
  | .fails s, _, _ => .fails s
  | .is (.bool true), a, _ => a
  | .is (.bool false), _, b => b
  | .is _, _, _ => .is .later

/-- What flow may rest on (§3.6.3 point 2, §3.7.1 point 5): a value known now. -/
def now? : Worth → Option ConstVal
  | .is .later | .not _ | .fails _ => none
  | .is v => some v

def bool? (w : Worth) : Option Bool :=
  match w.now? with | some (.bool b) => some b | _ => none

end Worth

/-- The value of an expression that has to be a constant: a `const`, the number of a
case, an argument of an annotation, a key or value in a pattern, a path. -/
def constant (p : Out.Piece) (n : UInt32) : Out.Judge St ConstVal := do
  match ← look (.worth n) with
  | .is v => return v
  | .not m => .refuse .notConst ⟨p, .node m⟩
  | .fails s => .refuse .constFails ⟨p, .node (match s with | .node m | .name m | .operator m _ => m)⟩

end Check
