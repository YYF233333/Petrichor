import Front.Check.Goal
import Front.Check.Here

/-
What stays the same all through one body, and the steps that every part puts together.

The parts of the checker do not call each other. Each gives steps for the forms of the
language that are its own, and gets the steps of what is inside as arguments.
`Front.Check.Walk` goes through the tree and puts them together:

- a step that works out the expression `e` leaves the node `e.id` known (`Got`): with a type,
  waiting for one, or not at all;
- `value` behind it makes a value of it, `valueFor` one of the type that a place wants. After
  that `look (.type e.id)` gives the type, and `Step.node`, `Step.two` and `Step.given` give
  its value to the code.
-/

namespace Check
open Types CoreK Out Syntax

/-- What a statement stands in. -/
structure Inside where
  /-- The node of the function, to whose `WayKind.out` each `return` leads. -/
  fn    : UInt32 := 0
  /-- What it gives. None where that is looked for in its `return`s (§3.2.2): then each leaves its
  value as it is, and a mark at its own node if it is reached. -/
  gives : Option (Judge St View) := some (pure .void)
  /-- The function has been gone through once with `gives := none`, right before this. So what the
  `return`s of each lambda in it leave, stands at their nodes. -/
  seen  : Bool := false
  /-- The block, in which each name stands once (§2.3.2). -/
  block : UInt32 := 0
  /-- The nearest loop in the function. -/
  loop  : Option UInt32 := none
  /-- How many loops stand around this, those around a lambda too: their rounds multiply. -/
  depth : Nat := 0

structure Cx where
  /-- What the writer asks of the project. -/
  N    : Names
  /-- Where the body stands, with its scopes. -/
  here : Here
  /-- The name of the entry, for places in the code. -/
  decl : String
  /-- The value of `self`, and its type in the source. -/
  self : Option Any := none
  view : View := .void
  /-- The number of that type, for who keeps `self`. -/
  kept : TyId := 0
  /-- Whoever entered this code has seen that the script instance of `self` is there, and nothing has run
  between. Not so in a lambda, which is called later than it is made, and behind defaults. -/
  live : Bool := false
  /-- The key of the entry whose code this is (`Names.row`), and the lambdas in it in the order of
  the source, by which they are called. -/
  entry   : Lean.Name := .anonymous
  lambdas : Unit → List UInt32 := fun _ => []
  /-- The type parameters around it. -/
  Δ    : Env := []
  inside : Inside := {}
  /-- Set where a type can stand as well as a value: it stops where a type does. Then no name in
  it has a value, and no error is one of a value. -/
  unlessType : Option (Judge St Unit) := none

/-- The node `n` is not known, and `r` says why. -/
def Step.refused (n : UInt32) (r : Judge St Empty) : Step :=
  .leaf n (α := fun _ => Empty) (do let e ← r; nomatch e) fun _ e _ => nomatch e

namespace Cx
variable (c : Cx)

@[inline] def site : Site := c.here.site
@[inline] def at_ (n : UInt32) : Place := ⟨c.site.piece, .node n⟩
@[inline] def loc (n : UInt32) : CoreK.Loc :=
  .code c.decl (match c.site.piece with | .body b => some b.role | .decl _ => none) (.node n)
@[inline] def where_ : Where := { piece := c.site.piece, Δ := c.Δ }

/-! ## Values where they are wanted -/

/-- The node `n` has been worked out, and its value is wanted here. -/
def value (n : UInt32) : Step := .value c.where_ c.N c.loc n

/-- `m` works the node `n` out, whose place wants what `goal` says. -/
def valueFor (n : UInt32) (goal : Judge St (Option View)) (m : Step) : Step :=
  (Step.want n goal).seq (m.seq (c.value n))

/-! ## What is not there -/

/-- The tree has a hole at `n`, which the parser has reported. -/
def hole (_ : Cx) (n : UInt32) : Step := .refused n (.stop (.syntax n))

/-- The form at `n` belongs to a part that is not written yet, or not for this. -/
def unwritten (part : String) (n : UInt32) : Step := .refused n do
  if let some j := c.unlessType then j
  Check.unwritten part (c.at_ n)

/-- The code stands in the class `p` itself, so whoever entered it has seen to it that `p` is
initialized. The code of a class, a struct or an interface inside of `p` can run before (§5.2.1). -/
def runsIn (p : DeclId) : Judge St Bool := do go (← around c.site.decl)
where
  go : List DeclId → Judge St Bool
    | [] => return false
    | d :: ds => do
      if (← decl? d).any (·.kind matches .cls | .struct_ | .iface | .enum_) then return d == p else go ds

end Cx

end Check

namespace Syntax

def Expr.id : Expr → UInt32
  | .name l _ | .super l | .self l | .literal l _ | .getNode l _ | .array l _ | .dict l _ | .paren l _ | .lambda l .. | .postfix l ..
  | .binary l .. | .unary l .. | .await l _ | .cast l .. | .typeTest l .. | .ternary l .. | .type l _ | .hole l _ => l.id

def Link.id : Link → UInt32
  | .member l _ | .call l _ | .subscript l _ | .typeArgs l _ | .try_ l => l.id

end Syntax
