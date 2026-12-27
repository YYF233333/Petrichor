module

public import Front.Check.Goal
public import Front.Check.Here

public section

/-
What stays the same all through one body, and the steps that every part puts together.

The parts of the checker do not call each other. Each gives steps for the forms of the
language that are its own, and gets the steps of what is inside as arguments.
`Front.Check.Walk` goes through the tree and puts them together:

- a step that works out the expression `e` leaves the node `e.id` known (`Got`): with a type,
  waiting for one, or not at all;
- `valueFor` checks it against the requested type. After `value`, `look (.type e.id)`
  gives its type.
-/

namespace Check
open Types CoreK Out Syntax

/-- What a statement stands in. -/
structure Inside where
  /-- The node of the function, to whose `WayKind.out` each `return` leads. -/
  fn    : UInt32 := 0
  lambda : Bool := false
  async : Bool := false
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
  /-- Where the body stands, with its scopes. -/
  here : Here
  /-- The type of `self`. -/
  view : View := .void
  /-- The type parameters around it. -/
  Δ    : Env := []
  inside : Inside := {}
  /-- Set where a type can stand as well as a value: it stops where a type does. Then no name in
  it has a value, and no error is one of a value. -/
  unlessType : Option (Judge St Unit) := none
  inAssert : Bool := false

/-- The original tree supplies source positions. The grouped tree is paired with
the state whose slots refer to its nodes. Both the summary and the selected code
consume this result, including when the body failed. -/
inductive Inspection (b : Front.BodyId) where
  | missing
  | blocked (why : Reason) (reports : List Diag)
  | ready (decl : Front.Decl) (context : Cx) (source tree : b.role.Tree) (state : St) (reports : List Diag)

/-- The node `n` is not known, and `r` says why. -/
def Step.refused (n : UInt32) (r : Judge St Empty) : Step :=
  .typed n do nomatch ← r

namespace Cx
variable (c : Cx)

@[inline] def site : Site := c.here.site
@[inline] def at_ (n : UInt32) : Place := ⟨c.site.piece, .node n⟩
@[inline] def where_ : Where := { piece := c.site.piece, Δ := c.Δ }

def lexicalObject : Option View :=
  if c.site.self && c.view matches .cls .. then some c.view else none

def extraOperand : Option Builtin.Extra → Option View
  | some .self => c.lexicalObject
  | some .selfOrNone => some (.option (c.lexicalObject.getD Builtin.object.unnamed))
  | none => none

/-- A bare static method takes its target from `self` only along the class line (§2.6.3). -/
def selectsStatic (owner : DeclId) : Judge St Bool := do
  if !c.site.self then return false
  let .cls (.script self) _ := c.view | return false
  climb (fun d => pure (d == owner)) (← walkBound) self

/-! ## Values where they are wanted -/

/-- The node `n` has been worked out, and its value is wanted here. -/
def value (n : UInt32) : Step := .record n (.made <$> made c.where_ n)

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

end Cx

end Check

namespace Syntax

def Expr.id : Expr → UInt32
  | .name l _ | .super l | .self l | .literal l _ | .getNode l _ | .array l _ | .dict l _ | .paren l _ | .lambda l .. | .postfix l ..
  | .binary l .. | .unary l .. | .await l _ | .cast l .. | .typeTest l .. | .ternary l .. | .type l _ | .hole l _ => l.id

def Link.id : Link → UInt32
  | .member l _ | .call l _ | .subscript l _ | .typeArgs l _ | .try_ l => l.id

end Syntax
