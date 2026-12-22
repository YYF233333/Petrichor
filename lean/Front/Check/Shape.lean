import Front.Check.Typed
import Types.Spec.Common

/-
Values that are built for the type which their place wants (§3.2.1), where that type is only
known after they have been looked at: `[1, 1.5]` without a target, `None if c else x`, an
argument on which the choice of a constructor depends.

`Shape` is what is known of such an expression, and `Parts s` are the values that it is made
of. How it becomes a value of a type is in `Front.Check.Goal`. The relations of the type
layer read a shape as sources (`Shape.srcs`), of which a conditional has one for each arm.

Where the target is known from the start, nothing waits: the steps of a literal give each
item its goal, and `Step.deliver` converts it.
-/

namespace Check
open Types Out

/-! ## What is known -/

/-- `at_` is the node where an error with it stands. -/
inductive Shape where
  /-- It has a type of its own. -/
  | val (at_ : UInt32) (t : View) (o : Origin)
  /-- `None` or `null`. -/
  | none (at_ : UInt32)
  | some (at_ : UInt32) (s : Shape)
  | ok (at_ : UInt32) (s : Shape)
  | err (at_ : UInt32) (s : Shape)
  | array (at_ : UInt32) (es : List Shape)
  /-- As many values as keys. -/
  | dict (at_ : UInt32) (ks vs : List Shape)
  /-- `a if c else b`. -/
  | cond (at_ : UInt32) (a b : Shape)
  deriving Inhabited

def Shape.at_ : Shape → UInt32
  | .val n .. | .none n | .some n _ | .ok n _ | .err n _ | .array n _ | .dict n .. | .cond n .. => n

mutual

/-- What the rules of §3.2.3 see: a conditional gives each of its arms, and `Some` of one is
`Some` of each. -/
def Shape.srcs : Shape → List Src
  | .val _ t o => [.val o t.ty]
  | .none _ => [.none]
  | .some _ s => s.srcs.map .some
  | .ok _ s => s.srcs.map .ok
  | .err _ s => s.srcs.map .err
  | .array _ es => [.array (Shape.allSrcs es)]
  | .dict _ ks vs => [.dict (Shape.allSrcs ks) (Shape.allSrcs vs)]
  | .cond _ a b => a.srcs ++ b.srcs

def Shape.allSrcs : List Shape → List Src
  | [] => []
  | s :: ss => s.srcs ++ Shape.allSrcs ss

end

mutual

/-- The types that its values have, for a report. -/
def Shape.types : Shape → List Ty
  | .val _ t _ => [t.ty]
  | .none _ => []
  | .some _ s | .ok _ s | .err _ s => s.types
  | .array _ es => Shape.allTypes es
  | .dict _ ks vs => Shape.allTypes ks ++ Shape.allTypes vs
  | .cond _ a b => a.types ++ b.types

def Shape.allTypes : List Shape → List Ty
  | [] => []
  | s :: ss => s.types ++ Shape.allTypes ss

end

/-! What is known of a type, with `void` for what nothing tells. It decides which error an
expression without a type gets: evidence is missing, or there are two that disagree. -/

/-- What both know, if they agree. -/
def meld : Ty → Ty → Option Ty
  | .void, t | t, .void => some t
  | .option a, .option b => do return .option (← meld a b)
  | .option a, b | b, .option a => do return .option (← meld a b)
  | .array a, .array b => do return .array (← meld a b)
  | .dict a b, .dict c d => do return .dict (← meld a c) (← meld b d)
  | .result a b, .result c d => do return .result (← meld a c) (← meld b d)
  | a, b => if a = b then some a else none
termination_by a b => sizeOf a + sizeOf b

mutual

def Shape.outline : Shape → Option Ty
  | .val _ t _ => Option.some t.ty
  | .none _ => Option.some (.option .void)
  | .some _ s => do return .option (← s.outline)
  | .ok _ s => do return .result (← s.outline) .void
  | .err _ s => do return .result .void (← s.outline)
  | .array _ es => do return .array (← Shape.outlines es)
  | .dict _ ks vs => do return .dict (← Shape.outlines ks) (← Shape.outlines vs)
  | .cond _ a b => do meld (← a.outline) (← b.outline)

def Shape.outlines : List Shape → Option Ty
  | [] => Option.some .void
  | s :: ss => do meld (← s.outline) (← Shape.outlines ss)

end

/-! ## Its values -/

/-- A place in the code where a value has just been worked out, and where what becomes of it
is written once its type is known. -/
structure Mark where
  hole  : Nat
  epoch : Nat

/-- The code of an arm that waits for its end. -/
structure Opened where
  frames : List Emit.Frame
  last   : Option Code
  floor  : CoreE.EVar
  epoch  : Nat

mutual

/-- The values of a shape, each worked out where it stands in the source. A value has no spot
if nothing runs to work it out: a literal. -/
inductive Parts : Shape → Type where
  | val {n : UInt32} {t : View} {o : Origin} (v : Val t.ty) (spot : Option Mark) : Parts (.val n t o)
  | none {n : UInt32} : Parts (.none n)
  | some {n : UInt32} {s : Shape} (p : Parts s) : Parts (.some n s)
  | ok {n : UInt32} {s : Shape} (p : Parts s) : Parts (.ok n s)
  | err {n : UInt32} {s : Shape} (p : Parts s) : Parts (.err n s)
  | array {n : UInt32} {es : List Shape} (ps : PartsAll es) : Parts (.array n es)
  | dict {n : UInt32} {ks vs : List Shape} (ps : PartsAll ks) (qs : PartsAll vs) : Parts (.dict n ks vs)
  /-- `a` and `b` are the arms, behind the code that stands in them already. -/
  | cond {n : UInt32} {x y : Shape} (c : Val (.builtin .bool)) (a : Opened) (p : Parts x) (b : Opened) (q : Parts y) (spot : Mark) :
      Parts (.cond n x y)

inductive PartsAll : List Shape → Type where
  | nil : PartsAll []
  | cons {s : Shape} {ss : List Shape} (p : Parts s) (ps : PartsAll ss) : PartsAll (s :: ss)

end

/-- A hole for what will become of the value that has just been worked out. Whatever that is,
it can run other code, so no loan lasts beyond it. -/
def mark : W Mark := modifyGet fun w =>
  let epoch := w.epoch
  let (hole, w) := w.hole
  ({ hole, epoch }, w.ends)

/-- Goes on at the spot, and leaves it again. -/
def Mark.fill {α : Type} (s : Mark) (m : W α) : W α := do
  let outer ← modifyGet (·.into)
  let now := (← get).epoch
  modify ({ · with epoch := s.epoch })
  let a ← m
  modify fun w => { w.fill s.hole outer with epoch := now }
  return a

/-- Takes the code of a block away, to end it later. `outer` is what stood around it. -/
def openArm (outer : Emit.Writer.Outer) (start : Nat) : W Opened := modifyGet fun w =>
  ({ frames := w.frames, last := w.last, floor := w.floor, epoch := w.epoch }, { w.back outer with epoch := start })

/-- Ends the arm with the value that `m` gives. -/
def Opened.finish {t : Ty} (a : Opened) (m : W (Val t)) (loc : CoreK.Loc) : W (Block t) := do
  let outer ← modifyGet fun w =>
    (({ frames := w.frames, last := w.last, floor := w.floor } : Emit.Writer.Outer),
      { w with frames := a.frames, last := a.last, floor := a.floor, epoch := a.epoch })
  let v ← m
  v.give outer loc

end Check
