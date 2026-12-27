module

public import Types.Spec.Common

public section

/-
Values that are built for the type which their place wants (§3.2.1), where that type is only
known after they have been looked at: `[1, 1.5]` without a target, `None if c else x`, an
argument on which the choice of a constructor depends.

`Shape` records the information available before the type is settled. How it becomes a value of a type is in `Front.Check.Goal`. The relations of the type
layer read a shape as sources (`Shape.srcs`), of which a conditional has one for each arm.

Where the target is known from the start, nothing waits: the steps of a literal give each
item its goal, and `Step.resolve` checks it.
-/

namespace Check
open Types

/-- For questions settled by the shape of a type alone, without
consulting declarations, such as whether a built-in array is native. -/
def noDecls : Hier where
  objectId := 0
  refCountedId := 0
  resourceId := 0
  packedSceneId := 0
  nodeId := 0
  conversionErrorId := default
  cancelReasonId := default
  positional _ := 0
  cls? _ := none
  iface? _ := none
  struct? _ := none
  enum? _ := none
  engineEnum? _ _ := none
  fieldTy? _ _ := none
  caseNumber? _ _ := none
  memberNames _ := []
  member? _ _ := none
  declCount _ := 0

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

end Check
