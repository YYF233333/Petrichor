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
  block : Emit.Writer.Outer
  epoch : Nat

/-- A place in the block around two arms that a way into them, or an arm, can fill with a value
which lives to the end of the statement (§4.3.1). -/
structure Room where
  var  : CoreE.EVar
  /-- `Empty+A`. -/
  type : CoreK.TyId
  /-- What stands there at the end of each arm. -/
  yes  : Code
  no   : Code

/-- How the code parts into two arms. -/
inductive Fork where
  /-- `case e`, whose two tags are these, with names for their parts. -/
  | split (e : Code) (yes no : String × List CoreE.EVar)
  /-- `e` jumps to them, with what has been shown there. -/
  | ways (e : Code) (yes no : CoreE.Label × List CoreE.JParam) (rooms : List Room)

/-- By a `bool`. -/
def Fork.value (c : Val (.builtin .bool)) : Fork := .split (.atom c.x.atom) ("true", []) ("false", [])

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
  | cond {n : UInt32} {x y : Shape} (c : Fork) (a : Opened) (p : Parts x) (b : Opened) (q : Parts y) (spot : Mark) :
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
  ({ block := w.hand, epoch := w.epoch }, { w.back outer with epoch := start })

/-- Ends the arm with the value that `m` gives: the block, the value, and the temporaries of which
somebody could see that they go before the statement ends. -/
def Opened.finish {t : Ty} (a : Opened) (m : W (Val t)) (loc : CoreK.Loc) : W (Emit.Writer.Outer × CoreK.Atom × List CoreE.EVar) := do
  let outer ← modifyGet (·.enter a.block)
  modify ({ · with epoch := a.epoch })
  let v ← m
  let v ← modifyGet (·.keep v.x loc true false)
  let w ← get
  let b := w.hand
  modify (·.back outer)
  return (b, v.atom, (w.held b.floor b.frames).filter fun x => (w.tables.weight (w.types.getD x.toNat 0)).seen)

/-- An empty place in the block at hand, for an `i`. A join takes over what its ways hold in the
order in which they got it, which can be another on each. In a place that was there before them, it
has one. -/
def vacate (i : CoreK.TyId) : W CoreE.EVar := do
  let e ← modifyGet (·.emptyPlus i)
  let y ← modifyGet (·.fresh "e" e)
  modify (·.push (.bind [y] (.op (.empty e) [] .none)))
  return y

/-- The value of the arm that is taken: `a` where the test holds, and `b` where it does not. -/
def Fork.run (N : Names) (f : Fork) {t : Ty} (a b : Opened) (yes no : W (Val t)) (loc : CoreK.Loc) : W (Val t) := do
  let i ← N.id t
  let (a, x, as) ← a.finish yes loc
  let (b, y, bs) ← b.finish no loc
  let parts (a b : Code) : Code := match f with
    | .split e (s, xs) (t, ys) => .case e [(s, xs, a), (t, ys, b)]
    | .ways e (l, ps) (m, qs) _ => .join [(l, ps, a), (m, qs, b)] e
  let rooms := match f with | .ways _ _ _ rooms => rooms | _ => []
  if rooms.isEmpty && as.isEmpty && bs.isEmpty then
    let a ← modifyGet (·.whole a (.atom x))
    let b ← modifyGet (·.whole b (.atom y))
    return .ofVar' t (← modifyGet (·.bind "t" i (parts a b)))
  -- Each temporary gets a place around both arms, which the other arm leaves empty.
  let room (mine : Bool) (x : CoreE.EVar) : W Room := do
    let w ← get
    let i := w.types.getD x.toNat 0
    let (i, empty) := match w.tables.types[i.toNat]? with | some (.emptyPlus a) => (a, true) | _ => (i, false)
    let e ← vacate i
    let type ← modifyGet (·.emptyPlus i)
    let put : Code := .replace e (.atom (.var x))
    let full : Code := if empty then put else .op (.full type) [put] .none
    return { var := e, type, yes := if mine then full else .atom (.var e), no := if mine then .atom (.var e) else full }
  let rooms := rooms ++ (← as.mapM (room true)) ++ (← bs.mapM (room false))
  let to ← modifyGet (·.label "next")
  -- What stands in the arm is moved out of it, so it is held no more where its scope ends.
  let a ← modifyGet (·.whole a (.jump to (.atom x :: rooms.map (·.yes))))
  let b ← modifyGet (·.whole b (.jump to (.atom y :: rooms.map (·.no))))
  let z ← modifyGet (·.fresh "t" i)
  let ps ← rooms.mapM fun r => do return (← modifyGet (·.fresh "kept" r.type), r.type, CoreE.Hold.at r.var)
  let own := N.owns t
  modify (·.push (.next to ((z, i, if own then .append else .none) :: ps) (parts a b)))
  return .ofVar' t { atom := .var z, type := i, own }

end Check
