module

public import Front.Check.Program.Body.Place

public section

/- A checked iteration becomes a scope for its source and a loop with a private
cursor. No cursor or source name can be assigned by the user's body (§4.5.2). -/

namespace Front.Check.Program.Selected
open Types Out Syntax _root_.Check

def fresh (t : Ty) : Making VarId := do
  let x := (← get).size
  modify (·.push { name := "kept", type := t })
  return x

namespace Iterate
open _root_.Check.Builtin (of1 of2 of3 int)

/-- The step only computes the next private index. The next length check and
read occur at the head, after this round's bindings have been released. -/
structure Cursor where
  setup : List (VarId × Exp)
  index : VarId
  more : Exp
  item : Exp
  next : Exp

def num (i : Int64) : Exp := .const int (.int i)

def op {ts : List Ty} {t : Ty} (p : Out.Place) (f : Form ts t) (es : List Exp) : Exp :=
  .op p { form := f } es

def less (p : Out.Place) (i n : Exp) : Exp :=
  op p (of2 (core .ltInt) (.arg 0) (.arg 1) : Form [int, int] _) [i, n]

def plusOne (p : Out.Place) (i : Exp) : Exp :=
  op p (of2 (core .addInt) (.arg 0) (.int 1) : Form [int] _) [i]

def indexed {t s : Ty} (p : Out.Place) (source : Exp) (size : Form [t] int) (read : Form [t, int] s) :
    Making Cursor := do
  let owner ← fresh t
  let index ← fresh int
  let xs := Exp.var owner t
  let i := Exp.var index int
  return { setup := [(owner, source), (index, num 0)], index, more := less p i (op p size [xs])
           item := op p read [xs, i], next := plusOne p i }

open _root_.Check.Builtin.Container (checkedStep nextIn)

def range (p : Out.Place) (start stop : Exp) (stride : Option Exp) : Making Cursor := do
  let index ← fresh int
  let last ← fresh int
  let setup := [(index, start), (last, stop)]
  let i := Exp.var index int
  let end_ := Exp.var last int
  let some stride := stride | return { setup, index, item := i, more := less p i end_, next := plusOne p i }
  let step ← fresh int
  let args := [i, end_, Exp.var step int]
  let cond : Form [int, int, int] Builtin.bool := of3 Library.rangeHas (.arg 0) (.arg 1) (.arg 2)
  return { setup := setup ++ [(step, op p checkedStep [stride])], index
           more := op p cond args, item := i, next := op p nextIn args }

def applyStep (c : At) (n : UInt32) (t : Ty) (step : ItemStep) (value : Exp) : Judge St Exp := do
  match step with
  | .same => return value
  | .convert h => return converted c.at_ n h value
  | .receive f => return op (c.at_ n) f [value]
  | .test sure ours =>
    let some v := castOf (c.at_ n) sure ours t value | lost c n
    let required : Form [.option t] t := Builtin.promised "CastFailed" (.arg 0)
    return op (c.at_ n) required [v]

/-- Bind all items in source order. A test that depends on a live object
remains in the expression for the selected round (§3.2.4). -/
def inputs (c : At) (n : UInt32) (t : Ty) : {ss : List Check.Shape} → IterItems ss → PartsAll ss →
    Making (List ((VarId × Exp) × Exp))
  | _, .nil, .nil => pure []
  | s :: _, .cons b step bs, .cons p ps => do
    let item := built c.at_ b p
    let x ← fresh item.type
    let take ← applyStep c (if step matches .convert .. then s.at_ else n) t step (.var x item.type)
    return ((x, item), take) :: (← inputs c n t bs ps)

/-- Each source element is evaluated once and retained until the loop ends.
The list has no array identity or storage type (§3.2.4). -/
def literal (p : Out.Place) (t : Ty) (xs : List ((VarId × Exp) × Exp)) : Making Cursor := do
  let index ← fresh int
  let i := Exp.var index int
  let rec select (j : Nat) : List Exp → Exp
    | [] => num 0
    | [x] => x
    | x :: xs => .pick (less p i (num (.ofNat (j + 1)))) x (select (j + 1) xs) t
  return { setup := xs.map (·.1) ++ [(index, num 0)], index, item := select 0 (xs.map (·.2))
           more := less p i (num (.ofNat xs.length)), next := plusOne p i }

def cursor (c : At) (n : UInt32) (e : Expr) (t : Ty) (plan : IterSource) : Making Cursor := do
  let p := c.at_ n
  let value (x : Expr) : Judge St Exp := do taken c x.id (← expr c x)
  match plan with
  | .range =>
    let .postfix _ _ [.call _ args] := e | lost c n
    match args with
    | [.value stop] => range p (num 0) (← value stop) none
    | [.value start, .value stop] => range p (← value start) (← value stop) none
    | [.value start, .value stop, .value step] => range p (← value start) (← value stop) (some (← value step))
    | _ => lost c n
  | .count => range p (num 0) (← value e) none
  | .indexed size read => indexed p (← value e) size read
  | .keys (box := box) keys =>
    let d ← fresh box
    let rest ← indexed p (op p keys.snapshot [.var d box]) (of1 (Library.array_size keys.item) (.arg 0)) keys.read
    return { rest with setup := (d, ← value e) :: rest.setup }
  | .literal (ss := ss) bs =>
    let ⟨_, parts⟩ ← expr c e
    let some (.array ps) := parts.on (.array e.id ss) | lost c n
    literal p t (← inputs c n t bs ps)
  | .custom .. => lost c n

def makeBox : Form [.variant] (.builtin .bareArray) :=
  Builtin.newBareArray [.arg 0 (by simp)]

def readBox : Form [.builtin .bareArray] .variant :=
  let arr := of1 Builtin.asArray (.arg 0)
  Builtin.Container.require (of2 (core .eqInt) (of1 (Library.array_size .variant) arr) (.int 1)) "BoxChanged"
    (of2 (Library.array_at .variant) arr (.int 0))

def custom (c : At) (n : UInt32) (x : LocalId) (e : Expr) (plan : Iteration)
    (init next : IterCall (.builtin .bareArray)) (get : IterCall .variant) (body : List Stm) : Making Stm := do
  let p := c.at_ n
  let source ← taken c e.id (← expr c e)
  let owner ← fresh source.type
  let state ← fresh .variant
  let started ← fresh (.builtin .bool)
  let more ← fresh (.builtin .bool)
  let box ← fresh (.builtin .bareArray)
  let call {wants : Ty} (m : IterCall wants) (arg : Exp) : Exp :=
    .call p (.dispatch (.on (.var owner source.type)) m.owner m.fn) [if m.param == wants then arg else op p m.pass [arg]]
  let boxed := Exp.var box (.builtin .bareArray)
  let item ← applyStep c n plan.type.ty plan.step (call get (.var state .variant))
  if item.type != plan.type.ty then lost c n
  let step : Stm := .scope [(box, op p makeBox [.var state .variant])] [
    .if_ (.var started (.builtin .bool)) none
      [.set more (call next boxed)]
      [.set started (bool true), .set more (call init boxed)],
    .set state (op p readBox [boxed])
  ]
  let round : List Stm := [.bind more (bool false), step, .if_ (.var more (.builtin .bool)) none [] [.break_], .bind x item] ++ body
  return .scope [(owner, source), (state, op p (Builtin.null (Γ := [])) []), (started, bool false)]
    [.while_ (bool true) (some true) round]

def loop (c : At) (n : UInt32) (x : LocalId) (e : Expr) (body : List Stm) : Making Stm := do
  let plan ← look (.iteration n)
  if let .custom init next get := plan.source then
    return ← custom c n x e plan init next get body
  let first ← known n
  let q ← cursor c n e plan.type.ty plan.source
  if first == some false then return .block (q.setup.map fun (x, e) => .bind x e)
  let item ← applyStep c n plan.type.ty plan.step q.item
  if item.type != plan.type.ty then lost c n
  -- The cursor is independent of x. Even continue takes the updated cursor.
  let round : List Stm := [Stm.bind x item, .set q.index q.next] ++ body
  let only := first == some true && endsLoop body
  let loop := Stm.while_ (if only then bool true else q.more) (if only then some true else none) round
  return .scope q.setup [loop]

end Iterate
end Front.Check.Program.Selected
