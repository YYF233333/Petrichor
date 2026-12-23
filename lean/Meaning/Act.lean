/-
The operations by which the rules of chapters 4 and 5 touch the state. `Meaning.Method` and
`Meaning.Run` use these and never take `M` apart.

A run is a tree (`Run`): it ends, or it asks the outside for something and goes on from each
answer, in the world as the outside leaves it. It also names the bodies that it enters and does not
go into them. `Program.enter` does that, for as many steps as there are, so a loop that never
ends is there as well: as its runs of every length.
-/
import Meaning.Tree
import Meaning.Value

namespace Meaning
open CoreK (Value)

/-- §4.1.3.1 How a body ends without a result. -/
inductive Out where
  /-- §4.1.3.1c Logged already. No code can catch it. -/
  | fault
  /-- §4.1.3.1 The task is stopped. No code can catch this either. -/
  | cancelled
  /-- §4.1.3.1 Not of the language: the case is not stated, or the tree is not legal. -/
  | later (what : String)
  deriving DecidableEq, Repr, Inhabited

/-- §4.3.1.1b §4.3.1.2a What a running body has. -/
structure Frame where
  /-- §4.1.3.1a -/
  place : At → CoreK.Loc
  self : Option Value := none
  /-- §2.6.3.2e The class that the code is written in. -/
  cls : Option Types.DeclId := none
  /-- §4.3.1.2a The variables and parameters, the last one that was reached first. -/
  locals : List (Local × Option Value) := []
  /-- §4.3.1.1b What the statement has made so far, the last one first. -/
  temps : List Value := []

/-- §4.1.3.2a -/
structure State where
  world : World
  frame : Frame

/-- §4.1.3.2b What a body can enter, with the place that a layer too many is an error of. -/
inductive Enter where
  /-- §4.1.3.2b1 -/
  | func (loc : At) (c : Class) (f : Func) (self : Option Value) (args : List Value)
  /-- §4.1.3.2b2 A first value, or the default of a field, which has no class here. It has no place of its own to be called from. -/
  | init (loc : At) (c : Option Class) (v : Var) (self : Option Value)
  /-- §5.2.2.1 -/
  | setup (loc : At) (c : Class)
  /-- §3.6.3.2 -/
  | const (c : Class) (v : Var)
  /-- §4.3.1.1c A round of a loop and those after it, in the layer of its function. -/
  | round (cond : Expr) (body : List Stmt)
  /-- §4.3.1.4 What was in a container goes, as this has ended or has given it up. -/
  | emptied (items : Items)
  /-- §4.3.1.4 §6.3.2.3 The last hold on an object is gone, or it is freed. -/
  | ended (object : Nat)

/-- §4.3.1.2d What comes back: a value, or of a loop the one that a `return` in it gives. -/
@[reducible] def Enter.Gives : Enter → Type
  | .round .. => Option Value
  | .emptied _ | .ended _ => Unit
  | _ => Value

/-- §4.1.2.1 What only the outside can say. While it is asked, it does whatever is legal (`Meaning.Course`). -/
inductive Ask where
  /-- §4.3.1.1b How the task ends that `func(args)` starts. -/
  | wait (func : Member) (args : List Value)
  /-- §4.3.1.4 Which of the entries of a dictionary that are left goes next, by its place among them. -/
  | next (left : Nat)
  /-- §4.1.2.4a What a read of a slot of the type `t` gives while the old value of this slot goes. The text leaves it open. It is a value of
  the type, and not the old one, which nobody holds any more. `done`: the new value, which is in the slot. -/
  | slot (t : Types.Ty)
  /-- §4.5.1d What stands for a resource of the class `cls` in a copy that `duplicate_deep` makes with this mode: a new one that the engine
  has made of it, or, with `done`, the resource itself. -/
  | copy (resource : Value) (cls : String) (mode : Int64)
  /-- §4.1.2.2 To go on. It is told of a line, an error, an object that was made or is gone, or a property that is read or was written, and
  code of others can run by it: one that hears of the line, a destructor, an accessor. -/
  | tells (o : Obs)
  deriving DecidableEq, Repr

/-- §4.1.3.1 -/
inductive Answer where
  | value (v : Value)
  /-- §4.1.3.1b Its error is reported where it happened. -/
  | failed
  /-- §4.3.1.1b The one who asks is stopped. -/
  | cancelled
  /-- §4.3.1.4 -/
  | nth (i : Nat)
  /-- §4.1.2.2 -/
  | done
  deriving DecidableEq, Repr

/-- §4.1.1.1b What a run does next. -/
inductive Run (α : Type) where
  | done (x : α)
  /-- `w` is the world that the outside gets. -/
  | asks (q : Ask) (w : World) (go : Answer → World → Run α)
  | enters (what : Enter) (s : State) (go : Except Out what.Gives × State → Run α)
  /-- No steps are left. The run is in its middle: nothing is let go, and nobody is told. -/
  | cut

/-- §4.1.1.1b -/
def Run.bind {α β : Type} (r : Run α) (f : α → Run β) : Run β :=
  match r with
  | .done x => f x
  | .asks q w go => .asks q w fun a w => (go a w).bind f
  | .enters e s go => .enters e s fun r => (go r).bind f
  | .cut => .cut

instance : Monad Run where
  pure := .done
  bind := .bind

/-- §4.1.2.1 The state outlives a failure: what was done before it stays done. -/
abbrev M := ExceptT Out (StateT State Run)

/-- §4.1.3.2b -/
def goInto (what : Enter) : M what.Gives := ExceptT.mk fun s => .enters what s .done

/-- §4.1.3.1 -/
def later {α : Type} (what : String) : M α := throw (.later what)

/-! ## The world -/

/-- §4.1.2.1 -/
def world : M World := return (← get).world

/-- §4.1.2.1 -/
def onWorld (f : World → World) : M Unit := modify fun s => { s with world := f s.world }

/-- §4.1.2.1 -/
def fromWorld {α : Type} (f : World → World × α) : M α := do
  let (w, x) := f (← world)
  onWorld fun _ => w
  return x

/-- §4.1.2.1 §4.1.3.1 §4.3.1.2e The one place where a rule gives control away. Meanwhile all that is held stays held. -/
def ask (q : Ask) : M Answer := ExceptT.mk fun s => .asks q s.world fun a w => .done (.ok a, { s with world := w })

/-- §4.1.2.2 -/
def say (o : Obs) : M Unit := do
  onWorld (World.say o)
  let .done ← ask (.tells o) | later "no answer to what is told"

/-- §4.1.3.1a §4.1.3.1b Reports a program error, before anything is released. -/
def fault {α : Type} (kind : String) (loc : At) : M α := do
  say (.fault kind ((← get).frame.place loc))
  throw .fault

/-- §4.1.3.1 §4.1.3.2a §4.3.1.1b An `await` at `loc`. The layer of its function is none while it waits, and has to have room again. -/
def waitFor (loc : At) (func : Member) (args : List Value) : M Value := do
  onWorld fun w => { w with depth := w.depth - 1 }
  let answer ← ask (.wait func args)
  let room := (← world).depth < 1024
  onWorld fun w => { w with depth := w.depth + 1 }
  if !room then fault "CallDepth" loc
  match answer with
  | .value v => return v
  | .failed => throw .fault
  | .cancelled => throw .cancelled
  | .nth _ | .done => later "no answer to a wait"

/-! ## Letting go -/

/-- §4.2.2.1 §4.3.1.4 A place gives these values up, one after the other, and the parts of each in the reverse of their order. What
nobody holds any more ends, with all that it leads to, before the next one goes. -/
def release (vs : List Value) : M Unit :=
  (vs.flatMap fun v => (World.held v).reverse).forM fun v => do
    onWorld (World.addTo (-1) · v)
    let w ← world
    match v with
    | .handle n => match w.boxes[n]? with
      | some { holds := 0, items, .. } =>
        onWorld fun w => { w with boxes := w.boxes.modify n fun b => { b with items := .array #[] } }
        goInto (.emptied items)
      | _ => return
    | v => match World.object? v with
      | some n => if (w.objects[n]?).any fun o => o.holds == 0 && o.counted && o.alive && !o.ending then goInto (.ended n)
      | none => return

/-- §4.3.1.4 Of an entry the value goes before the key, and which entry goes next the host says. There are `n`. -/
def releaseEntries : Nat → List (Value × Value) → M Unit
  | 0, _ => return
  | n + 1, es => do
    let i ← if n == 0 then pure 0 else match ← ask (.next es.length) with
      | .nth i => pure i
      | _ => later "no answer to the next entry"
    let some (k, x) := es[i]? | later "no such entry"
    release [x, k]
    releaseEntries n (es.eraseIdx i)

/-- §4.3.1.4 -/
def releaseItems : Items → M Unit
  | .array xs => release xs.toList
  | .dict es => if (Items.dict es).values.all (World.held · |>.isEmpty) then return else releaseEntries es.size es.toList

/-! ## Temporaries -/

/-- §4.3.1.1b A value that is held already, from now on by the statement. -/
def handedOver (v : Value) : M Value := do
  modify fun s => { s with frame := { s.frame with temps := v :: s.frame.temps } }
  return v

/-- §4.3.1.1a §4.3.1.1b -/
def keep (v : Value) : M Value := do
  onWorld (·.hold v)
  handedOver v

/-- §4.3.1.1b The place of the last temporary, which is the value of the expression just evaluated: each keeps
its value last. -/
def last : M Nat := return (← get).frame.temps.length

/-- §4.3.1.1b What is put into a new array, dictionary, struct or payload is taken over by it and no longer
kept by itself. -/
def takeOver (places : List Nat) : M Unit := do
  let temps := (← get).frame.temps
  let rest := temps.zipIdx.map fun (v, i) => if places.contains (temps.length - i) then .unit else v
  let taken := temps.zipIdx.filterMap fun (v, i) => if places.contains (temps.length - i) then some v else none
  modify fun s => { s with frame := { s.frame with temps := rest } }
  release taken

/-- §4.3.1.1b §4.3.1.2d `x`, and `after` whichever way it ends. -/
def finally_ {α : Type} (x : M α) (after : M Unit) : M α :=
  ExceptT.mk do
    let r ← x.run
    match ← after.run with
    | .ok _ => return r
    | .error e => return .error e

/-- §5.1.2.2d3 `x`, and `after` where it fails. -/
def onFailure {α : Type} (x : M α) (after : M Unit) : M α :=
  ExceptT.mk do
    match ← x.run with
    | .ok v => return .ok v
    | .error (.later what) => return .error (.later what)
    | .error e => match ← after.run with
      | .ok _ => return .error e
      | .error e => return .error e

/-- §5.2.2.1d1 `x`, and what it leaves behind when it ends well or not. -/
def whether {α : Type} (x : M α) (good bad : World → World) : M α :=
  ExceptT.mk do
    let r ← x.run
    modify fun s => { s with world := (match r with | .ok _ => good | .error _ => bad) s.world }
    return r

/-- §4.1.3.1d `x` as an entry by itself, whose error ends there. -/
def byItself (x : M Value) : M Unit :=
  ExceptT.mk do
    match ← x.run with
    | .ok v => (release [v]).run
    | .error (.later what) => return .error (.later what)
    | .error _ => return .ok ()

/-- §4.3.1.1b One simple statement or first value: at its end, what it has made goes, the last first. -/
def statement {α : Type} (x : M α) : M α := do
  let outer := (← get).frame.temps
  modify fun s => { s with frame := { s.frame with temps := [] } }
  finally_ x do
    let mine := (← get).frame.temps
    modify fun s => { s with frame := { s.frame with temps := outer } }
    release mine

/-! ## Variables -/

/-- §2.3.3b -/
def self : M Value := do
  let some v := (← get).frame.self | later "§2.3.3b refuses `self` here"
  return v

/-- §4.3.1.2a A variable comes to be, with a value or without. -/
def declare (x : Local) (v : Option Value) : M Unit := do
  if let some v := v then onWorld (·.hold v)
  modify fun s => { s with frame := { s.frame with locals := (x, v) :: s.frame.locals } }

/-- §3.7.1.1 -/
def readLocal (x : Local) : M Value := do
  let some v := ((← get).frame.locals.lookup x).join | later "§3.7.1.1 refuses a variable without a value"
  return v

/-- §4.3.1.2b The new value is in the slot before the old one goes, and the variable keeps its turn. -/
def writeLocal (x : Local) (v : Value) : M Unit := do
  let old := ((← get).frame.locals.lookup x).join
  onWorld (·.hold v)
  modify fun s =>
    { s with frame := { s.frame with locals := s.frame.locals.map fun l => if l.1 == x then (x, some v) else l } }
  release old.toList

/-- §4.3.1.2d At the end of a block its variables go, the last one first. -/
def block {α : Type} (x : M α) : M α := do
  let outer := (← get).frame.locals.length
  finally_ x do
    let (mine, rest) := (← get).frame.locals.splitAt ((← get).frame.locals.length - outer)
    modify fun s => { s with frame := { s.frame with locals := rest } }
    release (mine.filterMap (·.2))

/-- §4.1.3.2a §4.1.3.2b3 §4.3.1.2d A body as one more layer, called at `loc`. Its result comes with one hold, which the
caller takes over. At its end the variables go in reverse, then the parameters from right to
left. -/
def layer (loc : At) (cls : Option Types.DeclId) (place : At → CoreK.Loc) (self : Option Value) (args : List Value) (body : M Value) : M Value := do
  let caller ← get
  if 1024 ≤ caller.world.depth then fault "CallDepth" loc
  let locals := (args.zipIdx.map fun (v, x) => (x, some v)).reverse
  set { world := { args.foldl World.hold caller.world with depth := caller.world.depth + 1 }, frame := { place, self, cls, locals } : State }
  finally_ body do
    let mine := (← get).frame.locals
    modify fun s => { s with frame := { s.frame with locals := [] } }
    release (mine.filterMap (·.2))
    modify fun s => { caller with world := { s.world with depth := s.world.depth - 1 } }

/-- §3.6.3.2 A constant is worked out as the class is loaded, apart from what runs. Its errors are the compiler's, and
nothing in it can be seen. -/
def atLoad (x : M Value) : M Value := do
  let caller ← get
  set { world := { caller.world with depth := 0 }, frame := { place := fun _ => .none } : State }
  let v ← finally_ x (modify fun s => { caller with world := { s.world with depth := caller.world.depth } })
  if (← world).log.size != caller.world.log.size then later "§3.6.3.1 refuses this constant"
  return v

end Meaning
