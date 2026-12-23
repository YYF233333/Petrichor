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
  /-- §4.3.1.2a The variables and parameters, the last one that was reached first. -/
  locals : List (Local × Option Value) := []
  /-- §4.3.1.1b What the statement has made so far, the last one first. -/
  temps : List Value := []

/-- §4.1.3.2a -/
structure State where
  world : World
  frame : Frame
  /-- How many layers are active. -/
  depth : Nat := 0

/-- §4.1.3.2b What a body can enter, with the place that a layer too many is an error of. -/
inductive Enter where
  /-- §4.1.3.2b1 -/
  | func (loc : At) (f : Func) (self : Option Value) (args : List Value)
  /-- §4.1.3.2b2 A first value, or the default of a field. It has no place of its own to be called from. -/
  | init (loc : At) (v : Var) (self : Option Value)
  /-- §5.2.2.1 -/
  | setup (loc : At) (c : Class)
  /-- §3.6.3.2 -/
  | const (c : Class) (v : Var)
  /-- §4.3.1.1c A round of a loop and those after it, in the layer of its function. -/
  | round (cond : Expr) (body : List Stmt)

/-- §4.3.1.2d What comes back: a value, or of a loop the one that a `return` in it gives. -/
@[reducible] def Enter.Gives : Enter → Type
  | .round .. => Option Value
  | _ => Value

/-- §4.1.2.1 What only the outside can say. While it is asked, it does whatever is legal (`Meaning.Course`). -/
inductive Ask where
  /-- §4.3.1.1b How the task ends that `func(args)` starts. -/
  | wait (func : Member) (args : List Value)
  deriving DecidableEq, Repr

/-- §4.1.3.1 -/
inductive Answer where
  | value (v : Value)
  /-- §4.1.3.1b Its error is reported where it happened. -/
  | failed
  /-- §4.3.1.1b The one who asks is stopped. -/
  | cancelled
  deriving DecidableEq, Repr

/-- §4.1.1.1b What a run does next. -/
inductive Run (α : Type) where
  | done (x : α)
  /-- `w` is the world that the outside gets. -/
  | asks (q : Ask) (w : World) (go : Answer → World → Run α)
  | enters (what : Enter) (s : State) (go : Except Out what.Gives × State → Run α)
  /-- A step is spent here, in this world. -/
  | passes (w : World) (next : Run α)
  /-- No steps are left. The run is in its middle: nothing is let go, and nobody is told. -/
  | cut

/-- §4.1.1.1b -/
def Run.bind {α β : Type} (r : Run α) (f : α → Run β) : Run β :=
  match r with
  | .done x => f x
  | .asks q w go => .asks q w fun a w => (go a w).bind f
  | .enters e s go => .enters e s fun r => (go r).bind f
  | .passes w r => .passes w (r.bind f)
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

/-- §4.1.3.1a §4.1.3.1b Reports a program error, before anything is released. -/
def fault {α : Type} (kind : String) (loc : At) : M α := do
  let place := (← get).frame.place loc
  onWorld (World.say (.fault kind place))
  throw .fault

/-- §4.1.2.1 §4.1.3.1 §4.3.1.2e The one place where a rule gives control away. Meanwhile all that is held stays held. -/
def ask (q : Ask) : M Value := do
  let answer : Answer ← ExceptT.mk fun s => .asks q s.world fun a w => .done (.ok a, { s with world := w })
  match answer with
  | .value v => return v
  | .failed => throw .fault
  | .cancelled => throw .cancelled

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
  onWorld fun w => taken.foldl World.letGo w

/-- §4.3.1.1b §4.3.1.2d `x`, and `after` whichever way it ends. -/
def finally_ {α : Type} (x : M α) (after : State → State) : M α :=
  ExceptT.mk do
    let r ← x.run
    modify after
    return r

/-- §5.2.2.1d1 `x`, and what it leaves behind when it ends well or not. -/
def whether {α : Type} (x : M α) (good bad : World → World) : M α :=
  ExceptT.mk do
    let r ← x.run
    modify fun s => { s with world := (match r with | .ok _ => good | .error _ => bad) s.world }
    return r

/-- §4.3.1.1b One simple statement or first value: at its end, what it has made goes, the last first. -/
def statement {α : Type} (x : M α) : M α := do
  let outer := (← get).frame.temps
  modify fun s => { s with frame := { s.frame with temps := [] } }
  finally_ x fun s =>
    { s with world := s.frame.temps.foldl World.letGo s.world, frame := { s.frame with temps := outer } }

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
  if let some old := old then onWorld (·.letGo old)

/-- §4.3.1.2d At the end of a block its variables go, the last one first. -/
def block {α : Type} (x : M α) : M α := do
  let outer := (← get).frame.locals.length
  finally_ x fun s =>
    let (mine, rest) := s.frame.locals.splitAt (s.frame.locals.length - outer)
    { s with world := (mine.filterMap (·.2)).foldl World.letGo s.world, frame := { s.frame with locals := rest } }

/-- §4.1.3.2a §4.1.3.2b3 §4.3.1.2d A body as one more layer, called at `loc`. Its result comes with one hold, which the
caller takes over. At its end the variables go in reverse, then the parameters from right to
left. -/
def layer (loc : At) (place : At → CoreK.Loc) (self : Option Value) (args : List Value) (body : M Value) : M Value := do
  let caller ← get
  if 1024 ≤ caller.depth then fault "CallDepth" loc
  let locals := (args.zipIdx.map fun (v, x) => (x, some v)).reverse
  set { world := args.foldl World.hold caller.world, depth := caller.depth + 1, frame := { place, self, locals } : State }
  finally_ body fun s =>
    { caller with world := (s.frame.locals.filterMap (·.2)).foldl World.letGo s.world }

/-- §3.6.3.2 A constant is worked out as the class is loaded, apart from what runs. Its errors are the compiler's, and
nothing in it can be seen. -/
def atLoad (x : M Value) : M Value := do
  let caller ← get
  set { caller with depth := 0, frame := { place := fun _ => .none } : State }
  let v ← finally_ x fun s => { caller with world := s.world }
  if (← world).log.size != caller.world.log.size then later "§3.6.3.1 refuses this constant"
  return v

end Meaning
