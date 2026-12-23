/-
A run of Core-E over a `World`: the machine of lean/CoreE as it is, and a host that keeps
what the rows of src/ops/library.e promise.

The world alone says what there is. Before each step the slots that the step reads are put
into the machine's store from the world (`supply`), and what a step swaps in goes back
(`absorb`). So the store never has to be right as a whole, which it could not be: one array
has rows at several types, and the rows of a dictionary are asked for by keys that are the
same without being equal.

The machine forgets the `@loc` of an operation, as no rule reads it (CoreK/Loc.lean). `Trail`
follows the continuation beside it, so an error has its place without a change there.

A row is one line of `answer` or `slot`. One that is missing ends the run with its name.
-/
import CoreE.Semantics
import CoreE.Text
import Meaning.World

namespace Meaning.Host
open CoreE (EProgram Op)
open CoreK (Value)

/-- §4.1.3.1a The places of the operations that wait in a frame's continuation, `none` for
what is no operation, and that of the operation at hand. -/
structure Trail where
  waiting : List CoreK.Loc := []
  now : CoreK.Loc := .none
  deriving Inhabited

structure Drive where
  run : CoreE.Run
  world : World
  /-- One for each frame, the top one first. -/
  trails : List Trail := [{}]

/-- §4.1.3.2b The layers that the frames of a run count. -/
def depth (p : EProgram) (r : CoreE.Run) : Nat :=
  (r.entry :: r.calls.map (·.entry)).countP fun e =>
    ((p.sigma.contractOf (p.entry e).name).bind (·.delta)) == some true

/-- §8.2.2 The content of a slot of Σ③, `none` where it is empty. An error is a family that the
model does not have. -/
def slot (w : World) (depth : Nat) (family : String) (key : List Value) : Except String (Option Value) :=
  match family, key with
  | "rt.depth", [] => .ok (some (.int (.ofNat depth)))
  | "array.size", [v] => .ok ((w.array? v).map fun xs => .int (.ofNat xs.size))
  | "array.writable", [v] => .ok (some (.bool !(w.readOnly v)))
  | "array.at", [v, .int i] => .ok ((w.array? v).bind fun xs => if i.toInt < 0 then none else xs[i.toInt.toNat]?)
  | _, _ => .error s!"storage {family}"

/-- §8.2.2 What a request of Σ⑤ does and gives, for its first reply. An operand that the row takes
comes with its hold, and a result leaves with one. -/
def answer (w : World) (name : String) (args : List Value) : Except String (World × List Value) :=
  match name, args with
  | "rt.print", [.text _ s] => .ok (w.say (.line s), [])
  | "value.text", [v] => .ok (w, [.text .string (w.text (w.boxes.size + 1) false v)])
  | "text.concat", [.text _ s, .text _ t] => .ok (w, [.text .string (s ++ t)])
  | "value.copy", [v] => .ok (w.hold v, [v])
  | "value.drop", [v] => .ok (w.letGo v, [])
  | "array.new", [_] =>
    let (w, v) := w.newBox (.array #[])
    .ok (w.hold v, [v])
  | "array.push", [v, x] => match w.array? v with
    | some xs => .ok (w.setArray v (xs.push x), [])
    | none => .error "array.push: no array"
  | "object.new", [.type cls] =>
    let (w, v) := w.newObject cls true
    .ok (w.hold v, [v])
  | _, _ => .error s!"request {name}"

section
variable (p : EProgram)

/-- What the next step reads of the store: the slot of the operation and those of its
preconditions. -/
def reads (st : CoreE.State) : List (UInt32 × List Value) :=
  match st.ctl with
  | .exec o args =>
    let vs := args.map (·.v)
    let family (s : UInt32) : Option CoreK.Storage := p.sigma.storages[s.toNat]?
    let writes (s : UInt32) : List CoreK.Pre := ((family s).map CoreK.Storage.writePres).getD []
    let (own, pres) : List (UInt32 × List Value) × List CoreK.Pre := match o with
      | .load s => ([(s, vs)], ((family s).map CoreK.Storage.pres).getD [])
      | .swapIn s => ([(s, vs.dropLast)], writes s)
      | .swapOut s => ([(s, vs)], writes s)
      | .ask r => ([], (p.sigma.requests[r.toNat]?.map CoreK.Request.pres).getD [])
      | .direct f => ([], ((p.sigma.contractOf (p.entry f.toNat).name).map p.sigma.callPresOf).getD [])
      | _ => ([], [])
    let arg : CoreK.PArg → Option Value
      | .arg i => vs[i]?
      | .lit l => l.value
    own ++ (pres.flatMap CoreK.Pre.args).filterMap fun
      | .read s ts ls => do return (.ofNat (← p.sigma.storageId? s ts), ← ls.mapM arg)
      | .val _ => none
  | _ => []

def supply (d : Drive) : Except String Drive := do
  let mut store := d.run.top.store
  for (s, key) in reads p d.run.top do
    match ← slot d.world (depth p d.run) ((p.sigma.storages[s.toNat]?.map (·.name)).getD "?") key with
    | some v => store := store.insert (s, key) v
    | none => store := store.erase (s, key)
  return { d with run := { d.run with top := { d.run.top with store } } }

/-- What the operation wrote. The hold on the new value came with it, and that on the old one
is the frame's now. -/
def absorb (w : World) : Option CoreE.Event → Except String World
  | some (.swap s key (some new) _) =>
    match (p.sigma.storages[s.toNat]?.map (·.name)).getD "?", key with
    | "array.at", [v, .int i] => match w.array? v with
      | some xs => .ok (w.setArray v (xs.set! i.toInt.toNat new))
      | none => .error "array.at: no array"
    | family, _ => .error s!"storage {family}"
  | some (.swap ..) => .error "swapOut"
  | _ => .ok w

/-- The request that the next step waits for, with its operands. -/
def asked (st : CoreE.State) : Option (CoreK.Request × List Value) :=
  match st.ctl with
  | .exec (.ask r) args => (p.sigma.requests[r.toNat]?).map ((·, args.map (·.v)))
  | .clean (t :: _) _ => match CoreE.releaseReq p st t with
    | .ok (some (r, v)) => (p.sigma.requests[r.toNat]?).map ((·, [v]))
    | _ => none
  | _ => none

/-- The trail after a step within a frame. A step adds one form to the continuation or takes
some from it. -/
def follow (before after : CoreE.State) (t : Trail) : Trail :=
  let less := t.waiting.drop (before.kont.length - after.kont.length)
  match before.ctl, before.kont with
  | .eval (.op _ [] l), _ => { t with now := l }
  | .eval (.op _ _ l), _ => { t with waiting := l :: t.waiting }
  | .eval _, _ => { t with waiting := if before.kont.length < after.kont.length then .none :: t.waiting else less }
  | .ret _, .op _ _ [] :: _ => { waiting := less, now := t.waiting.headD .none }
  | _, _ => { t with waiting := less }

def step (d : Drive) : Except String Drive := do
  let d ← supply p d
  let st := d.run.top
  let trail := d.trails.headD {}
  let (world, input) ← if !CoreE.waitsE p st then pure (← absorb p d.world (CoreE.eventE p st), CoreK.Input.none)
    else match asked p st with
      | some ({ fails := some kind, .. }, _) =>
        pure (d.world.say (.fault kind trail.now), .reply 0 [.fault d.world.log.size] st.store)
      | some (row, args) =>
        let (w, vals) ← answer d.world row.name args
        pure (w, .reply 0 vals st.store)
      | none => throw "a wait"
  let run := CoreE.stepP p d.run input
  let trails := match compare run.calls.length d.run.calls.length with
    | .gt => {} :: d.trails
    | .lt => d.trails.tail
    | .eq => follow st run.top trail :: d.trails.tail
  return { run, world, trails }

/-- §4.1.3.1d The entry `name` called by the host in the world `w`, for at most `fuel` steps. -/
def call (name : String) (args : List Value) (w : World) (fuel : Nat := 100000) : Except String World := do
  let some eid := p.entries.findIdx? (·.name == name) | throw s!"no entry {name}"
  let mut d : Drive := { run := CoreE.startP p eid (.ctx .sync 0 :: args) {}, world := w }
  for _ in List.range fuel do
    match d.run.top.status, d.run.calls with
    | .run, _ => d ← step p d
    | .done _ _ given _, [] => return given.foldl World.letGo d.world
    | .done .., _ => throw "an exit with callers"
    | .stuck why, _ => throw s!"stuck: {reprStr why}"
  throw "no end"

end

end Meaning.Host
