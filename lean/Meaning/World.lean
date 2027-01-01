/-
What a user can tell apart (`Obs`), and the world that it happens in: the objects,
containers and static variables that a program has made, each with the number of its
holders.

The evaluation of a tree (`Meaning.Run`) and the host of a Core-E run (`Meaning.Host`)
both act on a `World`, and are compared by what they log and by the worlds they leave. So
no request of src/ops/library.e has to be known here, and none is compared. A rule about
what a container does by itself, such as which keys are the same, is stated once and used
by both sides: a mistake in it shows in the cases of tests/cases, not in the comparison.

Values are those of Core-E (`CoreK.Value`), which have no names but the numbers of things.
Containers keep what the engine keeps: an item of the type `Variant` stands there without the
mark of a `Variant` (`Meaning.Value`), as an `Array[int]` and a bare `Array` can be the same
array.
-/
import CoreK.Value
import Types.Spec.Conv

namespace Meaning
open CoreK (Value)
open Types (Ty)

deriving instance Repr for Types.TyN

/-- §4.1.3.1a §4.3.1.4 What a user can tell apart. The log says it in the order it happens. -/
inductive Obs where
  /-- §3.5.3b A line that `print` writes. -/
  | line (text : String)
  /-- §4.1.3.1a §4.1.3.1b A program error, as it is reported: before what it leaves is
  released. -/
  | fault (kind : String) (loc : CoreK.Loc)
  /-- §5.1.2.2b2 An object is made, before its first values. Objects are numbered by this. -/
  | made (object : Nat) (cls : String)
  /-- §4.2.2.1 §4.3.1.4 The last hold on an object is gone. Its destructor could print, so
  this counts also where it has none. -/
  | gone (object : Nat)
  /-- §3.5.5.2 §6.2.1 A property of an engine object is read (`none`) or written. -/
  | prop (object : Nat) (name : String) (value : Option String)
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.2.1 §5.1.1 `slots` has the variables by class and name, those of the base first and each
class's in the order of their declarations, `none` while one has no value. -/
structure Object where
  cls : String
  counted : Bool
  holds : Nat := 0
  alive : Bool := true
  /-- §4.2.2.2c Its end has begun: nobody can hold it any more, and it does not end again. -/
  ending : Bool := false
  /-- §4.2.2.2 The script that it has now, 0 for none. A reference with another number is of one that it had before. -/
  binding : Nat := 0
  /-- §4.2.2.2a How many scripts it has had behind the first one. -/
  scripts : Nat := 0
  /-- §6.1.2.2f The classes of the program that it is of now. `none`: not known, as in a run of Core-E, where no script changes. -/
  isA : Option (List Types.DeclId) := none
  slots : List ((String × String) × Option Value) := []
  /-- §3.5.5.2 Properties of the engine that the program has written. -/
  props : List (String × Value) := []
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.1b -/
inductive Items where
  | array (xs : Array Value)
  /-- §4.5.1b In the order in which the keys came in. -/
  | dict (entries : Array (Value × Value))
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.1b -/
def Items.values : Items → List Value
  | .array xs => xs.toList
  | .dict es => es.toList.flatMap fun (k, x) => [k, x]

/-- §4.2.1b §4.4.4.2c §6.1.2.2c `frozen`: part of a key or of a constant, with all that is in it. `ty`: the type that it was made
with, which it keeps behind a bare one. -/
structure Box where
  holds : Nat := 0
  readOnly : Bool := false
  frozen : Bool := false
  ty : Ty
  items : Items
  deriving DecidableEq, Repr, Inhabited

/-- §4.4.1d The type of a packed array. -/
def Box.packed (b : Box) : Option Types.Builtin := match b.ty with
  | .builtin .bareArray | .builtin .bareDict => none
  | .builtin t => some t
  | _ => none

/-- §3.5.2.2a §3.5.2.2c §3.5.2.2d The type of an element. -/
def elementOf : Ty → Option Ty
  | .array t => some t
  | .builtin .bareArray => some .variant
  | .builtin b => b.elem?.map .builtin
  | _ => none

/-- §3.5.2.2b §3.5.2.2c -/
def entryOf : Ty → Option (Ty × Ty)
  | .dict k v => some (k, v)
  | .builtin .bareDict => some (.variant, .variant)
  | _ => none

/-- §6.1.2.3 §6.1.2.3a §6.1.2.3b §6.1.2.3c §6.1.2.3d The engine finds a key of this type exactly where the language does (`World.alike`). -/
def keyDomain : Ty → Bool
  | .builtin b => b.hostKey
  | .cls .. | .option (.cls ..) | .enum_ .. => true
  | _ => false

/-- §6.1.2.2c What the engine writes on a container of such items: for `T?` of an object what it writes for the object, and of a
container only which kind it is. `none`: the engine has no such container. -/
def mark : Ty → Option Ty
  | .option (.cls c ts) => some (.cls c ts)
  | .option _ | .struct_ .. => none
  | .enum_ .. => some (.builtin .int)
  | .array t => (mark t).map fun _ => .builtin .bareArray
  | .dict k v => if keyDomain k then (mark v).map fun _ => .builtin .bareDict else none
  | t => some t

/-- §6.4.2c What the text of a value needs beyond the value: where structs are in it, by their names in
Core-E. -/
inductive Shape where
  | plain
  | option (of : Shape)
  | array (of : Shape)
  | dict (key value : Shape)
  | struct_ (name : String)
  deriving Repr, Inhabited, DecidableEq

/-- §5.2.2 -/
inductive Setup where
  | cold | running | ready | failed
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.1b §4.2.2.1 §5.2.2 -/
structure World where
  objects : Array Object := #[]
  boxes : Array Box := #[]
  /-- §4.2.2.1 What the outside holds itself (`Meaning.Course`). The holds above count it. -/
  theirs : List Value := []
  statics : List ((String × String) × Option Value) := []
  /-- §3.6.3.1 The constants that have been read, by class and name. -/
  consts : List ((String × String) × Value) := []
  setups : List (String × Setup) := []
  /-- §4.1.2.4a The slots whose old value goes just now: the script instance or 0 for a class, and the variable. -/
  giving : List (Nat × (String × String)) := []
  /-- §4.1.3.2a How many layers are active on the thread. -/
  depth : Nat := 0
  /-- §6.4.2c The fields of the structs. -/
  structs : List (String × List (String × Shape)) := []
  log : Array Obs := #[]
  deriving Repr, Inhabited

namespace World

/-- §4.1.3.1b -/
def say (o : Obs) (w : World) : World := { w with log := w.log.push o }

/-- §4.2.2.1 The engine marks a `RefCounted` object in its number (`CoreK.isCounted`). -/
def ref (n : Nat) (counted : Bool) : Value :=
  let id := UInt64.ofNat (n + 1) + if counted then 0x8000000000000000 else 0
  .bound id (n + 1)

/-- §4.2.2.2 A reference to the object `n` as one of the script `b`. -/
def scriptRef (n : Nat) (counted : Bool) (b : Nat) : Value := match ref n counted with
  | .bound id _ _ => .bound id b
  | v => v

/-- §4.2.2.1 The number of the object that a reference leads to. -/
def object? : Value → Option Nat
  | .obj id | .bound id _ _ => some ((id &&& 0x7FFFFFFFFFFFFFFF).toNat - 1)
  | _ => none

/-- §4.2.1a §4.2.1c §4.2.1d The things that a value holds: one hold for each place in it, in the order of its
parts. What is in a container, the container holds. -/
def held (v : Value) : List Value := v.tokens.filterMap fun
  | .variant v => some v
  | .text .. => none
  | v => some v

/-- §4.2.2.1 -/
def addTo (d : Int) (w : World) (v : Value) : World :=
  match v with
  | .handle n => { w with boxes := w.boxes.modify n fun b => { b with holds := (b.holds + d).toNat } }
  | v => match object? v with
    | some n => { w with objects := w.objects.modify n fun o => { o with holds := (o.holds + d).toNat } }
    | none => w

/-- §4.2.2.1 One more place holds `v`. -/
def hold (w : World) (v : Value) : World := (held v).foldl (addTo 1) w

/-- §4.2.1b A new container, which nobody holds yet. It holds its items. -/
def newBox (w : World) (items : Items) (ty : Ty) : World × Value :=
  let w := items.values.foldl hold w
  ({ w with boxes := w.boxes.push { items, ty } }, .handle w.boxes.size)

/-- §5.1.2.2b2 §5.1.1 A new object, of which nobody has been told yet. -/
def newObject (w : World) (cls : String) (counted : Bool) (slots : List ((String × String) × Option Value)) :
    World × Value :=
  let n := w.objects.size
  ({ w with objects := w.objects.push { cls, counted, slots, binding := n + 1 } }, ref n counted)

/-- §5.1.2.2b2 -/
def made (w : World) (cls : String) (counted : Bool) (slots : List ((String × String) × Option Value)) : World × Value :=
  let (w, v) := w.newObject cls counted slots
  (w.say (.made (w.objects.size - 1) cls), v)

/-- §4.2.1b -/
def box? (w : World) : Value → Option Box
  | .handle n => w.boxes[n]?
  | _ => none

/-- §4.2.1b -/
def onBox (w : World) (v : Value) (f : Box → Box) : World :=
  match v with
  | .handle n => { w with boxes := w.boxes.modify n f }
  | _ => w

/-- §4.2.1b -/
def array? (w : World) (v : Value) : Option (Array Value) :=
  match (w.box? v).map Box.items with
  | some (.array xs) => some xs
  | _ => none

/-- §4.2.1b -/
def dict? (w : World) (v : Value) : Option (Array (Value × Value)) :=
  match (w.box? v).map Box.items with
  | some (.dict es) => some es
  | _ => none

/-- §4.2.1b -/
def setArray (w : World) (v : Value) (xs : Array Value) : World := w.onBox v ({ · with items := .array xs })

/-- §4.2.1b -/
def setDict (w : World) (v : Value) (es : Array (Value × Value)) : World := w.onBox v ({ · with items := .dict es })

/-- §4.4.4.2c -/
def readOnly (w : World) (v : Value) : Bool := ((w.box? v).map Box.readOnly).getD false

/-- §4.5.1a The place in a sequence of `n` items that an index names. -/
def place (i : Int64) (n : Nat) : Option Nat :=
  let j := if i.toInt < 0 then i.toInt + n else i.toInt
  if 0 ≤ j ∧ j < n then some j.toNat else none

/-- §5.1.1 -/
def slot (w : World) (object : Nat) (key : String × String) : Option Value :=
  (w.objects[object]?.bind fun o => o.slots.lookup key).join

/-- §4.1.2.4a The variable `key` of the object, as long as it has the script that it has now. -/
def slotOf (w : World) (object : Nat) (key : String × String) : Nat × (String × String) :=
  (((w.objects[object]?).map (·.binding)).getD 0, key)

/-- §5.1.1 The variables with a new value in one. One that nobody has asked for yet comes last. -/
def written (slots : List ((String × String) × Option Value)) (key : String × String) (v : Value) :
    List ((String × String) × Option Value) :=
  if (slots.lookup key).isSome then slots.map fun (k, old) => (k, if k == key then some v else old)
  else slots ++ [(key, some v)]

/-- §4.3.1.2b A new value is in the slot before the old one goes, which it gives. -/
def setSlot (w : World) (object : Nat) (key : String × String) (v : Value) : World × List Value :=
  let old := w.slot object key
  let w := w.hold v
  ({ w with objects := w.objects.modify object fun o => { o with slots := written o.slots key v } }, old.toList)

/-- §4.3.1.2b -/
def setStatic (w : World) (key : String × String) (v : Value) : World × List Value :=
  let old := (w.statics.lookup key).join
  let w := w.hold v
  ({ w with statics := written w.statics key v }, old.toList)

end World

/-- §4.1.3.1a -/
def Obs.shows : Obs → String
  | .line s => s
  | .fault kind loc => s!"! {kind} at {reprStr loc}"
  | .made n cls => s!"made {n}: {cls}"
  | .gone n => s!"gone {n}"
  | .prop n x none => s!"get {n}.{x}"
  | .prop n x (some v) => s!"set {n}.{x} {v}"

/-- §4.1.3.1a -/
def Obs.showsAll (os : List Obs) : List String := os.map Obs.shows

end Meaning
