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
-/
import CoreK.Value
import Types.Spec.Conv

namespace Meaning
open CoreK (Value)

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
  | prop (object : Nat) (name : String) (value : Option Value)
  /-- §4.3.1.4 What happens as the items of a container go, one part for each item. The text
  leaves their order open. -/
  | anyOrder (parts : List (List Obs))
  deriving Repr, Inhabited

/-- §4.2.2.1 §5.1.1 `slots` has the variables with a value, by class and name, those of the
base first and each class's in the order of their declarations. -/
structure Object where
  cls : String
  counted : Bool
  holds : Nat := 0
  alive : Bool := true
  slots : List ((String × String) × Value) := []
  deriving Repr, Inhabited

/-- §4.2.1b -/
inductive Items where
  | array (xs : Array Value)
  /-- §4.5.1b In the order in which the keys came in. -/
  | dict (entries : Array (Value × Value))
  deriving Repr, Inhabited

/-- §4.2.1b §4.4.4.2c -/
structure Box where
  holds : Nat := 0
  readOnly : Bool := false
  items : Items
  deriving Repr, Inhabited

/-- §5.2.2 -/
inductive Setup where
  | cold | running | ready | failed
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.1b §4.2.2.1 §5.2.2 -/
structure World where
  objects : Array Object := #[]
  boxes : Array Box := #[]
  statics : List ((String × String) × Value) := []
  setups : List (String × Setup) := []
  log : Array Obs := #[]
  deriving Repr, Inhabited

namespace World

/-- §4.1.3.1b -/
def say (o : Obs) (w : World) : World := { w with log := w.log.push o }

/-- §4.2.2.1 The engine marks a `RefCounted` object in its number (`CoreK.isCounted`). -/
def ref (n : Nat) (counted : Bool) : Value :=
  let id := UInt64.ofNat (n + 1) + if counted then 0x8000000000000000 else 0
  .bound id (n + 1)

/-- §4.2.2.1 The number of the object that a reference leads to. -/
def object? : Value → Option Nat
  | .obj id | .bound id _ => some ((id &&& 0x7FFFFFFFFFFFFFFF).toNat - 1)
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

/-- §4.3.1.4 A place gives `v` up: the parts of a value in the reverse of their order, the
variables of an object that nobody holds any more after it, the last ones first, and the
items of a container in an order that the text leaves open. `fuel` is at least the number
of holds there are. -/
def drop : Nat → World → Value → World
  | 0, w, _ => w
  | fuel + 1, w, v => (held v).reverse.foldl (init := w) fun w v =>
    let w := addTo (-1) w v
    match v with
    | .handle n =>
      match w.boxes[n]? with
      | some { holds := 0, items, .. } =>
        let vs := match items with
          | .array xs => xs.toList
          | .dict es => es.toList.flatMap fun (k, x) => [k, x]
        let w := { w with boxes := w.boxes.modify n fun b => { b with items := .array #[] } }
        let (w, parts) := vs.foldl (init := (w, ([] : List (Array Obs)))) fun (w, parts) x =>
          let w' := drop fuel { w with log := #[] } x
          ({ w' with log := w.log }, if w'.log.isEmpty then parts else parts ++ [w'.log])
        match parts with
        | [] => w
        | [part] => { w with log := w.log ++ part }
        | _ => w.say (.anyOrder (parts.map Array.toList))
      | _ => w
    | v => match object? v with
      | none => w
      | some n => match w.objects[n]? with
        | some o =>
          if o.holds == 0 && o.counted && o.alive then
            let w := { w with objects := w.objects.modify n fun o => { o with alive := false } }.say (.gone n)
            o.slots.reverse.foldl (fun w s => drop fuel w s.2) w
          else w
        | none => w

/-- §4.3.1.4 -/
def letGo (w : World) (v : Value) : World :=
  drop (1 + (w.boxes.map (·.holds)).sum + (w.objects.map (·.holds)).sum) w v

/-- §4.2.1b A new container, which nobody holds yet. It holds its items. -/
def newBox (w : World) (items : Items) : World × Value :=
  let vs := match items with
    | .array xs => xs.toList
    | .dict es => es.toList.flatMap fun (k, x) => [k, x]
  let w := vs.foldl hold w
  ({ w with boxes := w.boxes.push { items } }, .handle w.boxes.size)

/-- §5.1.2.2b2 -/
def newObject (w : World) (cls : String) (counted : Bool) : World × Value :=
  let n := w.objects.size
  ({ w with objects := w.objects.push { cls, counted } }.say (.made n cls), ref n counted)

/-- §4.2.1b -/
def array? (w : World) : Value → Option (Array Value)
  | .handle n => match w.boxes[n]?.map Box.items with
    | some (.array xs) => some xs
    | _ => none
  | _ => none

/-- §4.2.1b -/
def setArray (w : World) (v : Value) (xs : Array Value) : World :=
  match v with
  | .handle n => { w with boxes := w.boxes.modify n fun b => { b with items := .array xs } }
  | _ => w

/-- §4.4.4.2c -/
def readOnly (w : World) : Value → Bool
  | .handle n => (w.boxes[n]?.map Box.readOnly).getD false
  | _ => false

/-- §4.5.1a The place in a sequence of `n` items that an index names. -/
def place (i : Int64) (n : Nat) : Option Nat :=
  let j := if i.toInt < 0 then i.toInt + n else i.toInt
  if 0 ≤ j ∧ j < n then some j.toNat else none

/-- §6.4.2a §6.4.2b §6.4.2d §6.4.2e How `print` shows a value, `inside` another one. A struct
shows its names, for which this will take the type. A `float` stands by its bits until the
engine's form is written here: the comparison needs only that different ones differ. -/
def text (w : World) : Nat → Bool → Value → String
  | 0, _, _ => "..."
  | fuel + 1, inside, v => match v with
    | .int n => toString n
    | .bool b => toString b
    | .float bits => s!"float({bits})"
    | .text .string s => if inside then s!"\"{s}\"" else s
    | .arm "None" _ => "None"
    | .arm tag (.pair v .unit) => s!"{tag}({text w fuel true v})"
    | .handle n => match w.boxes[n]?.map Box.items with
      | some (.array xs) => "[" ++ ", ".intercalate (xs.toList.map (text w fuel true)) ++ "]"
      | some (.dict es) =>
        let one := fun (k, x) => text w fuel true k ++ ": " ++ text w fuel true x
        "{ " ++ ", ".intercalate (es.toList.map one) ++ " }"
      | none => "?"
    | _ => "?"

end World

mutual

/-- §4.3.1.4 A log as text, in which parts whose order is open stand in the order of their
own texts. Two logs show a user the same exactly where these texts are equal. -/
def Obs.shows : Obs → String
  | .line s => s
  | .fault kind loc => s!"! {kind} at {reprStr loc}"
  | .made n cls => s!"made {n}: {cls}"
  | .gone n => s!"gone {n}"
  | .prop n x none => s!"get {n}.{x}"
  | .prop n x (some v) => s!"set {n}.{x} {reprStr v}"
  | .anyOrder parts => "any order {" ++ " | ".intercalate ((Obs.showsParts parts).mergeSort (· ≤ ·)) ++ "}"

/-- §4.3.1.4 -/
def Obs.showsAll : List Obs → List String
  | [] => []
  | o :: os => o.shows :: Obs.showsAll os

/-- §4.3.1.4 -/
def Obs.showsParts : List (List Obs) → List String
  | [] => []
  | os :: rest => "\n".intercalate (Obs.showsAll os) :: Obs.showsParts rest

end

end Meaning
