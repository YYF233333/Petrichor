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

A call through a slot enters what the machine finds by the class in the receiver's binding, so
each reference that goes in says it (`classed`). Calls that the machine leaves open (`left`) are
led to their entry here, and those of the library's contracts are answered.

A row is one line of `answer`, `slot` or `library`. One that is missing ends the run with its
name. A contract of a container's method is answered by `Meaning.Method`, as the tree's side is:
a mistake there shows in the cases, not in the comparison.
-/
import CoreE.Semantics
import CoreE.Text
import Meaning.Run

namespace Meaning.Host
open CoreE (EProgram Op EV)
open CoreK (Value TyId)
open Types (Ty)

/-- §4.1.3.1a The places of the operations that wait in a frame's continuation, `none` for
what is no operation, and that of the operation at hand. -/
structure Trail where
  waiting : List CoreK.Loc := []
  now : CoreK.Loc := .none
  item : Option CoreK.Loc := none
  deriving Inhabited

structure Drive where
  run : CoreE.Run
  world : World
  /-- One for each frame, the top one first. -/
  trails : List Trail := [{}]
  /-- The layers below this run, which the host has entered from another one. -/
  below : Nat := 0

/-- What the artifact has beside the program: the variables of a class in the order of their
declarations with those that every object has to have, and the constants. -/
structure Tables where
  layout : String → List ((String × String) × Bool) := fun _ => []
  consts : List ((String × String) × Value) := []

section
variable (p : EProgram)

/-! ## Types -/

/-- §2.6.1 A type of Core-E as one of the language. Classes and structs are numbered by their
declarations here. -/
def typeOf : Nat → TyId → Option Ty
  | 0, _ => none
  | fuel + 1, id =>
    let decl (n : String) : Option Types.DeclId := (p.sigma.typeDecls.findIdx? (·.name == n)).map fun i => ⟨0, .ofNat i⟩
    match p.sigma.types[id.toNat]? with
    | some (.named n args) => match n, args.toList with
      | "Variant", [] => some .variant
      | "Option", [t] => (typeOf fuel t).map .option
      | "Array", [t] => (typeOf fuel t).map .array
      | "Dictionary", [k, v] => do return .dict (← typeOf fuel k) (← typeOf fuel v)
      | n, [] => match (builtinNames.lookup n), decl n with
        | some b, _ => some (.builtin b)
        | none, some d => match p.sigma.typeDecls.find? (·.name == n) with
          | some (.data ..) => some (.struct_ d [])
          | _ => some (.cls (.script d) [])
        | none, none => none
      | _, _ => none
    | some (.borrow t) => typeOf fuel t
    | _ => none

/-- §2.6.1 -/
def ty (id : TyId) : Except String Ty :=
  match typeOf p 64 id with
  | some t => .ok t
  | none => .error s!"the type {CoreK.showTy p.sigma.types id}"

/-- §6.4.2c -/
def shape : Nat → TyId → Shape
  | 0, _ => .plain
  | fuel + 1, id => match p.sigma.types[id.toNat]? with
    | some (.named "Option" #[t]) => .option (shape fuel t)
    | some (.named "Array" args) => match args.toList with | [t] => .array (shape fuel t) | _ => .plain
    | some (.named "Dictionary" args) => match args.toList with
      | [k, v] => .dict (shape fuel k) (shape fuel v)
      | _ => .plain
    | some (.named n _) => match p.sigma.typeDecls.find? (·.name == n) with
      | some (.data ..) => .struct_ n
      | _ => .plain
    | some (.borrow t) => shape fuel t
    | _ => .plain

/-- §6.4.2c -/
def structs : List (String × List (String × Shape)) :=
  p.sigma.typeDecls.toList.filterMap fun
    | .data n _ body => match p.sigma.types[body.toNat]? with
      | some (.record fs) => some (n, fs.toList.map fun (x, t) => (x, shape p 64 t))
      | _ => none
    | _ => none

/-- §2.1.1.3 A class and those above it, by name. -/
def chain : Nat → String → List String
  | 0, _ => []
  | fuel + 1, n => n :: match p.sigma.typeDecls.find? (·.name == n) with
    | some (.cls _ (some b) ..) => chain fuel b
    | _ => []

/-- §2.1.1.3 -/
def bases (n : String) : List String := chain p (p.sigma.typeDecls.size + 1) n

/-- §4.1.3.2b The layers that the frames of a run count. -/
def depth (d : Drive) : Nat :=
  d.below + (d.run.entry :: d.run.calls.map (·.entry)).countP fun e =>
    ((p.sigma.contractOf (p.entry e).name).bind (·.delta)) == some true

/-! ## References -/

/-- §4.2.2.2 Whether the object still has the script that the reference is for. One that was freed has none. -/
def live (w : World) (v : Value) : Except String Bool := do
  let .bound _ b _ := v | throw "a reference without a script"
  let some o := (World.object? v).bind (w.objects[·]?) | throw "no object"
  return b != 0 && o.binding == b

/-- §4.2.2.2 §8.2.2 A value as the machine gets it: its references say the class whose script they are for. The world knows it of the
script that an object has now, and a reference to an earlier one keeps what it says. -/
def classed (w : World) : Value → Value := mapThings fun v => match v with
  | .bound id b "" => match (World.object? v).bind (w.objects[·]?) with
    | some o => if b != 0 && o.binding == b then .bound id b o.cls else v
    | none => v
  | v => v

/-! ## Slots -/

/-- The class and the variable in the name of a family, behind `lead`. -/
def variable? (lead family : String) : Option (String × String) :=
  if !family.startsWith lead then none else
  match ((family.drop lead.length).toString.splitOn ".").reverse with
  | x :: rest => if rest.isEmpty then none else some (".".intercalate rest.reverse, x)
  | [] => none

/-- §8.2.2 The content of a slot of Σ③, `none` where it is empty. An error is a family that the
model does not have. -/
def slot (t : Tables) (d : Drive) (s : CoreK.Storage) (key : List Value) : Except String (Option Value) := do
  let w := d.world
  let seen (box v : Value) : Option Value := match typeOf p 64 s.content with | some t => w.read box t v | none => some v
  match s.name, key with
  | "rt.depth", [] => return some (.int (.ofNat (depth p d)))
  | "rt.object_alive", [v] => return some (.bool (((World.object? v).bind (w.objects[·]?)).any (·.alive)))
  | "array.size", [v] | "packed.size", [v] => return (w.array? v).map fun xs => .int (.ofNat xs.size)
  | "array.writable", [v] | "dict.writable", [v] => return some (.bool !(w.readOnly v))
  | "array.at", [v, .int i] | "packed.at", [v, .int i] =>
    return ((w.array? v).bind fun xs => if i.toInt < 0 then none else xs[i.toInt.toNat]?).bind (seen v)
  | "dict.size", [v] => return (w.dict? v).map fun es => .int (.ofNat es.size)
  | "dict.has", [v, k] => return some (.bool (w.entry? v k).isSome)
  | "dict.value", [v, k] =>
    let some es := w.dict? v | return none
    let some (_, x) := (w.entry? v k).bind (es[·]?) | return some none_
    let inner := match typeOf p 64 s.content with | some (.option t) => t | _ => .void
    return (w.read v inner x).map some_
  | name, key =>
    match variable? "rt.binding_live." name, key with
    | some _, [v] => return some (.bool (← live w v))
    | _, _ => match variable? "member." name, key with
    | some (c, x), [v] =>
      let some n := World.object? v | throw "a member of no object"
      return w.slot n (c, x)
    | _, _ => match variable? "static." name, key with
      -- §3.6.3.1: the loader has a constant that nothing in the program writes. The slot of another one is empty at first.
      | some key, [] =>
        return ((w.statics.lookup key).join).orElse fun _ => if s.access == .read then t.consts.lookup key else none
      | _, _ => throw s!"storage {name}"

/-- What an operation wrote. The hold on the new value came with it, and that on the old one is the frame's now. -/
def absorb (d : Drive) : Option CoreE.Event → Except String World
  | some (.swap s key (some new) _) => do
    let w := d.world
    let name := (p.sigma.storages[s.toNat]?.map (·.name)).getD "?"
    match name, key with
    | "array.at", [v, .int i] | "packed.at", [v, .int i] =>
      let some xs := w.array? v | throw "array.at: no array"
      return w.setArray v (xs.set! i.toInt.toNat (narrow ((w.box? v).bind (·.packed)) (bare new)))
    | _, key => match variable? "member." name, key with
      | some key, [v] =>
        let some n := World.object? v | throw "a member of no object"
        return { w with objects := w.objects.modify n fun o => { o with slots := World.written o.slots key new } }
      | _, _ => match variable? "static." name, key with
        | some key, [] => return { w with statics := World.written w.statics key new }
        | _, _ => throw s!"storage {name}"
  | some (.swap ..) => .error "swapOut"
  | _ => .ok d.world

/-! ## Requests -/

/-- What a request or a call of the library gives: its values, each with a hold, or an error that is logged. -/
inductive Given where
  | values (w : World) (reply : Nat) (vs : List Value)
  | fault (w : World)

/-- §4.1.3.1d Runs an entry for the host: at most so many steps, with so many layers below. `none` where it ended in an error. -/
abbrev Enter := Nat → String → List Value → World → Except String (World × Option (List Value))

/-- §5.2.1a1 §5.2.2 §5.2.2.1b Sets up a class and those above it, the base first, whose first values can set up the class. -/
def setUp (enter : World → String → List Value → Except String (World × Option (List Value))) (loc : CoreK.Loc) :
    List String → World → Except String (World × Bool)
  | [], w => return (w, true)
  | c :: above, w => do
    if !c.startsWith "script." then return (w, true)
    let set (s : Setup) (w : World) : World := { w with setups := (c, s) :: w.setups.filter (·.1 != c) }
    let (w, ok) ← if (w.setups.lookup c).isNone then setUp enter loc above w else pure (w, true)
    if !ok then return (w, false)
    match w.setups.lookup c with
    | some .ready | some .running => return (w, true)
    | some .failed => return (w.say (.fault "StaticFailed" loc), false)
    | _ =>
      if (p.entries.any (·.name == c ++ ".class.static")) then
        let (w, r) ← enter (set .running w) (c ++ ".class.static") [.ctx .sync 0]
        return (set (if r.isSome then .ready else .failed) w, r.isSome)
      return (set .ready w, true)

/-- The name of a class or type in a description. -/
def described : Value → String
  | .type s => s
  | _ => "?"

/-- §3.5.5.2 A method of the engine that reads or writes one of the slice's properties. -/
def accessor (name : String) : Option (String × Bool) :=
  engineProperties.findSome? fun (c, x, _) =>
    if name == s!"engine.call.{c}.get_{x}" || name == s!"engine.call.{c}.is_{x}" then some (x, false)
    else if name == s!"engine.call.{c}.set_{x}" then some (x, true) else none

/-- §2.2.3a7 What `value.default` gives, with its holds, or that a field's own first value ended in an error. The first values
of a struct's fields are entries, which its `impl` rows name. -/
def byDefault (enter : World → String → List Value → Except String (World × Option (List Value))) (t : Ty) (w : World) :
    Except String (World × Option Value) :=
  match t with
  | .struct_ d _ => do
    let some name := (p.sigma.typeDecls[d.path.toNat]?).map CoreK.TypeDecl.name | throw "no such struct"
    let some fields := (structs p).lookup name | throw "no such struct"
    let mut w := w
    let mut made : List Value := []
    for (x, _) in fields do
      let some i := p.sigma.impls.find? fun i => i.owner == name && i.key == s!"default.{x}" | throw s!"{name}.{x} has no default"
      match ← enter w i.entry [.ctx .sync 0] with
      | (now, some [v]) => w := now; made := made ++ [v]
      | (now, none) => return (made.reverse.foldl World.letGo now, none)
      | _ => throw s!"the default of {name}.{x}"
    return (w, some (.product made))
  | t =>
    let p : Program := { files := [], names := [] }
    match p.alone (statement do let v ← (Env.mk p).default (.node 0) t; (v.forM fun v => onWorld (·.hold v)); return v) w with
    | (.ok (some v), s) => return (s.world, some v)
    | _ => throw "a type without a default"

/-- §4.4.2 The engine's own `==` on values of its own, which is not the language's: docs/engine-facts.md on `Array`, `hash_compare`
and `Dictionary`, and at `6b1d992` core/variant/array.cpp:135-158, dictionary.cpp:278-300 and variant.cpp:3209-3392.
Kinds have to be the same, also `String` and `StringName`, but not in the search for a key. `key`: NaN is equal to
itself, as in packed arrays inside of others. `count` grows by two with each container inside of another one, and
where it passes 100 the engine takes the two as equal. -/
def engineEqual (w : World) : Nat → Bool → Nat → Value → Value → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, key, count, a, b =>
    let number (key : Bool) (a b : UInt64) : Bool :=
      let (a, b) := (Float.ofBits a, Float.ofBits b)
      Ops.eqFloat a b || (key && a != a && b != b)
    match bare a, bare b with
    | .float a, .float b => number key a b
    | .text k s, .text l t => k == l && s == t
    | .handle m, .handle n => match w.boxes[m]?, w.boxes[n]? with
      | some a, some b => a.packed == b.packed && if a.packed.isSome then
          let (xs, ys) := (a.items.values, b.items.values)
          -- Two packed arrays by themselves are compared with `==` of their items.
          xs.length == ys.length && (xs.zip ys).all fun
            | (.float x, .float y) => number (key || 0 < count) x y
            | (x, y) => x == y
        else if m == n then true else match a.items, b.items with
        | .array xs, .array ys => xs.size == ys.size && (100 < count
          || (xs.zip ys).all fun (x, y) => engineEqual w fuel false (count + 2) x y)
        | .dict ds, .dict es => ds.size == es.size && (100 < count || ds.all fun (k, x) =>
            match es.find? fun (l, _) => engineEqual w fuel true 1 k l || (match bare k, bare l with
              | .text k s, .text l t => World.sameText k s l t
              | _, _ => false) with
            | some (_, y) => engineEqual w fuel false (count + 2) x y
            | none => false)
        | _, _ => false
      | _, _ => false
    | a, b => a.unbind == b.unbind

/-- §6.2.2d What the engine keeps of a value in one of its properties: it cuts a number off without a word, so a program that does
not look at it first differs from the tree (docs/engine-facts.md, on `Variant` and narrower integers). -/
def kept (x : String) : Value → Value
  | .int i => .int (if int32Properties.contains x then Ops.wrapInt32 i else i)
  | v => v

/-- What a method of the engine makes of a packed array: other items in it, a new array, or a value. -/
inductive Packed where
  | becomes (items : Array Value)
  | copy (items : Array Value)
  | value (v : Value)

/-- §3.5.2.2d The engine's own method `name` on a packed array of the type `t`: `6b1d992` core/variant/variant_call.cpp:2805-2819 and
core/templates/vector.h:144-249. It takes a value at the width of the array, and an index below 0 from the end. -/
def packedMethod (w : World) (t : Types.Builtin) (name : String) (xs : Array Value) (args : List Value) : Except String Packed := do
  let n : Int := xs.size
  let same (a b : Value) : Bool := match a, b with
    | .float a, .float b => Ops.eqFloat (.ofBits a) (.ofBits b)
    | a, b => a == b
  let less (a b : Value) : Bool := w.less w.deep a b == some true
  let first (x : Value) (places : List Nat) : Packed :=
    .value (.int ((places.find? fun j => same (narrow (some t) x) (xs[j]?.getD .unit)).map Int64.ofNat |>.getD (-1)))
  let from_ (i : Int64) : Int := if i.toInt < 0 then i.toInt + n else i.toInt
  match name, args with
  | "duplicate", [] => return .copy xs
  | "reverse", [] => return .becomes xs.reverse
  | "sort", [] =>
    if xs.any fun x => !same x x then throw "sort: NaN" else
    return .becomes (xs.toList.mergeSort fun a b => !less b a).toArray
  | "has", [x] => return .value (.bool (xs.any (same (narrow (some t) x))))
  | "count", [x] => return .value (.int (.ofNat (xs.toList.countP (same (narrow (some t) x)))))
  | "find", [x, .int i] => return first x (if from_ i < 0 then [] else (List.range xs.size).drop (from_ i).toNat)
  | "rfind", [x, .int i] =>
    return first x (if from_ i < 0 || n ≤ from_ i then [] else ((List.range xs.size).take ((from_ i).toNat + 1)).reverse)
  | "bsearch", [x, .bool before] =>
    let x := narrow (some t) x
    return .value (.int (.ofNat (xs.toList.countP fun y => if before then less y x else !less x y)))
  | "slice", [.int i, .int j] =>
    let clamp (i : Int64) : Nat := (if i.toInt < 0 then max 0 (i.toInt + n) else min i.toInt n).toNat
    return .copy (xs.extract (clamp i) (clamp j))
  | _, _ => throw s!"request {name} of a packed array"

/-- §4.4.1 What the host computes of the listed primitives. The others the machine does by itself. -/
def primitive (q : CoreK.PrimDecl) (args : List Value) : Except String (Option Value) :=
  if q.name == "enum.int" || (CoreK.Fn.byName q.name).isSome then return none else
  match q.name, args with
  | "powFloat", [.float a, .float b] => return some (.float (Float.ofBits a ^ Float.ofBits b).toBits)
  | name, _ => throw s!"primitive {name}"

/-- §6.1.1, §6.1.2 A replacement script does not receive an old reference.
A freed object can still go into a Variant or a value slot. -/
private def deliveryFault (w : World) (v : Value) (table : Option Value := none) : Option String := do
  let x := match v with | .arm "Some" (.pair x .unit) => x | _ => v
  let o ← w.objects[← World.object? x]?
  match x with
  | .bound _ b _ =>
    if let some d := table then
      if !o.alive then return "BindingTerminated"
      let (k, _) ← (w.box? d).bind (entryOf ·.ty)
      if o.binding != 0 && w.delivers k v && (w.entry? d v).isSome then none
    if o.alive && (b == 0 || o.binding != b) then some "BindingTerminated" else none
  | .obj _ => if table.isSome && !o.alive then some "ObjectFreed" else none
  | _ => none

/-- §8.2.2 What a request of Σ⑤ does and gives. An operand that the row takes comes with its hold, and a result
leaves with one. -/
def answer (t : Tables) (d : Drive) (loc : CoreK.Loc) (enter : World → String → List Value → Except String (World × Option (List Value)))
    (r : CoreK.Request) (args : List Value) : Except String Given := do
  let w := d.world
  let give (w : World) (vs : List Value) : Except String Given := return .values w 0 vs
  let held (p : World × Value) : Except String Given := give (p.1.hold p.2) [p.2]
  let fails (kind : String) : Except String Given := return .fault (w.say (.fault kind loc))
  let targ (i : Nat) : Except String Ty := match r.targs[i]? with
    | some id => ty p id
    | none => .error s!"{r.name} without a type"
  -- §6.1.2.2e: the values that go into a container behind a bare one, each as what the container was made for, or an error behind
  -- which `takes` is let go. These are `array.admit`, `dict.put` and `dict.raw.set`. The other rows that write into an array
  -- promise nothing here: a value that was not admitted goes in as it is, and shows.
  let taking (vs : List (Option Ty × Value)) (takes : List Value) (go : List Value → Except String Given) : Except String Given := do
    let vs ← vs.mapM fun
      | (some t, .variant v) => if t == .variant then pure (some (.variant v)) else admits t (.variant v)
      | (_, v) => pure (some v)
    match vs.mapM fun v => v with
    | some vs => go vs
    | none => return .fault (takes.foldl World.letGo (w.say (.fault "ElementType" loc)))
  let own (v : Value) : Option Ty × Option Ty := (((w.box? v).bind (entryOf ·.ty)).map (·.1), ((w.box? v).bind (entryOf ·.ty)).map (·.2))
  let keyFor (v k : Value) : Except String (Option Value) := match (own v).1, k with
    | some t, .variant _ => if t == .variant then pure (some (bare k)) else (admits t k).map (·.map bare)
    | _, k => pure (some (bare k))
  let hasSite := args.length > 1 && args.getLast? == some .site
  let args := if hasSite then args.dropLast else args
  let shared (v : Value) := (w.box? v).any fun box => (mark box.ty).isSome
  let fault := match r.name, args with
    | "variant.of", [x] | "array.push", [_, x] | "array.admit", [_, x] | "array.insert", [_, _, x] => deliveryFault w x
    | "array.of", [.seg items] => items.items.findSome? (deliveryFault w ·)
    | "dict.check_key", [d, k] => if shared d then deliveryFault w k (some d) else none
    | "dict.put", [d, _, x] => if shared d then deliveryFault w x else none
    | _, _ => none
  if let some kind := fault then
    let taken := r.take.toList.filterMap fun i => args[i.toNat]?
    let at_ := if hasSite then (d.trails.headD {}).item.getD loc else loc
    return .fault ((w.say (.fault kind at_)).letAllGo taken)
  match r.name, args with
  | "rt.print", [.text _ s] => give (w.say (.line s)) []
  | "rt.release", [v] | "value.drop", [v] => give (w.letGo v) []
  | "seg.located", [v, _] => give w [v]
  | "dict.check_key", [_, _] => give w []
  | "value.copy", [v] => held (w, v)
  | "value.eq", [a, b] => give w [.bool (w.alike false w.deep a b)]
  | "value.eq_to", [a, b] =>
    let (s, t) := (← targ 0, ← targ 1)
    give w [.bool (w.equal s t a b (numbers := s.peel.2 != .variant && t.peel.2 != .variant))]
  | "value.less", [a, b] => match w.less w.deep a b with
    | some x => give w [.bool x]
    | none => fails "CyclicOrder"
  | "value.at_most", [a, b] => match w.less w.deep a b with
    | some x => give w [.bool (x || w.equal .void .void a b)]
    | none => fails "CyclicOrder"
  | "value.text", [v] =>
    let some id := r.targs[0]? | throw "value.text without a type"
    give w [.text .string (w.shown (shape p 64 id) v)]
  | "value.constant", [v] => held (w.freeze v)
  | "value.hand_out", [v, .bool writable] =>
    if writable then give w [v] else
    let (w, x) := w.handOut v
    give ((w.hold x).letGo v) [x]
  | "value.default", _ => match ← byDefault p enter (← targ 0) w with
    | (w, some v) => give w [v]
    | (w, none) => return .fault w
  -- §4.3.1.3: from `self` to a value that is held.
  | "object.hold", [v] =>
    if ((World.object? v).bind (w.objects[·]?)).any (·.alive) then held (w, v) else throw "object.hold: an object that is gone"
  | "value.deep_copy", [v] => held (w.deepCopy v)
  | "text.concat", [.text _ s, .text _ t] => give w [.text .string (s ++ t)]
  | "text.name", [.text _ s] => give w [.text .name s]
  | "text.path", [.text _ s] => give w [.text .path s]
  | "text.of_name", [.text _ s] | "text.of_path", [.text _ s] => give w [.text .string s]
  | "variant.of", [v] | "variant.inspect", [v] => give w [.variant (match v with
      | .arm "Some" (.pair x .unit) => bare x
      | .arm "None" _ => .unit
      | v => bare v)]
  | "container.bare", [v] | "array.raw", [v] => give w [v]
  | "array.new", _ => held (w.newBox (.array #[]) (.array (← targ 0)))
  | "array.of", [.seg items] =>
    -- The holds on the items move in.
    let (w, v) := w.newBox (.array #[]) (.array (← targ 0))
    give ((w.setArray v (items.items.map bare).toArray).hold v) [v]
  | "array.push", [v, x] =>
    let some xs := w.array? v | throw "array.push: no array"
    give (w.setArray v (xs.push (bare x))) []
  | "array.admit", [v, x] =>
    let t ← targ 0
    taking [((w.box? v).bind (elementOf ·.ty), x)] [x] fun xs => give w (xs.map (seenAs t))
  | "array.insert", [v, .int i, x] =>
    let some xs := w.array? v | throw "array.insert: no array"
    let i := i.toInt.toNat
    give (w.setArray v (xs.toList.take i ++ bare x :: xs.toList.drop i).toArray) []
  | "array.copy_at", [dst, src, .int i] =>
    let (some ds, some ss) := (w.array? dst, w.array? src) | throw "array.copy_at: no array"
    let some x := ss[i.toInt.toNat]? | throw "array.copy_at: out of range"
    let (w, x) := if w.readOnly src then w.handOut x else (w, x)
    give ((w.hold x).setArray dst (ds.push x)) []
  | "array.remove", [v, .int i] =>
    let some xs := w.array? v | throw "array.remove: no array"
    let some x := xs[i.toInt.toNat]? | throw "array.remove: no item"
    give (w.setArray v (xs.eraseIdxIfInBounds i.toInt.toNat)) [seenAs (← targ 0) x]
  | "array.swap_all", [v, other] =>
    let (some xs, some ys) := (w.array? v, w.array? other) | throw "array.swap_all: no array"
    give ((w.setArray v ys).setArray other xs) [other]
  | "array.duplicate", [v] =>
    let some xs := w.array? v | throw "array.duplicate: no array"
    held (w.newBox (.array xs) (((w.box? v).map (·.ty)).getD .void))
  | "array.freeze", [v] | "dict.freeze", [v] => give (w.onBox v ({ · with readOnly := true })) []
  | "packed.new", [] => match ← targ 0 with
    | .builtin b => held (w.newBox (.array #[]) (.builtin b))
    | _ => throw "packed.new"
  | "packed.push", [v, x] =>
    let some xs := w.array? v | throw "packed.push: no array"
    give (w.setArray v (xs.push (narrow ((w.box? v).bind (·.packed)) x))) [.bool false]
  | "packed.insert", [v, .int i, x] =>
    let some xs := w.array? v | throw "packed.insert: no array"
    let i := i.toInt.toNat
    let x := narrow ((w.box? v).bind (·.packed)) x
    give (w.setArray v (xs.toList.take i ++ x :: xs.toList.drop i).toArray) [unstated]
  | "packed.remove", [v, .int i] =>
    let some xs := w.array? v | throw "packed.remove: no array"
    give (w.setArray v (xs.eraseIdxIfInBounds i.toInt.toNat)) []
  | "packed.copy", [v] =>
    let some xs := w.array? v | throw "packed.copy: no array"
    held (w.newBox (.array xs) (((w.box? v).map (·.ty)).getD .void))
  | "array.variant", [v, .int i] =>
    let some x := ((w.array? v).bind (·[i.toInt.toNat]?)).bind (w.read v .variant) | throw "array.variant: no item"
    held (w.handOut x)
  | "packed.item", [v, .int i] =>
    let some x := (w.array? v).bind (·[i.toInt.toNat]?) | throw "packed.item: no item"
    held (w.handOut x)
  | "packed.from_array", [v] => match ← targ 0, w.array? v with
    | .builtin b, some xs =>
      let item : Ty := match b.elem? with | some e => .builtin e | none => .void
      match xs.toList.mapM (received item) with
      | some ys => held (w.newBox (.array (ys.map (narrow (some b))).toArray) (.builtin b))
      | none => fails "ElementType"
    | _, _ => throw "packed.from_array"
  | "dict.new", _ => held (w.newBox (.dict #[]) (.dict (← targ 0) (← targ 1)))
  | "dict.swap_all", [v, other] =>
    let (some xs, some ys) := (w.dict? v, w.dict? other) | throw "dict.swap_all: no dictionary"
    give ((w.setDict v ys).setDict other xs) [other]
  | "dict.raw.duplicate", [v] | "dict.duplicate", [v] =>
    let some es := w.dict? v | throw "dict.duplicate: no dictionary"
    let (w, es) := w.handOutEntries es
    held (w.newBox (.dict es) (((w.box? v).map (·.ty)).getD .void))
  | "dict.put", [v, k, x] =>
    let t ← targ 1
    taking [((own v).1, k), ((own v).2, x)] [x] fun
      | [k, y] => do
        -- `put` holds the value itself, so the hold that came with it goes, and that on the old one leaves with it.
        let (w, old) := w.put v (bare k) (bare y)
        let w := w.letGo x
        give w [match old with | [] => none_ | o :: _ => some_ (seenAs t o)]
      | _ => throw "dict.put"
  | "dict.take", [v, k] =>
    let some es := w.dict? v | throw "dict.take: no dictionary"
    match (w.entry? v k).bind fun j => es[j]?.map (j, ·) with
    | none => give w [none_]
    | some (j, l, x) =>
      give (w.setDict v (es.eraseIdxIfInBounds j)) [some_ (.product [some_ (seenAs (← targ 0) l), some_ (seenAs (← targ 1) x)])]
  | "dict.key", [v, k] =>
    let some es := w.dict? v | throw "dict.key: no dictionary"
    match (w.entry? v k).bind (es[·]?) with
    | none => give w [none_]
    | some (l, _) => held (w, some_ (seenAs (← targ 0) l))
  | "dict.key_refs", [v] | "dict.value_refs", [v] =>
    let some es := w.dict? v | throw s!"{r.name}: no dictionary"
    let keys := r.name == "dict.key_refs"
    let item ← targ (if keys then 0 else 1)
    let some xs := es.mapM (fun (k, x) => w.read v item (if keys then k else x)) | fails "ElementType"
    let (w, refs) := w.newBox (.array (xs.map fun x => .product [x])) (.array (.record [] [item]))
    held (w.onBox refs ({ · with readOnly := w.readOnly v }), refs)
  | "dict.raw.keys", [v] | "dict.keys", [v] =>
    let some es := w.dict? v | throw "dict.keys: no dictionary"
    let (w, ks) := es.foldl (init := (w, #[])) fun (w, ys) (k, _) =>
      let (w, y) := w.handOut k
      (w, ys.push y)
    let array : Ty ← if r.name == "dict.raw.keys" then pure (.builtin .bareArray) else pure (.array (← targ 0))
    held (w.newBox (.array ks) array)
  | "dict.raw.values", [v] | "dict.values", [v] =>
    let some es := w.dict? v | throw "dict.values: no dictionary"
    let (w, es) := w.handOutEntries es
    let array : Ty ← if r.name == "dict.raw.values" then pure (.builtin .bareArray) else pure (.array (← targ 1))
    held (w.newBox (.array (es.map (·.2))) array)
  -- §4.4.4.1b §4.4.4.2c §6.1.2.2e: a bare dictionary looks up by its underlying key tag.
  | "dict.raw.get", [v, k] =>
    let some es := w.dict? v | throw "dict.raw.get: no dictionary"
    match ← keyFor v k with
    | none => give w [none_]
    | some k => match (w.entry? v k).bind (es[·]?) with
      | some (_, x) =>
        let (w, x) := w.handOut (.variant x)
        held (w, some_ x)
      | none => give w [none_]
  | "dict.raw.has", [v, k] =>
    if (w.dict? v).isNone then throw "dict.raw.has: no dictionary"
    match ← keyFor v k with
    | none => give w [.bool false]
    | some k => give w [.bool (w.entry? v k).isSome]
  | "dict.raw.set", [v, k, x] =>
    if w.readOnly v then return .fault (((w.say (.fault "ReadOnly" loc)).letGo x).letGo k) else
    taking [((own v).1, k), ((own v).2, x)] [x, k] fun
      | [l, y] =>
        let (w, old) := w.put v (bare l) (bare y)
        -- `put` holds what it stores, so the two holds that came go.
        give (((w.letAllGo old).letGo x).letGo k) []
      | _ => throw "dict.raw.set"
  | "dict.raw.erase", [v, k] =>
    if w.readOnly v then fails "ReadOnly" else
    let some es := w.dict? v | throw "dict.raw.erase: no dictionary"
    match ← keyFor v k with
    | none => give w [.bool false]
    | some k => match (w.entry? v k).bind fun j => es[j]?.map (j, ·) with
      | some (j, l, x) => give ((w.setDict v (es.eraseIdxIfInBounds j)).letAllGo [x, l]) [.bool true]
      | none => give w [.bool false]
  | "rt.ensure_class", [_, c] =>
    let (w, ok) ← setUp p enter loc (bases p (described c)) w
    if ok then give w [] else return .fault w
  | "object.new", [c] =>
    let name := described c
    held (w.made name ((bases p name).contains "RefCounted") ((t.layout name).map fun (key, _) => (key, none)))
  | "object.deliver", [v] =>
    let some n := World.object? v | throw "object.deliver: no object"
    let name := (w.objects[n]?.map (·.cls)).getD "?"
    if (t.layout name).any fun (key, required) => required && (w.slot n key).isNone then
      return .fault ((w.say (.fault "RequiredMissing" loc)).letGo v)
    give w [v]
  | name, args =>
    let own := builtinNames.map (·.1)
    if own.any fun b => name == s!"{b}.eq.{b}" then match args with
      | [a, b] => give w [.bool (engineEqual w w.deep false 0 a b)]
      | _ => throw name
    else if let some (b, t) := packedNames.find? fun (b, _) => name.startsWith (b ++ ".") then match args with
      | v :: rest => do
        let some xs := w.array? v | throw s!"{name}: no array"
        match ← packedMethod w t (name.drop (b.length + 1)).toString xs rest with
        | .becomes ys => give (w.setArray v ys) []
        | .copy ys => held (w.newBox (.array ys) (.builtin t))
        | .value x => give w [x]
      | [] => throw name
    else if name.startsWith "engine.new." then
      let c := (name.drop 11).toString
      let (w, v) := w.made c ((engineChain engineClasses.length c).contains "RefCounted") []
      -- §4.2.2.2: without a script there is no binding.
      held (w, v.unbind)
    else match accessor name, args with
    | some (x, false), [o] =>
      let some n := World.object? o | throw s!"{name}: no object"
      let some v := (w.objects[n]?).bind (·.props.lookup x) | throw "a property as the engine made it"
      let w := w.say (.prop n x none)
      match w.box? v with
      | some b => held (w.newBox b.items b.ty)
      | none => held (w, v)
    | some (x, true), [o, a] =>
      let some n := World.object? o | throw s!"{name}: no object"
      let v := kept x (match a with | .pair v _ => v | v => v)
      let (w, v) := match w.box? v with | some b => w.newBox b.items b.ty | none => (w, v)
      let old := (w.objects[n]?).bind (·.props.lookup x)
      let w := (w.hold v).say (.prop n x (some (w.shown .plain v)))
      let w := { w with objects := w.objects.modify n fun o => { o with props := (x, v) :: o.props.filter (·.1 != x) } }
      give ((old.map w.letGo).getD w) []
    | _, _ => throw s!"request {name}"

/-! ## Contracts of the library -/

/-- §3.5.2.2 A method of a container as a contract of the library, on the operands behind the descriptions. `types` are what
the descriptions say. What the contract takes is let go here, as the method holds what it keeps by itself. -/
def library (w : World) (loc : CoreK.Loc) (name : String) (types : List Ty) (args : List Value) (takes : List Value) :
    Except String Given := do
  let run (x : M Value) : Except String Given := do
    match { files := [], names := [] : Program }.alone (statement (do let v ← x; onWorld (·.hold v); return v)) w (fun _ => loc) with
    | (.ok v, s) => return .values (takes.foldl World.letGo s.world) 0 (if v == .unit then [] else [v])
    | (.error (.later what), _) => throw what
    | (.error _, s) => return .fault (takes.foldl World.letGo s.world)
  let default (t : Ty) : M (Option Value) :=
    ({ program := { files := [], names := [] } } : Env).default (.node 0) t
  -- §3.5.2.2a §3.5.2.2b: the items of a bare container come as `Variant` and are looked at one by one.
  let from_ (s t : Ty) : Option (Value → Value) :=
    if s == .variant && t != .variant then none else some fun v => convert s t (seenAs s v)
  let array (item : Ty) (method : String) (arg : List Ty) (f : Option (Value → Value)) (args : List Value) : Except String Given :=
    match args with
    | box :: rest => run (Call.array { loc := .node 0, box, item, default := default item } method arg f rest)
    | [] => throw name
  let dict (k v : Ty) (method : String) (arg : List Ty) (f : Option ((Value → Value) × (Value → Value))) (args : List Value) :
      Except String Given :=
    match args with
    | box :: rest => run (Call.dict { loc := .node 0, box, item := v, default := default v } k method arg f rest)
    | [] => throw name
  let pairs (j k u v : Ty) : Option ((Value → Value) × (Value → Value)) := do return (← from_ j k, ← from_ u v)
  match name.splitOn ".", types with
  | ["array", "append_array"], [x, s] => array x "append_array" [.array s] (from_ s x) args
  | ["array", "assign"], [x, s] => array x "assign" [.array s] (from_ s x) args
  | ["array", "concat"], [x] => match args with
    | [a, b] => run (operate (.node 0) .add (.array x) (.array x) a b)
    | _ => throw name
  | ["array", "item"], [x] => match args with
    | [a, .int i] =>
      let some xs := w.array? a | throw name
      match World.place i xs.size with
      | some j => run (do keep (← out (.node 0) a x (xs[j]?.getD .unit)))
      -- §4.5.1a: `front` and `back` are errors where there is nothing. The cases name the kind.
      | none => run (fault (if xs.isEmpty then "EmptyContainer" else "IndexOutOfRange") (.node 0))
    | _ => throw name
  | ["array", "pop"], [x] => match args with
    | [a, .int i] =>
      let some xs := w.array? a | throw name
      if xs.isEmpty then array x "pop_back" [] none [a] else
      match World.place i xs.size with
      | some 0 => array x "pop_front" [] none [a]
      | some j => if j + 1 == xs.size then array x "pop_back" [] none [a] else throw "array.pop in the middle"
      | none => throw "array.pop out of range"
    | _ => throw name
  | ["array", "extreme"], [x] => match args with
    | [a, .bool most] => array x (if most then "max" else "min") [] none [a]
    | _ => throw name
  | ["array", m], [x] => array x m [x] (some fun v => v) args
  | ["array", m], [x, s] => array x m [s] none args
  | ["dict", "lock"], [k, _] => match args with
    | [d, key] =>
      let some es := w.dict? d | throw name
      match (w.entry? d key).bind (es[·]?) with
      | some (l, _) => run (keep (seenAs k l))
      | none => run (keep key)
    | _ => throw name
  | ["dict", "at"], [_, v] => match args with
    | [d, key] =>
      let some es := w.dict? d | throw name
      match (w.entry? d key).bind (es[·]?) with
      | some (_, x) => run (do keep (← out (.node 0) d v x))
      | none => run (fault "KeyMissing" (.node 0))
    | _ => throw name
  | ["dict", "get_or_put"], [k, v] => dict k v "get_or_add" [k, v] none args
  | ["dict", "merge"], [k, v, j, u] => dict k v "merge" [.dict j u] (pairs j k u v) args
  | ["dict", "assign"], [k, v, j, u] => dict k v "assign" [.dict j u] (pairs j k u v) args
  | ["dict", m], k :: v :: rest => dict k v m rest none args
  | _, _ => throw s!"contract {name}"

/-! ## Steps -/

/-- What the next step reads of the store: the slot of the operation and those of its preconditions. -/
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
      | .direct _ | .via _ => ([], ((p.callOf o).map p.sigma.callPresOf).getD [])
      | _ => ([], [])
    let arg : CoreK.PArg → Option Value
      | .arg i => vs[i]?
      | .lit l => l.value
    own ++ (pres.flatMap CoreK.Pre.args).filterMap fun
      | .read s ts ls => do return (.ofNat (← p.sigma.storageId? s ts), ← ls.mapM arg)
      | .val _ => none
  | _ => []

def supply (t : Tables) (d : Drive) : Except String Drive := do
  let mut store := d.run.top.store
  for (s, key) in reads p d.run.top do
    let some family := p.sigma.storages[s.toNat]? | throw "no such storage"
    match ← slot p t d family key with
    | some v => store := store.insert (s, key) (classed d.world v)
    | none => store := store.erase (s, key)
  return { d with run := { d.run with top := { d.run.top with store } } }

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
  let item := t.item
  let t := { t with item := none }
  match before.ctl, before.kont with
  | .eval (.atom (.lit (.loc l))), .op _ (_ :: _) [] :: _ => { t with item := some l }
  | .eval (.op _ [] l), _ => { t with now := l }
  | .eval (.op _ _ l), _ => { t with waiting := l :: t.waiting }
  | .eval _, _ => { t with waiting := if before.kont.length < after.kont.length then .none :: t.waiting else less }
  | .ret _, .op _ _ [] :: _ => { waiting := less, now := t.waiting.headD .none, item }
  | _, _ => { t with waiting := less }

/-- A call that the machine leaves open, with its types at this call: an `X` that is `int` holds nothing. -/
structure Left where
  callee : CoreK.Contract
  targs : List TyId := []
  inputs : List TyId
  outputs : List TyId
  args : List EV

/-- What the next step calls that the machine leaves open: a contract that is no slot, or one at type arguments. -/
def left (st : CoreE.State) : Except String (Option Left) := do
  match st.ctl with
  | .exec (.via c) args =>
    let some k := p.sigma.contracts[c.toNat]? | throw "no such contract"
    return if k.slot then none else some { callee := k, inputs := k.inputs.toList, outputs := k.outputs.toList, args }
  | .exec (.inst i) args =>
    let some inst := p.sigma.insts[i.toNat]? | throw "no such instance"
    let some k := p.sigma.contractOf inst.name | throw s!"no contract {inst.name}"
    if k.slot then throw s!"{k.name}: a slot at type arguments"
    return some { callee := k, targs := inst.targs.toList, inputs := inst.inputs.toList, outputs := inst.outputs.toList, args }
  | _ => return none

/-- A call that the machine leaves open enters the entry of its name, or is one of the library's. -/
def open_ (d : Drive) (loc : CoreK.Loc) : Left → Except String Drive := fun { callee := k, targs, inputs, outputs, args } => do
  let st := d.run.top
  match p.entries.findIdx? (·.name == k.name) with
  | some f => return { d with run := { d.run with top := { st with ctl := .exec (.direct (.ofNat f)) args } } }
  | none =>
    let owned := p.sigma.ownPos inputs.toArray
    let some rest := CoreE.takeAt st.held args owned.toList | throw s!"{k.name}: a holding is missing"
    let takes := owned.toList.filterMap fun i => (args[i.toNat]?).map (·.v)
    let types ← targs.mapM (ty p)
    let operands := (args.map (·.v)).filter fun | .ctx .. | .type _ => false | _ => true
    match ← library d.world loc k.name types operands takes with
    | .values w _ vs =>
      -- What the language leaves open of a result (`unstated`) is none where the contract has none.
      let vs := if outputs.isEmpty then [] else vs.map (classed w)
      let (st, evs) := CoreE.acquireAll { st with held := rest } { tag := "ok", payload := outputs.toArray } (p.sigma.ownPos outputs.toArray) vs
      return { d with world := w, run := { d.run with top := { st with ctl := .ret evs } } }
    | .fault w =>
      let e := p.entry d.run.entry
      return { d with world := w
                      run := { d.run with top := CoreE.exitAll p e { st with held := rest } .fault (.fault w.log.size) } }

def step (t : Tables) (enter : Nat → World → String → List Value → Except String (World × Option (List Value))) (d : Drive) :
    Except String Drive := do
  let trail := d.trails.headD {}
  match ← left p d.run.top with
  | some call => open_ p d trail.now call
  | none =>
    let d ← supply p t d
    let st := d.run.top
    let (world, input) ← if !CoreE.waitsE p st then pure (← absorb p d (CoreE.eventE p st), CoreK.Input.none)
      else match asked p st with
        | some ({ fails := some kind, .. }, _) =>
          pure (d.world.say (.fault kind trail.now), .reply 0 [.fault d.world.log.size] st.store)
        | some (row, args) => match ← answer p t d trail.now (enter (depth p d)) row args with
          | .values w reply vs => pure (w, .reply reply (vs.map (classed w)) st.store)
          | .fault w =>
            let some reply := row.replies.findIdx? (·.kind == .fault) | throw s!"{row.name} cannot fail"
            pure (w, .reply reply [.fault w.log.size] st.store)
        | none => throw "a wait"
    let run := CoreE.stepP p d.run input
    -- `CoreK.hostVal` only stands for what the host computes.
    let run ← match st.ctl, run.top.ctl with
      | .exec (.row q) args, .ret _ => do
        let some q := p.sigma.prims[q.toNat]? | throw "no such primitive"
        pure (match ← primitive q (args.map (·.v)) with
          | some v => { run with top := { run.top with ctl := .ret [{ v }] } }
          | none => run)
      | _, _ => pure run
    let trails := match compare run.calls.length d.run.calls.length with
      | .gt => {} :: d.trails
      | .lt => d.trails.tail
      | .eq => follow st run.top trail :: d.trails.tail
    return { d with run, world, trails }

/-- §4.1.3.1d An entry called by the host in a world, with so many layers below. `fuel` bounds the steps, and those of the
entries that the host enters on the way. `none`: it ended in an error, which is logged. -/
def enter (t : Tables) : Nat → Nat → World → String → List Value → Except String (World × Option (List Value))
  | 0, _, _, name, _ => throw s!"no end of {name}"
  | fuel + 1, below, w, name, args => do
    let some eid := p.entries.findIdx? (·.name == name) | throw s!"no entry {name}"
    let mut d : Drive := { run := CoreE.startP p eid (args.map (classed w)) {}, world := w, below }
    for _ in List.range 1000000 do
      match d.run.top.status, d.run.calls with
      | .run, _ => d ← step p t (enter t fuel) d
      | .done .ok vals _ _, [] => return (d.world, some vals)
      | .done _ _ given handed, [] => return ((given ++ handed).foldl World.letGo d.world, none)
      | .done .., _ => throw "an exit with callers"
      | .stuck why, _ => throw s!"stuck in {name}: {reprStr why}"
    throw s!"no end of {name}"

/-- §4.1.3.1d The entry `name` called by the host in the world `w`, whose results it lets go. -/
def call (name : String) (args : List Value) (w : World) (t : Tables := {}) : Except String World := do
  let (w, r) ← enter p t 64 0 w name (.ctx .sync 0 :: args)
  return (r.getD []).foldl World.letGo w

end

end Meaning.Host
