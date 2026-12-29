/-
What values do by themselves: how two compare (§4.4.2), how one is shown (§6.4.2), and how one
is copied (§4.5.1) or frozen (§4.4.4). Both sides use this, as they use `World`.

An item of a container stands there without the mark of a `Variant` (`bare`). Inside of
containers only values of one type meet, or those of a `Variant`, whose kinds have to be the
same: so an `int` and a `float` are equal only where the operands themselves are (`equal`).
-/
import Meaning.World
import Ops.Prims

namespace Meaning
open CoreK (Value)
open Types (Ty)

/-- §3.1.1.3a -/
def some_ (v : Value) : Value := .arm "Some" (.pair v .unit)

/-- §3.1.1.3a -/
def none_ : Value := .arm "None" .unit

/-- §6.1.2.2 -/
def bare : Value → Value
  | .variant v => v
  | v => v

/-- §2.6.1b A value out of a container, or out of a `Variant`, as one of the type `t`. -/
def seenAs (t : Ty) (v : Value) : Value := if t == .variant then .variant (bare v) else v

/-- §4.2.1a A value with other things in the places of those that it holds. -/
def mapThings (f : Value → Value) : Value → Value
  | .full v => .full (mapThings f v)
  | .pair a b => .pair (mapThings f a) (mapThings f b)
  | .arm t v => .arm t (mapThings f v)
  | .variant v => .variant (mapThings f v)
  | .seg v => .seg (mapThings f v)
  | v => f v

/-- §4.2.2.1 The objects and containers that a value leads to, also an object that nobody counts and a reference does not hold. -/
def things : Value → List Value
  | .full v | .arm _ v | .variant v | .seg v => things v
  | .pair a b => things a ++ things b
  | .handle n => [.handle n]
  | v => match v with | .obj _ | .bound .. => [v] | _ => []

/-- §3.1.1.2c §1.3.2e What a path is made of, as text: its names without empty ones, and what stands behind a `:`. So `a//b` is the path `a/b`. The
engine makes an empty one of a path that has an empty name behind a `:` (6b1d992 core/string/node_path.cpp:419). -/
def pathText (s : String) : String :=
  let (names, rest) := match s.splitOn ":" with
    | names :: rest => (names, if rest.getLast? == some "" then rest.dropLast else rest)
    | [] => ("", [])
  if rest.contains "" then "" else
  (if names.startsWith "/" then "/" else "") ++ "/".intercalate ((names.splitOn "/").filter (· != ""))
    ++ String.join (rest.map (":" ++ ·))

/-- §3.2.1h1 §1.4.2b The type of the key `a` in `{a = 1}`, whose keys are of the type `t`: a `StringName` where these are `Variant`. -/
def nameKey (t : Ty) : Ty := if t.peel.2 == .variant then .builtin .stringName else .builtin .string

/-- §3.5.2.2 What the text leaves to the engine and nothing here knows, as what `insert` gives. It shows as `?`. -/
def unstated : Value := .engine "unstated" []

/-- §4.4.1d What a packed array keeps of a value. -/
def narrow : Option Types.Builtin → Value → Value
  | some .packedByteArray, .int n => .int (Ops.wrapUint8 n)
  | some .packedInt32Array, .int n => .int (Ops.wrapInt32 n)
  | some .packedFloat32Array, .float b => .float (Ops.float32 (.ofBits b)).toBits
  | _, v => v

/-- §4.4.1c §4.4.1d The vectors whose parts are whole numbers of 32 bits. -/
def intVectors : List String := ["Vector2i", "Vector3i", "Vector4i"]

/-- §4.4.1d The parts of a value of the engine in turn, each by its name with its type. Such a value is all its numbers, a `float` as
its bits. Other names, as `end`, are worked out by the engine. -/
def partsOf (t : String) : List (String × String) :=
  let all (type : String) (names : List String) := names.map (·, type)
  match t with
  | "Vector2i" => all "int" ["x", "y"]
  | "Vector3i" => all "int" ["x", "y", "z"]
  | "Vector4i" => all "int" ["x", "y", "z", "w"]
  | "Vector2" => all "float" ["x", "y"]
  | "Vector3" => all "float" ["x", "y", "z"]
  | "Vector4" | "Quaternion" => all "float" ["x", "y", "z", "w"]
  | "Color" => all "float" ["r", "g", "b", "a"]
  | "Rect2i" => all "Vector2i" ["position", "size"]
  | "Rect2" => all "Vector2" ["position", "size"]
  | "AABB" => all "Vector3" ["position", "size"]
  | "Plane" => [("normal", "Vector3"), ("d", "float")]
  | "Basis" => all "Vector3" ["x", "y", "z"]
  | "Transform2D" => all "Vector2" ["x", "y", "origin"]
  | "Transform3D" => [("basis", "Basis"), ("origin", "Vector3")]
  | "Projection" => all "Vector4" ["x", "y", "z", "w"]
  | _ => []

/-- §4.5.1a Those whose parts have an index too. -/
def isIndexed (t : String) : Bool := !["Rect2i", "Rect2", "AABB", "Plane", "Transform3D"].contains t && !(partsOf t).isEmpty

/-- §4.4.1d How many numbers a part of this type has. No type has more than three others in one another. -/
def width : Nat → String → Nat
  | n + 1, t => if t == "int" || t == "float" then 1 else ((partsOf t).map (width n ·.2)).sum
  | 0, _ => 0

/-- §4.4.1d The type of the part `i`, its first number and how many it has. -/
def partAt (t : String) (i : Nat) : Option (String × Nat × Nat) :=
  (partsOf t)[i]?.map fun (_, type) => (type, (((partsOf t).take i).map (width 4 ·.2)).sum, width 4 type)

/-- §4.4.1d A part as a value. -/
def partOf (part : String × Nat × Nat) (numbers : List UInt64) : Value :=
  let mine := (numbers.drop part.2.1).take part.2.2
  match part.1, mine with
  | "int", [n] => .int n.toInt64
  | "float", [bits] => .float bits
  | t, ns => .engine t ns

/-- §4.4.1d What a part keeps of a value that is written into it: the low 32 bits of an `int`, and of a `float` what one of single
precision can be. -/
def numbersOf : Value → List UInt64
  | .int n => [(Ops.wrapInt32 n).toUInt64]
  | .float bits => [(Ops.float32 (.ofBits bits)).toBits]
  | .engine _ ns => ns
  | _ => []

namespace World

/-- §4.4.3 How deep values stand in one another: each container comes once on a way without a
circle, and no type nests a thousand layers between two of them. -/
def deep (w : World) : Nat := 1000 * (w.boxes.size + 1)

/-! ## Comparisons -/

/-- §4.4.2b `String` and `StringName` are the same text. -/
def sameText (k : CoreK.TextKind) (s : String) (l : CoreK.TextKind) (t : String) : Bool :=
  s == t && (k == l || (k != .path && l != .path))

/-- §4.4.2c §4.4.2d Two numbers, by their bits. Each `NAN` is one key (`key`). -/
def sameFloat (key : Bool) (a b : UInt64) : Bool :=
  let (a, b) := (Float.ofBits a, Float.ofBits b)
  Ops.eqFloat a b || (key && a != a && b != b)

/-- §4.4.2b §4.4.2c §4.4.2d Two values of the engine's type `t`, number by number (6b1d992 core/variant/variant.cpp:3171-3190). -/
def sameWords (key : Bool) (t : String) (ms ns : List UInt64) : Bool :=
  if (partsOf t).isEmpty || t == "Rect2i" || intVectors.contains t then ms == ns
  else ms.length == ns.length && (ms.zip ns).all fun (a, b) => sameFloat key a b

/-- §4.4.2h Whether the items of the two lists go together one by one: each is in one pair, and `goes` holds for all of them. -/
def paired {α : Type} (goes : α → α → Bool) : List α → List α → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => ys.zipIdx.any fun (y, i) => goes x y && paired goes xs (ys.eraseIdx i)

/-- §4.4.2 §4.4.2b §4.4.2c §4.4.2d §4.4.2e §4.4.2f §4.4.2h §4.4.3.1 Whether two values are equal, or the same key (`key`). `seen` has the pairs of
containers on the way here: where a pair comes again, nothing on this circle has told them
apart. -/
def alike (w : World) (key : Bool) : Nat → List (Value × Value) → Value → Value → Bool
  | 0, _, _, _ => false
  | fuel + 1, seen, a, b => match bare a, bare b with
    | .unit, .obj 0 | .obj 0, .unit => !key
    | .int m, .int n => m == n
    | .float a, .float b => sameFloat key a b
    | .engine t ms, .engine u ns => t == u && sameWords key t ms ns
    | .text k s, .text l t => sameText k s l t
    | .pair a as, .pair b bs => alike w key fuel seen a b && alike w key fuel seen as bs
    | .arm s a, .arm t b => s == t && alike w key fuel seen a b
    | .handle m, .handle n =>
      let pair := (Value.handle m, Value.handle n)
      if seen.contains pair || (key && m == n) then true else
      let go := alike w key fuel (pair :: seen)
      match w.boxes[m]?, w.boxes[n]? with
      | some a, some b => a.packed == b.packed && match a.items, b.items with
        | .array xs, .array ys => xs.size == ys.size && (xs.zip ys).all fun (x, y) => go x y
        | .dict ds, .dict es => ds.size == es.size
            && paired (fun (k, x) (l, y) => alike w true fuel (pair :: seen) k l && go x y) ds.toList es.toList
        | _, _ => false
      | _, _ => false
    | a, b => a.unbind == b.unbind

/-- §4.4.3.3 Two moments of one run beside each other: what `w'` has in its containers stands behind that of `w`, by the numbers that
`moved` gives. An object is the same one at both. -/
def beside (w w' : World) : World :=
  let moved := mapThings fun | .handle n => .handle (n + w.boxes.size) | v => v
  { w with boxes := w.boxes ++ w'.boxes.map fun b => { b with items := match b.items with
      | .array xs => .array (xs.map moved)
      | .dict es => .dict (es.map fun (k, x) => (moved k, moved x)) } }

/-- §4.4.3.3 Whether `a` in `w` and `b` in `w'` are the same key. -/
def sameKey (w w' : World) (a b : Value) : Bool :=
  let both := w.beside w'
  both.alike true both.deep [] a (mapThings (fun | .handle n => .handle (n + w.boxes.size) | v => v) b)

/-- §4.4.3.3 What a hash has to keep, whatever it works out: at any two moments of a run, the same key has the same hash. -/
def IsHash (h : World → Value → UInt64) : Prop := ∀ w w' a b, sameKey w w' a b = true → h w a = h w' b

/-- §4.4.4.1b How the engine looks at two values: by the hash of each, at a key itself, and at what stands in a key. -/
inductive Look where
  | hash | key | inner
  deriving BEq

/-- §4.4.4.1b Whether two values are alike to the engine (6b1d992 core/variant/variant.cpp:2842, 3209 and 3433, core/variant/array.cpp:189 and
core/variant/dictionary.cpp:384). A dictionary has another hash where its entries stand in another order. A `String` and a `StringName` have one
hash, and are the same as a key, also in a dictionary that is a key itself, but not as an item. That two others have one hash by chance is left
out, and so is that the engine looks no deeper than a hundred containers. `seen` as for `alike`. -/
def hostAlike (w : World) : Nat → List (Value × Value) → Look → Value → Value → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, seen, look, a, b => match bare a, bare b with
    | .float a, .float b => sameFloat (look != .inner) a b
    | .engine t ms, .engine u ns => t == u && sameWords true t ms ns
    | .text k s, .text l t => if look == .inner then k == l && s == t else sameText k s l t
    | .unit, .bool false | .bool false, .unit => look == .hash
    | .handle m, .handle n =>
      let pair := (Value.handle m, Value.handle n)
      if seen.contains pair || m == n then true else
      let go := hostAlike w fuel (pair :: seen)
      match w.boxes[m]?, w.boxes[n]? with
      | some a, some b => a.packed == b.packed && match a.items, b.items with
        | .array xs, .array ys =>
          let item : Look := if look == .hash then .hash else if a.packed.isSome then .key else .inner
          xs.size == ys.size && (xs.zip ys).all fun (x, y) => go item x y
        | .dict ds, .dict es => ds.size == es.size && if look == .hash then (ds.zip es).all fun ((k, x), l, y) => go .hash k l && go .hash x y
            else ds.all fun (k, x) => es.any fun (l, y) => go .key k l && go .inner x y
        | _, _ => false
      | _, _ => false
    | a, b => a.unbind == b.unbind

/-- §4.4.4.1a §4.4.4.1b The entry of the dictionary `box` that a key finds: by the rule of the engine in a bare one, and of the language in any other. -/
def entry? (w : World) (box k : Value) : Option Nat := do
  let es ← w.dict? box
  let own := (w.box? box).any (·.ty == .builtin .bareDict)
  es.findIdx? fun (l, _) => if own then w.hostAlike w.deep [] .hash l k && w.hostAlike w.deep [] .key l k else w.alike true w.deep [] l k

/-- §3.5.1e2 §4.4.2b Make the innermost tag explicit and add any missing outer layers. -/
def layered (s t : Ty) (v : Value) : Value :=
  (List.range (t.layerCount - s.layerCount)).foldl (fun v _ => some_ v) (tags s v)
where
  /-- §3.1.1.3 §4.4.2b -/
  tags : Ty → Value → Value
    | .option u, .arm "Some" (.pair v .unit) => some_ (tags u v)
    | .variant, v => match bare v with
      | .unit | .obj 0 => none_
      | x => some_ x
    | _, v => v

/-- §3.5.1e2 The payloads of two values of the same layers, if both have one. -/
def payloads : Value → Value → Option (Value × Value)
  | .arm "Some" (.pair a .unit), .arm "Some" (.pair b .unit) => payloads a b
  | .arm "None" _, _ | _, .arm "None" _ => none
  | a, b => some (a, b)

/-- §4.4.2b -/
def bareOnes (both : Option (Value × Value)) : Option (Value × Value) := both.map fun (a, b) => (bare a, bare b)

/-- §4.4.2a §4.4.2b §3.5.1e2 §6.1.2.1a3 `a == b` for operands of the types `s` and `t`. Two numbers are compared by their exact values, also in a
`Variant`. What lies in the two, as the items of an array, is compared by kind. -/
def equal (w : World) (s t : Ty) (a b : Value) (numbers : Bool := true) : Bool :=
  let (a, b) := (layered s t a, layered t s b)
  match bareOnes (payloads a b) with
  | some (.int i, .float x) => numbers && Ops.eqIntFloat i (.ofBits x)
  | some (.float x, .int i) => numbers && Ops.eqIntFloat i (.ofBits x)
  | _ => w.alike false w.deep [] a b

/-- §3.2.4 §4.5.1f3 Whether an item of the type `t` is the `x` of the type `s` that is looked for. That is `x == item`, but for two numbers of
different kinds: they are apart if the type of the item is `Variant`, and if the items are written out, where that of `x` is. -/
def isItem (w : World) (written : Bool) (s t : Ty) (x item : Value) : Bool :=
  w.equal s t x item (numbers := t != .variant && (!written || s != .variant))

/-- §4.4.2h §4.4.3.2 `a < b` for two values of one type, `none` where a circle never decides. The
first place that is not equal decides, also where it holds a `NAN`. -/
def less (w : World) : Nat → List (Value × Value) → Value → Value → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, seen, a, b => match bare a, bare b with
    | .int m, .int n => some (decide (m < n))
    | .int m, .float b => some (Ops.ltIntFloat m (.ofBits b))
    | .float a, .int n => some (Ops.ltFloatInt (.ofBits a) n)
    | .float a, .float b => some (Ops.ltFloat (.ofBits a) (.ofBits b))
    | .bool a, .bool b => some (!a && b)
    | .text _ s, .text _ t => some (decide (s < t))
    | .arm s a, .arm t b => if s == t then less w fuel seen a b else some (s == "None")
    | .pair a as, .pair b bs =>
      if w.alike false w.deep [] a b then less w fuel seen as bs else less w fuel seen a b
    | .handle m, .handle n =>
      let pair := (Value.handle m, Value.handle n)
      if seen.contains pair then none else
      match w.array? (.handle m), w.array? (.handle n) with
      | some xs, some ys =>
        match (xs.zip ys).find? fun (x, y) => !w.alike false w.deep [] x y with
        | some (x, y) => less w fuel (pair :: seen) x y
        | none => some (decide (xs.size < ys.size))
      | _, _ => none
    | _, _ => some false

/-! ## Copies -/

/-- §4.5.1d Each container is copied once, so what was shared is shared in the copy. -/
structure Copy where
  world : World
  done : List (Nat × Value) := []

/-- §4.5.1d §4.4.4.2a A copy of a value with the containers in it, all frozen or all free. The keys of
a dictionary are frozen already and stay. Nobody holds the copy yet. -/
def copy (freeze : Bool) : Nat → Copy → Value → Copy × Value
  | 0, c, v => (c, v)
  | fuel + 1, c, v => match v with
    | .pair a b =>
      let (c, a) := copy freeze fuel c a
      let (c, b) := copy freeze fuel c b
      (c, .pair a b)
    | .arm t a => let (c, a) := copy freeze fuel c a; (c, .arm t a)
    | .variant a => let (c, a) := copy freeze fuel c a; (c, .variant a)
    | .handle n => match c.done.lookup n, c.world.boxes[n]? with
      | some v, _ => (c, v)
      | none, none => (c, v)
      | none, some b =>
        if freeze && b.frozen then (c, v) else
        let new := Value.handle c.world.boxes.size
        let boxes := c.world.boxes.push { items := .array #[], ty := b.ty }
        let c : Copy := { world := { c.world with boxes }, done := (n, new) :: c.done }
        let (c, items) := match b.items with
          | .array xs =>
            let (c, ys) := xs.foldl (init := (c, (#[] : Array Value))) fun ((c, ys) : Copy × Array Value) x =>
              let (c, y) := copy freeze fuel c x
              (c, ys.push y)
            (c, Items.array ys)
          | .dict es =>
            let (c, ys) := es.foldl (init := (c, (#[] : Array (Value × Value)))) fun ((c, ys) : Copy × Array (Value × Value)) (k, x) =>
              let (c, k) := if freeze then copy freeze fuel c k else (c, k)
              let (c, y) := copy freeze fuel c x
              (c, ys.push (k, y))
            (c, Items.dict ys)
        let w := items.values.foldl hold c.world
        let filled (b : Box) : Box := { b with items, readOnly := freeze, frozen := freeze }
        ({ c with world := w.onBox new filled }, new)
    | v => (c, v)

/-- §4.4.4.2a -/
def freeze (w : World) (v : Value) : World × Value :=
  let (c, v) := copy true w.deep { world := w } v
  (c.world, v)

/-- §4.5.1d -/
def deepCopy (w : World) (v : Value) : World × Value :=
  let (c, v) := copy false w.deep { world := w } v
  (c.world, v)

/-- §4.5.1d The containers in a value, also in one another. -/
def boxesIn (w : World) (v : Value) : List Nat :=
  let boxes (vs : List Value) : List Nat := (vs.flatMap things).filterMap fun | .handle n => some n | _ => none
  (List.range w.boxes.size).foldl (init := (boxes [v]).eraseDups) fun ns _ =>
    (ns ++ boxes (ns.flatMap fun n => (w.boxes[n]?.map (·.items.values)).getD [])).eraseDups

/-- §4.5.1d The objects in a value, through all the containers in it. -/
def objectsIn (w : World) (v : Value) : List Nat :=
  ((v :: (w.boxesIn v).flatMap fun n => (w.boxes[n]?.map (·.items.values)).getD []).flatMap things |>.filterMap object?).eraseDups

/-- §4.5.1d Other objects in the places of some in the containers `ns`, and what these held before. -/
def exchange (w : World) (ns : List Nat) (new : List (Nat × Value)) : World × List Value :=
  let other := mapThings fun v => ((object? v).bind fun n => new.lookup n).getD v
  ns.foldl (init := (w, [])) fun (w, gone) n => match w.boxes[n]? with
    | none => (w, gone)
    | some b =>
      let items : Items := match b.items with
        | .array xs => .array (xs.map other)
        | .dict es => .dict (es.map fun (k, x) => (other k, other x))
      ((items.values.foldl hold w).onBox (.handle n) ({ · with items }), gone ++ b.items.values)

/-- §4.5.1d A new object as the engine makes one of a resource: with its properties, and a container in one is another one. None of a class
of the program, whose script would run. -/
def again (w : World) (resource : Value) : Option (World × Value) := do
  let o ← (object? resource).bind (w.objects[·]?)
  if !(o.isA.getD []).isEmpty || !o.slots.isEmpty then none
  let (w, v) := w.newObject o.cls o.counted []
  let (w, props) := o.props.foldl (init := (w, [])) fun (w, props) (x, p) =>
    let (w, p) := match w.box? p with | some b => w.newBox b.items b.ty | none => (w, p)
    (w.hold p, props ++ [(x, p)])
  return ({ w with objects := w.objects.modify (w.objects.size - 1) ({ · with props, isA := o.isA }) }, v)

/-- §4.4.4.2c What a read hands out of a container, a struct or a constant: a packed array that is
frozen comes as a copy of its own. -/
def handOut (w : World) (v : Value) : World × Value :=
  let plain := bare v
  match w.box? plain with
  | some b =>
    if !b.frozen || b.packed.isNone then (w, v) else
    let (w, new) := w.newBox b.items b.ty
    (w, if plain == v then new else .variant new)
  | none => (w, v)

/-- §4.4.4.2c A shallow copy keeps the keys and hands out each value once. -/
def handOutEntries (w : World) (es : Array (Value × Value)) : World × Array (Value × Value) :=
  es.foldl (init := (w, #[])) fun (w, ys) (k, x) =>
    let (w, y) := w.handOut x
    (w, ys.push (k, y))

/-- §6.1.2.2f Whether an item can be handed over as one of the type `t`. The outside can have left nothing in the place of an object, and an
object can have lost its script or got another one. One that was freed is handed over (§6.1.2.2g). -/
def delivers (w : World) : Ty → Value → Bool
  | .option t, .arm "Some" (.pair v .unit) => delivers w t v
  | .cls c _, v => match object? (bare v), c with
    | some n, .script d => (w.objects[n]?).all fun o => !o.alive || o.isA.all (·.contains d)
    | some _, .engine _ => true
    | none, _ => false
  | _, _ => true

/-- §6.1.2.2d §6.1.2.2f §6.1.2.2g1 What an item of `box` is where it is read as one of the type `t`, `none` where it is not of this type. In a
container that the engine could have, an object is seen with the script that it has now. One that only the language has keeps its
reference. -/
def read (w : World) (box : Value) (t : Ty) (v : Value) : Option Value :=
  let now : Value → Value
    | .bound id b _ => .bound id (((object? (.bound id b)).bind (w.objects[·]?.map (·.binding))).getD b)
    | v => v
  let v := if (w.box? box).any fun b => (mark b.ty).isSome then mapThings now v else v
  if w.delivers t v then some (seenAs t v) else none

/-- §4.4.4.1b §4.4.4.2b §4.4.4.2a Sets the entry of `k`: one that is there keeps its key and place, a new key is
copied and frozen. Gives what goes: the old value. -/
def put (w : World) (box k x : Value) : World × List Value :=
  match w.dict? box with
  | none => (w, [])
  | some es => match w.entry? box k with
    | some i =>
      ((w.hold x).setDict box (es.modify i fun (l, _) => (l, x)), [(es[i]?.map (·.2)).getD .unit])
    | none =>
      let (w, l) := w.freeze k
      (((w.hold l).hold x).setDict box (es.push (l, x)), [])

/-! ## Texts -/

/-- §6.4.2a The digits of `n / 10 ^ places`, without zeros at the end but for one behind the point. -/
def decimal (n places : Nat) : String :=
  let digits := toString (n % 10 ^ places)
  let digits := List.replicate (places - digits.length) '0' ++ digits.toList
  let digits := (digits.reverse.dropWhile (· == '0')).reverse
  toString (n / 10 ^ places) ++ "." ++ if digits.isEmpty then "0" else String.ofList digits

/-- §6.4.2a A `float` as the cases of tests/cases/ch6/tables-text.pet have it from the engine: 14
places behind the point, and one less for each digit of the whole part after the first. -/
def floatText (bits : UInt64) : String :=
  let x := Float.ofBits bits
  if x != x then "nan" else
  let sign := if bits &&& 0x8000000000000000 != 0 && x != 0 then "-" else ""
  let field := ((bits >>> 52) &&& 0x7FF).toNat
  let low := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if field == 0x7FF then sign ++ "inf" else
  -- The value is `m * 2 ^ (e - 1075)`.
  let (m, e) := if field == 0 then (low, 1) else (low + 0x10000000000000, field)
  let (top, unit) := (m * 2 ^ (e - 1075), 2 ^ (1075 - e))
  if top % unit == 0 then sign ++ toString (top / unit) ++ ".0" else
  let places := 14 - ((toString (top / unit)).length - 1)
  let (q, r) := (top * 10 ^ places / unit, top * 10 ^ places % unit)
  sign ++ decimal (if unit < 2 * r || (unit == 2 * r && q % 2 == 1) then q + 1 else q) places

/-- §6.4.2e -/
def quoted (kind : CoreK.TextKind) (s : String) : String :=
  let escaped := s.foldl (init := "") fun t c => t ++ match c with
    | '\\' => "\\\\"
    | '"' => "\\\""
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | c => c.toString
  (match kind with | .string => "" | .name => "&" | .path => "^") ++ "\"" ++ escaped ++ "\""

/-- §6.4.2a §6.4.2b §6.4.2c §6.4.2d §6.4.2e How `print` shows a value, `inside` another one. `path` has the
containers around it. -/
def text (w : World) : Nat → List Nat → Bool → Shape → Value → String
  | 0, _, _, _, _ => "..."
  | fuel + 1, path, inside, shape, v => match shape, bare v with
    | _, .unit => "<null>"
    | _, .int n => toString n
    | _, .bool b => toString b
    | _, .float bits => floatText bits
    | _, .text kind s => if inside then quoted kind s else s
    | shape, .arm tag (.pair v .unit) =>
      let shape := match shape with | .option s => s | s => s
      s!"{tag}({text w fuel path true shape v})"
    | _, .arm tag _ => tag
    | .struct_ name, .pair a as =>
      let items := ((w.structs.lookup name).getD []).zip (Value.pair a as).items
      let shown := items.map fun ((x, s), v) => s!"{x} = {text w fuel path true s v}"
      s!"{(name.splitOn ".").getLastD name}({", ".intercalate shown})"
    | shape, .handle n =>
      if path.contains n then "..." else
      let go := text w fuel (n :: path) true
      match w.boxes[n]?.map Box.items with
      | some (.array xs) =>
        let shape := match shape with | .array s => s | _ => .plain
        "[" ++ ", ".intercalate (xs.toList.map (go shape)) ++ "]"
      | some (.dict es) =>
        let (k, x) := match shape with | .dict k x => (k, x) | _ => (.plain, .plain)
        "{ " ++ ", ".intercalate (es.toList.map fun (a, b) => go k a ++ ": " ++ go x b) ++ " }"
      | none => "?"
    | _, v => match object? v with
      | some n => s!"<{((w.objects[n]?).map Object.cls).getD "?"}#{n}>"
      | none => "?"

/-- §6.4.2 -/
def shown (w : World) (shape : Shape) (v : Value) : String := w.text w.deep [] false shape v

end World
end Meaning
