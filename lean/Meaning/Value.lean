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

/-- §3.5.2.2 What the text leaves to the engine and nothing here knows, as what `insert` gives. It shows as `?`. -/
def unstated : Value := .engine "unstated" []

/-- §4.4.1d What a packed array keeps of a value. -/
def narrow : Option Types.Builtin → Value → Value
  | some .packedByteArray, .int n => .int (Ops.wrapUint8 n)
  | some .packedInt32Array, .int n => .int (Ops.wrapInt32 n)
  | some .packedFloat32Array, .float b => .float (Ops.float32 (.ofBits b)).toBits
  | _, v => v

/-- §4.4.1d The vectors whose parts are whole numbers of 32 bits. -/
def intVectors : List String := ["Vector2i", "Vector3i", "Vector4i"]

namespace World

/-- §4.4.3 How deep values stand in one another: each container comes once on a way without a
circle, and no type nests a thousand layers between two of them. -/
def deep (w : World) : Nat := 1000 * (w.boxes.size + 1)

/-! ## Comparisons -/

/-- §4.4.2b `String` and `StringName` are the same text. -/
def sameText (k : CoreK.TextKind) (s : String) (l : CoreK.TextKind) (t : String) : Bool :=
  s == t && (k == l || (k != .path && l != .path))

/-- §4.4.2 §4.4.2b §4.4.2c §4.4.2d §4.4.2e §4.4.2f §4.4.3.1 Whether two values are equal, or the same key (`key`). `seen` has the pairs of
containers on the way here: where a pair comes again, nothing on this circle has told them
apart. -/
def alike (w : World) (key : Bool) : Nat → List (Value × Value) → Value → Value → Bool
  | 0, _, _, _ => false
  | fuel + 1, seen, a, b => match bare a, bare b with
    | .int m, .int n => m == n
    | .float a, .float b =>
      let (a, b) := (Float.ofBits a, Float.ofBits b)
      Ops.eqFloat a b || (key && a != a && b != b)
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
        | .dict ds, .dict es => ds.size == es.size && ds.all fun (k, x) => es.any fun (l, y) =>
            alike w true fuel (pair :: seen) k l && go x y
        | _, _ => false
      | _, _ => false
    | a, b => a.unbind == b.unbind

/-- §4.4.4.1a The entry of a dictionary that a key finds. -/
def entry? (w : World) (es : Array (Value × Value)) (k : Value) : Option Nat :=
  es.findIdx? fun (l, _) => w.alike true w.deep [] l k

/-- §3.5.1e2 A value with `s` layers of `T?` beside one with `t`. -/
def layered (s t : Nat) (v : Value) : Value :=
  (List.range (t - s)).foldl (fun v _ => .arm "Some" (.pair v .unit)) v

/-- §3.5.1e2 The payloads of two values of the same layers, if both have one. -/
def payloads : Value → Value → Option (Value × Value)
  | .arm "Some" (.pair a .unit), .arm "Some" (.pair b .unit) => payloads a b
  | .arm "None" _, _ | _, .arm "None" _ => none
  | a, b => some (a, b)

/-- §4.4.2a §3.5.1e2 `a == b` for operands of the types `s` and `t`. -/
def equal (w : World) (s t : Ty) (a b : Value) : Bool :=
  let (m, n) := (s.peel.1, t.peel.1)
  let (a, b) := (layered m n a, layered n m b)
  match payloads a b with
  | some (.int i, .float x) => Ops.eqIntFloat i (.ofBits x)
  | some (.float x, .int i) => Ops.eqIntFloat i (.ofBits x)
  | _ => w.alike false w.deep [] a b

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

/-- §4.5.1d The objects in a value, through all the containers in it. -/
def objectsIn (w : World) (v : Value) : List Nat :=
  let within (ns : List Nat) : List Value := ns.flatMap fun n => ((w.boxes[n]?.map (·.items.values)).getD []).flatMap things
  let boxes (vs : List Value) : List Nat := vs.filterMap fun | .handle n => some n | _ => none
  let all := (List.range w.boxes.size).foldl (fun ns _ => (ns ++ boxes (within ns)).eraseDups) (boxes (things v))
  ((things v ++ within all).filterMap object?).eraseDups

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
    | .bound id b => .bound id (((object? (.bound id b)).bind (w.objects[·]?.map (·.binding))).getD b)
    | v => v
  let v := if (w.box? box).any fun b => (mark b.ty).isSome then mapThings now v else v
  if w.delivers t v then some (seenAs t v) else none

/-- §4.4.4.1b §4.4.4.2b §4.4.4.2a Sets the entry of `k`: one that is there keeps its key and place, a new key is
copied and frozen. Gives what goes: the old value. -/
def put (w : World) (box k x : Value) : World × List Value :=
  match w.dict? box with
  | none => (w, [])
  | some es => match w.entry? es k with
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
