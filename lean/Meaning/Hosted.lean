/-
What the host of Core-E gives, by programs of a few lines. The rows are those of
src/ops/library.e, and each result is worked out by hand from the clause that stands beside it.
-/
import Meaning.Counted

namespace Meaning.Hosted

/-! ## Core-E by hand -/

/-- The rows that most of the programs need, and the ends of what they hold. -/
def rows : String := "
type Object = class
type RefCounted = class extends Object
type script.A = class extends RefCounted bound
type script.Item = class extends RefCounted bound
storage array.writable[int](Array[int]): bool ro shared
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request array.push[int](Array[int], int) borrow [0] pre @array.writable[int](#0) else ReadOnly { done() }
request value.text[Array[int]](Array[int]) borrow [0] yields { done(String) failed(Fault) fault }
request value.text[int](int) yields { done(String) failed(Fault) fault }
request value.text[bool](bool) yields { done(String) failed(Fault) fault }
request value.text[float](float) yields { done(String) failed(Fault) fault }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[Array[X]](Array[X]) take [0] yields releases { done() }
request value.drop[String](String) take [0] yields releases { done() }
request value.drop[script.A](script.A) take [0] yields releases { done() }
request value.drop[script.Item](script.Item) take [0] yields releases { done() }
request object.new[script.Item](Type[script.Item]) yields { made(script.Item) failed(Fault) fault }
request rt.print(String) borrow [0] yields { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
"

/-- `rows` without the lines that `more` has itself, `more`, and a function `go` with the steps `body`. -/
def text (more body : String) (entries := "") : String :=
  Compare.link [rows, more, "contract script.A.func.go(Ctx) -> () delta 1 { ok fault stop }"]
    ++ "\nscript.A.func.go(ctx: Ctx) -> () {\n seq(scope s_0 {\n" ++ body ++ "\nvalues() }, return())\n}\n" ++ entries

/-- What a run of `go` shows. Nothing is held after it. -/
def shows (more body : String) (entries := "") : Except String (List String) := do
  let p ← CoreE.parse (text more body entries)
  -- `checkE` does not read these rows yet.
  if ["\ninst ", "\nimpl "].all fun row => (more.splitOn row).length == 1 then CoreE.checkE p
  let w ← Host.call p "script.A.func.go" [] { structs := Host.structs p }
  unless Trial.free w do throw "something is still held"
  return Obs.showsAll w.log.toList

def gives (r : Except String (List String)) (lines : List String) : Bool := match r with | .ok ls => ls == lines | .error _ => false
def stops (r : Except String (List String)) (why : String) : Bool := match r with | .error e => (e.splitOn why).length > 1 | .ok _ => false

def let_ (x what : String) : String := s!"let ({x}) = {what} in\n"
def ask (row args : String) : String := s!"op[ask {row}]({args}) @go#func_1"
def do_ (what : String) : String := let_ "" what
def print (type x : String) : String := do_ (ask "rt.print" (ask s!"value.text[{type}]" x))
/-- An `Array[int]` with these items. -/
def ints (x : String) (items : List Int) : String :=
  let_ x (ask "array.new[int]" "op[type int]() @go#func_1") ++ String.join (items.map fun i => do_ (ask "array.push[int]" s!"{x}, {i}"))
def say (s : String) : String := do_ (ask "rt.print" s!"\"{s}\"")
def call (name args : String) : String := s!"op[direct {name}](ctx, op[type int]() @go#func_1, {args}) @go#func_1"
def failed (kind : String) (piece := "go") (node := 1) : String :=
  s!"! {kind} at CoreK.Loc.code {reprStr piece} (some (CoreK.Role.func)) (CoreK.Spot.node {node})"

/-! ## Contracts of the library, at the types of the call -/

def fill := "contract array.fill[X](Ctx, Type[X], &Array[X], X) -> () delta 0 { ok fault stop }
inst array.fill[int](Ctx, Type[int], &Array[int], int) -> ()"
def item := "contract array.item[X](Ctx, Type[X], &Array[X], int) -> (X) delta 0 { ok fault stop }
inst array.item[int](Ctx, Type[int], &Array[int], int) -> (int)"
def extreme := "contract array.extreme[X: Ord](Ctx, Type[X], &Array[X], bool) -> (X) delta 0 { ok fault stop }
inst array.extreme[int](Ctx, Type[int], &Array[int], bool) -> (int)"

-- §4.5.1e: every place gets the value. An `int` is held by nobody.
#guard gives (shows fill (ints "a" [3, 1, 2] ++ do_ (call "array.fill[int]" "a, 5") ++ print "Array[int]" "a")) ["[5, 5, 5]"]
-- §3.5.2.2a §4.5.1a: the first item, and the least one.
#guard gives (shows item (ints "a" [3, 1, 2] ++ let_ "x" (call "array.item[int]" "a, 0") ++ print "int" "x")) ["3"]
#guard gives (shows extreme (ints "a" [3, 1, 2] ++ let_ "x" (call "array.extreme[int]" "a, false") ++ print "int" "x")) ["1"]
-- §4.5.1a: an error where there is nothing. The kind is the one of ch4/containers.pet:100 and ch4/tables-containers.pet:17.
#guard gives (shows item (ints "a" [] ++ let_ "x" (call "array.item[int]" "a, 0") ++ print "int" "x")) [failed "EmptyContainer"]
#guard gives (shows item (ints "a" [] ++ let_ "x" (call "array.item[int]" "a, -1") ++ print "int" "x")) [failed "EmptyContainer"]


def bareRows := "
storage array.writable[Variant](Array[Variant]): bool ro shared
request array.new[Variant](Type[Variant]) { done(Array[Variant]) }
request array.push[Variant](Array[Variant], Variant) take [1] borrow [0] pre @array.writable[Variant](#0) else ReadOnly { done() }
request variant.of[String](String) take [0] { done(Variant) failed(Fault) fault }
request variant.of[int](int) { done(Variant) failed(Fault) fault }
request variant.of[script.Item](script.Item) take [0] { done(Variant) failed(Fault) fault }
request value.copy[String](String) borrow [0] { done(String) }
request value.drop[Array[Variant]](Array[Variant]) take [0] yields releases { done() }
request value.drop[Array[S]](Array[S]) take [0] yields releases { done() }
request value.drop[Variant](Variant) take [0] yields releases { done() }"
def append := bareRows ++ "
contract array.append_array[X, S](Ctx, Type[X], Type[S], &Array[X], &Array[S]) -> () delta 0 { ok fault stop }
inst array.append_array[int, Variant](Ctx, Type[int], Type[Variant], &Array[int], &Array[Variant]) -> ()"
/-- An `Array[Variant]` with one item, which is what the program makes of a bare `Array`. -/
def bareOf (type item : String) : String :=
  let_ "b" (ask "array.new[Variant]" "op[type Variant]() @go#func_1")
    ++ do_ (ask "array.push[Variant]" s!"b, {ask s!"variant.of[{type}]" item}")
def appended (type item : String) := shows append (ints "a" [1] ++ bareOf type item
  ++ do_ (call "array.append_array[int, Variant]" "op[type Variant]() @go#func_1, a, b") ++ print "Array[int]" "a")
-- §3.5.2.2a §6.1.2.2e: each item of a bare array is looked at, and one that is no `int` is an error.
#guard gives (appended "String" (ask "value.copy[String]" "\"x\"")) [failed "ElementType"]
#guard gives (appended "int" "4") ["[1, 4]"]

/-- `Array(a).append(v)` for an `Array[int]`: `array.admit` looks at the item before it goes in. -/
def admitted (item : String) := shows (bareRows ++ "
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request container.bare[Array[int]](Array[int]) take [0] { done(Array[Variant]) failed(Fault) fault }
request array.admit[Variant](Array[Variant], Variant) take [1] borrow [0] { done(Variant) failed(Fault) fault }")
  (ints "a" [1] ++ let_ "b" (ask "container.bare[Array[int]]" (ask "value.copy[Array[int]]" "a"))
    ++ do_ (ask "array.push[Variant]" s!"b, {ask "array.admit[Variant]" s!"b, {item}"}") ++ print "Array[int]" "a")
-- §6.1.2.2e, ch6/encode.pet:182.
#guard gives (admitted (ask "variant.of[String]" (ask "value.copy[String]" "\"x\""))) [failed "ElementType"]
#guard gives (admitted (ask "variant.of[int]" "3")) ["[1, 3]"]

/-- `Dictionary(d)[key] = value` for each pair, and `print(d)`, for a `Dictionary[String, float]`. -/
def rawSet (pairs : List (String × String)) := shows (bareRows ++ "
request text.name(String) borrow [0] { done(StringName) }
request variant.of[StringName](StringName) take [0] { done(Variant) failed(Fault) fault }
request dict.new[String, float](Type[String], Type[float]) { done(Dictionary[String, float]) }
request value.copy[Dictionary[String, float]](Dictionary[String, float]) borrow [0] { done(Dictionary[String, float]) }
request container.bare[Dictionary[String, float]](Dictionary[String, float]) take [0] { done(Dictionary) failed(Fault) fault }
request dict.raw.set(Dictionary, Variant, Variant) take [1, 2] borrow [0] yields { done() failed(Fault) fault }
request value.text[Dictionary[String, float]](Dictionary[String, float]) borrow [0] yields { done(String) failed(Fault) fault }
request value.drop[StringName](StringName) take [0] yields releases { done() }
request value.drop[Dictionary](Dictionary) take [0] yields releases { done() }
request value.drop[Dictionary[String, float]](Dictionary[String, float]) take [0] yields releases { done() }")
  (let_ "d" (ask "dict.new[String, float]" "op[type String]() @go#func_1, op[type float]() @go#func_1")
    ++ let_ "b" (ask "container.bare[Dictionary[String, float]]" (ask "value.copy[Dictionary[String, float]]" "d"))
    ++ String.join (pairs.map fun (k, x) => do_ (ask "dict.raw.set" s!"b, {k}, {x}")) ++ print "Dictionary[String, float]" "d")
def aText (s : String) := ask "variant.of[String]" (ask "value.copy[String]" s!"\"{s}\"")
-- §6.1.2.2e, ch6/received.pet:164.
#guard gives (rawSet [(aText "a", ask "variant.of[int]" "1"), (ask "variant.of[StringName]" (ask "text.name" "\"b\""), ask "variant.of[int]" "2")])
  ["{ \"a\": 1.0, \"b\": 2.0 }"]
#guard gives (rawSet [(aText "a", ask "variant.of[int]" "1"), (aText "b", aText "text")]) [failed "ElementType"]

/-- `Array(a).append(item)` for a new `Array[type]`. -/
def admittedTo (type item : String) := shows (bareRows ++ s!"
request variant.of[Array[int]](Array[int]) take [0] \{ done(Variant) failed(Fault) fault }
request array.new[{type}](Type[{type}]) \{ done(Array[{type}]) }
request container.bare[Array[{type}]](Array[{type}]) take [0] \{ done(Array[Variant]) failed(Fault) fault }
request array.admit[Variant](Array[Variant], Variant) take [1] borrow [0] \{ done(Variant) failed(Fault) fault }")
  (let_ "b" (ask s!"container.bare[Array[{type}]]" (ask s!"array.new[{type}]" s!"op[type {type}]() @go#func_1"))
    ++ do_ (ask "array.push[Variant]" s!"b, {ask "array.admit[Variant]" s!"b, {item}"}"))
-- §6.1.2.2e speaks of objects, containers and `T?` as well, and nothing here states them: such a run ends without an answer. An
-- object among numbers is certain to be wrong.
def anItem := ask "variant.of[script.Item]" (ask "object.new[script.Item]" "op[type script.Item]() @go#func_1")
#guard [("script.Item", anItem), ("script.Item?", anItem), ("Array[int]", ask "variant.of[Array[int]]" (ask "array.new[int]" "op[type int]() @go#func_1"))].all
  fun (t, x) => stops (admittedTo t x) "§6.1.2: receiving this type"
#guard gives (admittedTo "float" anItem) ["made 0: script.Item", failed "ElementType", "gone 0"]

def dictRows := "
storage dict.writable[int, int](Dictionary[int, int]): bool ro shared
request dict.new[int, int](Type[int], Type[int]) { done(Dictionary[int, int]) }
request value.text[Dictionary[int, int]](Dictionary[int, int]) borrow [0] yields { done(String) failed(Fault) fault }
request value.drop[Dictionary[int, int]](Dictionary[int, int]) take [0] yields releases { done() }
request value.drop[Dictionary[K, V]](Dictionary[K, V]) take [0] yields releases { done() }
contract dict.set[K, V](Ctx, Type[K], Type[V], &Dictionary[K, V], K, V) -> () delta 0 { ok fault stop }
inst dict.set[int, int](Ctx, Type[int], Type[int], &Dictionary[int, int], int, int) -> ()"
def set (k v : Int) := do_ (call "dict.set[int, int]" s!"op[type int]() @go#func_1, d, {k}, {v}")
-- §4.5.1a: a new key comes last, and one that is there keeps its place.
#guard gives (shows dictRows (let_ "d" (ask "dict.new[int, int]" "op[type int]() @go#func_1, op[type int]() @go#func_1")
    ++ set 1 1 ++ set 2 2 ++ set 1 3 ++ print "Dictionary[int, int]" "d")) ["{ 1: 3, 2: 2 }"]

/-! ## Requests and primitives -/

open CoreK (Value)

def power (f : String) := let_ "x" s!"op[{f}](0x4004000000000000, 0x4000000000000000) @go#func_1" ++ print "float" "x"
-- §4.4.1a: 2.5 ** 2.0.
#guard gives (shows "prim powFloat(float, float) -> float" (power "powFloat")) ["6.25"]
-- A primitive that nobody computes ends the run, instead of giving some value.
#guard stops (shows "prim snapFloat(float, float) -> float" (power "snapFloat")) "primitive snapFloat"

def defaults := "
type script.A.S = (a: int, b: Array[int])
request value.default[int](Type[int]) yields { done(int) failed(Fault) fault }
request value.default[Array[int]](Type[Array[int]]) yields { done(Array[int]) failed(Fault) fault }
request value.default[script.A.S](Type[script.A.S]) yields { done(script.A.S) failed(Fault) fault }
request value.text[script.A.S](script.A.S) borrow [0] yields { done(String) failed(Fault) fault }
request value.drop[script.A.S](script.A.S) take [0] yields releases { done() }
contract script.A.S.default.a(Ctx) -> (int) delta 1 { ok fault stop }
contract script.A.S.default.b(Ctx) -> (Array[int]) delta 1 { ok fault stop }
impl script.A.S: default.a = script.A.S.default.a
impl script.A.S: default.b = script.A.S.default.b"
def fields (a : String) := s!"script.A.S.default.a(ctx: Ctx) -> (int) \{ {a} }

script.A.S.default.b(ctx: Ctx) -> (Array[int]) \{ seq({ask "rt.print" "\"b\""}, return({ask "array.new[int]" "op[type int]() @go#func_1"})) }
"
def byDefault (type : String) := let_ "x" (ask s!"value.default[{type}]" s!"op[type {type}]() @go#func_1") ++ print type "x"
-- §2.2.3a2 §2.2.3a6
#guard gives (shows defaults (byDefault "int" ++ byDefault "Array[int]") (fields "return(0)")) ["0", "[]"]
-- §2.2.3a7 §5.1.2.1: the first values of a struct's fields, in their order. No other one runs behind an error.
#guard gives (shows defaults (byDefault "script.A.S") (fields s!"seq({ask "rt.print" "\"a\""}, return(7))")) ["a", "b", "S(a = 7, b = [])"]
def frozen := "request array.freeze[int](Array[int]) borrow [0] { done() }"
def writes := let_ "z" (ask "array.new[int]" "op[type int]() @go#func_1") ++ do_ (ask "array.freeze[int]" "z") ++ do_ (ask "array.push[int]" "z, 1")
#guard gives (shows (frozen ++ defaults) (byDefault "script.A.S") (fields (writes ++ "return(1)"))) [failed "ReadOnly"]

def holding := "request object.hold[script.Item](Unowned[script.Item]) yields { done(script.Item) failed(Fault) fault }"
/-- An item that is made in a block of its own, and what goes out of the block. -/
def held (out : String) := let_ "h" ("scope s_9 { " ++ let_ "i" (ask "object.new[script.Item]" "op[type script.Item]() @go#func_1")
  ++ let_ "u" "op[view Unowned[script.Item]](i) @go#func_1" ++ out ++ " }") ++ say "behind"
-- §4.3.1.3: `self` as a value holds the object. Another object that goes out does not hold it.
#guard gives (shows holding (held (ask "object.hold[script.Item]" "u"))) ["made 0: script.Item", "behind", "gone 0"]
#guard gives (shows holding (held (ask "object.new[script.Item]" "op[type script.Item]() @go#func_1")))
  ["made 0: script.Item", "made 1: script.Item", "gone 0", "behind", "gone 1"]

def rawRows := bareRows ++ "
request dict.new[Variant, Variant](Type[Variant], Type[Variant]) { done(Dictionary[Variant, Variant]) }
request dict.freeze[Variant, Variant](Dictionary[Variant, Variant]) borrow [0] { done() }
request container.bare[Dictionary[Variant, Variant]](Dictionary[Variant, Variant]) take [0] { done(Dictionary) failed(Fault) fault }
request dict.raw.get(Dictionary, Variant) borrow [0, 1] yields { done(Variant?) failed(Fault) fault }
request dict.raw.set(Dictionary, Variant, Variant) take [1, 2] borrow [0] yields { done() failed(Fault) fault }
request dict.raw.has(Dictionary, Variant) borrow [0, 1] yields { done(bool) failed(Fault) fault }
request dict.raw.erase(Dictionary, Variant) borrow [0, 1] yields { done(bool) failed(Fault) fault }
request value.text[Dictionary](Dictionary) borrow [0] yields { done(String) failed(Fault) fault }
request value.text[Variant?](Variant?) borrow [0] yields { done(String) failed(Fault) fault }
request value.drop[Dictionary](Dictionary) take [0] yields releases { done() }
request value.drop[Dictionary[Variant, Variant]](Dictionary[Variant, Variant]) take [0] yields releases { done() }
request value.drop[Variant?](Variant?) take [0] yields releases { done() }"
def key (n : Int) := ask "variant.of[int]" s!"{n}"
def raw (freeze : Bool) (body : String) := shows rawRows
  (let_ "e" (ask "dict.new[Variant, Variant]" "op[type Variant]() @go#func_1, op[type Variant]() @go#func_1")
    ++ (if freeze then do_ (ask "dict.freeze[Variant, Variant]" "e") else "") ++ let_ "d" (ask "container.bare[Dictionary[Variant, Variant]]" "e") ++ body)
def put (k v : Int) := do_ (ask "dict.raw.set" s!"d, {key k}, {key v}")
-- §4.4.4.1b §4.5.1a: a bare dictionary is written, read, asked and emptied as the other ones.
#guard gives (raw false (put 1 5 ++ put 2 6 ++ put 1 7 ++ print "Dictionary" "d" ++ print "Variant?" (ask "dict.raw.get" s!"d, {key 1}")
    ++ print "Variant?" (ask "dict.raw.get" s!"d, {key 3}") ++ print "bool" (ask "dict.raw.erase" s!"d, {key 1}")
    ++ print "bool" (ask "dict.raw.erase" s!"d, {key 1}") ++ print "bool" (ask "dict.raw.has" s!"d, {key 2}") ++ print "Dictionary" "d"))
  ["{ 1: 7, 2: 6 }", "Some(7)", "None", "true", "false", "true", "{ 2: 6 }"]
-- §4.4.4.2c
#guard gives (raw true (put 1 5)) [failed "ReadOnly"]
-- §4.3.1.2b: the dictionary alone holds what was put into it, and lets it go when another value comes.
def itemIn := do_ (ask "dict.raw.set" s!"d, {key 1}, {ask "variant.of[script.Item]" (ask "object.new[script.Item]" "op[type script.Item]() @go#func_1")}")
#guard gives (raw false (itemIn ++ say "in" ++ put 1 5 ++ say "out")) ["made 0: script.Item", "in", "gone 0", "out"]

-- §3.5.2.2d: the engine's methods on packed arrays, with what Godot 4.8-stable gives.
def onPacked (name : String) (args : List Value) (xs : List Int := [1, 2, 3, 2]) (t := Types.Builtin.packedInt32Array) : String :=
  match Host.packedMethod {} t name (xs.map fun i => .int (.ofInt i)).toArray args with
  | .ok (.becomes ys) => "becomes " ++ toString (ys.toList.map fun | .int i => i | _ => 0)
  | .ok (.copy ys) => toString (ys.toList.map fun | .int i => i | _ => 0)
  | .ok (.value (.int i)) => toString i
  | .ok (.value (.bool b)) => toString b
  | _ => "?"
#guard [onPacked "has" [.int 2], onPacked "has" [.int 4294967298], onPacked "has" [.int 9], onPacked "count" [.int 2]] == ["true", "true", "false", "2"]
#guard ([0, 2, -1, -9, 9].map fun (i : Int64) => onPacked "find" [.int 2, .int i]) == ["1", "3", "3", "-1", "-1"]
#guard ([-1, 2, -2, 9].map fun (i : Int64) => onPacked "rfind" [.int 2, .int i]) == ["3", "1", "1", "-1"]
#guard ([(1, 3), (-2, 2147483647), (0, -1), (9, 12), (-9, 2), (3, 1)].map fun ((i, j) : Int64 × Int64) => onPacked "slice" [.int i, .int j])
  == ["[2, 3]", "[3, 2]", "[1, 2, 3]", "[]", "[1, 2]", "[]"]
#guard ([(2, true), (2, false), (3, true), (9, true), (0, true)].map fun ((x, b) : Int64 × Bool) =>
  onPacked "bsearch" [.int x, .bool b] [1, 2, 2, 4]) == ["1", "3", "3", "4", "0"]
#guard onPacked "sort" [] == "becomes [1, 2, 2, 3]" && onPacked "reverse" [] [1, 2, 2, 3] == "becomes [3, 2, 2, 1]"
-- A method that is not here ends the run.
#guard onPacked "insert" [.int 0, .int 0] == "?"
-- §4.5.1d: a packed array of its own.
def copies := "
request PackedInt32Array.duplicate(PackedInt32Array) borrow [0] { done(PackedInt32Array) }
request packed.new[PackedInt32Array]() { done(PackedInt32Array) }
request packed.push[PackedInt32Array](PackedInt32Array, int) borrow [0] { done(bool) }
request value.text[PackedInt32Array](PackedInt32Array) borrow [0] yields { done(String) failed(Fault) fault }
request value.drop[PackedInt32Array](PackedInt32Array) take [0] yields releases { done() }"
def pushTo (x : String) := let_ s!"ok_{x}" (ask "packed.push[PackedInt32Array]" s!"{x}, 1")
#guard gives (shows copies (let_ "p" (ask "packed.new[PackedInt32Array]" "") ++ pushTo "p" ++ let_ "q" (ask "PackedInt32Array.duplicate" "p")
    ++ pushTo "q" ++ print "PackedInt32Array" "p" ++ print "PackedInt32Array" "q")) ["[1]", "[1, 1]"]

/-! ## The engine's `==`

As docs/engine-facts.md has it. What it leaves open Godot 4.8-stable (`6b1d992`) was asked, and gave what stands here. -/

section

/-- Whether the engine takes the containers `a` and `b` as equal, in a world with these containers. -/
def engine (boxes : List Box) (a b : Nat) : Bool :=
  Host.engineEqual { boxes := boxes.toArray } 1000 false 0 (.handle a) (.handle b)
def array (xs : List Value) (packed : Types.Builtin := .bareArray) : Box := { items := .array xs.toArray, ty := .builtin packed }
def dict (es : List (Value × Value)) : Box := { ty := .builtin .bareDict, items := .dict es.toArray }
def str (s : String) : Value := .text .string s
def nam (s : String) : Value := .text .name s
def fl (x : Float) : Value := .float x.toBits
def nan : Value := fl (0.0 / 0.0)

#guard engine [array [str "a"], array [str "a"]] 0 1 && !engine [array [str "a"], array [nam "a"]] 0 1
#guard !engine [array [.int 1], array [fl 1]] 0 1 && engine [array [fl 0], array [fl (-0.0)]] 0 1
-- NaN is equal to nothing, but an array is equal to itself, and packed arrays inside of others have it equal.
#guard !engine [array [nan], array [nan]] 0 1 && engine [array [nan]] 0 0
#guard engine [array [nan] .packedFloat32Array, array [nan] .packedFloat32Array, array [.handle 0], array [.handle 1]] 2 3
#guard !engine [array [nan] .packedFloat32Array, array [nan] .packedFloat32Array] 0 1
#guard !engine [array [.int 1] .packedInt32Array, array [.int 1] .packedInt64Array, array [.handle 0], array [.handle 1]] 2 3
-- Keys are found as in a search, in any order; values are compared as items.
#guard engine [dict [(str "a", .int 1), (.int 2, .int 2)], dict [(.int 2, .int 2), (nam "a", .int 1)]] 0 1
#guard !engine [dict [(.int 1, str "a")], dict [(.int 1, nam "a")]] 0 1 && !engine [dict [(.int 1, .int 1)], dict [(fl 1, .int 1)]] 0 1
#guard engine [dict [(nan, .int 1)], dict [(nan, .int 1)]] 0 1 && !engine [dict [(.int 1, nan)], dict [(.int 1, nan)]] 0 1
#guard !engine [array [nan], array [nan], dict [(.handle 0, .int 1)], dict [(.handle 1, .int 1)]] 2 3
/-- `n` containers in one another around 1, and as many around 2. -/
def nests (n : Nat) (box : Value → Box) : Bool :=
  engine ((List.range n).flatMap fun i =>
    [box (if i == 0 then .int 1 else .handle (2 * i - 2)), box (if i == 0 then .int 2 else .handle (2 * i - 1))]) (2 * n - 2) (2 * n - 1)
-- From 52 in one another on, the engine looks no further.
#guard !nests 51 (array [·]) && nests 52 (array [·])
#guard !nests 51 (fun v => dict [(.int 1, v)]) && nests 52 (fun v => dict [(.int 1, v)])

end

open Meaning.Refused (source mirror func ty nm two) in
/-- `var a: Array = ["a"]`, `var b: Array = [&"a"]` and `print(a == b)`, with Core-E that asks for the row `eq`. -/
def bareEq (eq : String) : Handed :=
  let array (e : Trial.B Syntax.Expr) : Trial.B Syntax.Expr := do return .array (← Trial.node) [← e]
  let s := source [func "go" [] (ty "void") [
    return .var (← Trial.node) (Refused.ident "a") (some (← ty "Array")) false (some (← array (Trial.quoted "a"))),
    return .var (← Trial.node) (Refused.ident "b") (some (← ty "Array")) false
      (some (← array do return .literal (← Trial.node) (.stringName "a"))),
    Refused.print (two .equal (nm "a") (nm "b"))]]
  let bare : Types.Ty := .builtin .bareArray
  let p := mirror { value := fun s l => .read (.local l (if s == "a" then 0 else 1) (Refused.id s)) bare
                    binary := fun _ _ _ => (bare, .builtin .bool)
                    type := fun | "Array" => (.builtin .bareArray, bare) | _ => (.void, .void) } [s]
  -- The items become `Variant`s, and the literal an `Array`, which `mirror` does not do.
  let item : Into → Into
    | .mk (.lit l (.stringName s) _) _ _ => .mk (.lit l (.stringName s) (.builtin .stringName)) .toVariant .variant
    | .mk e _ _ => .mk e .toVariant .variant
  let body : Stmt → Stmt
    | .var l x n t ty (some (.mk (.array al es _) k _)) => .var l x n t ty (some (.mk (.array al (es.map item) bare) k bare))
    | s => s
  let made (x type : String) (e : String) := let_ (x ++ "0") (ask "array.new[Variant]" "op[type Variant]() @go#func_1")
    ++ do_ (ask "array.push[Variant]" s!"{x}0, {ask s!"variant.of[{type}]" e}") ++ let_ x s!"op[view Array]({x}0) @go#func_1"
  let core := bareRows ++ "
request text.name(String) borrow [0] { done(StringName) }
request variant.of[StringName](StringName) take [0] { done(Variant) failed(Fault) fault }
request value.drop[StringName](StringName) take [0] yields releases { done() }
request value.drop[Array](Array) take [0] yields releases { done() }
request object.deliver[script.A](script.A) take [0] yields { done(script.A) failed(Fault) fault }
request object.new[script.A](Type[script.A]) yields { made(script.A) failed(Fault) fault }
contract script.A.class.new(Ctx) -> (script.A) delta 0 { ok fault stop }
request " ++ eq ++ "(Array, Array) borrow [0, 1] { done(bool) }"
  { name := "e"
    program := { p with files := p.files.map fun f => { f with classes := f.classes.map fun c =>
      { c with key := "script.A", funcs := c.funcs.map fun f => { f with body := f.body.map body } } } }
    files := [HandedFile.make "e.pet" s [] (.text (text core (made "a" "String" (ask "value.copy[String]" "\"a\"")
      ++ made "b" "StringName" (ask "text.name" "\"a\"") ++ print "bool" (ask eq "a, b")) Counted.new))] }
def eqCase := "#> 4.4.2a: two bare arrays\n#> call go()\n#>   true\n"
-- §4.4.2 takes `["a"] == [&"a"]` as true, and so do the tree and `value.eq`. The engine's own `==` does not, and that shows.
#guard (Counted.count (bareEq "value.eq[Array]") eqCase).good
#guard let t := Counted.count (bareEq "Array.eq.Array") eqCase
  t.cases.same == 1 && t.core.differs == 1

/-! ## An `Item` -/

def itemRows := "
storage member.script.Item.name(script.Item): String shared empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.default[String](Type[String]) yields { done(String) failed(Fault) fault }
request value.copy[String](String) borrow [0] { done(String) }
request object.deliver[script.A](script.A) take [0] yields { done(script.A) failed(Fault) fault }
request object.new[script.A](Type[script.A]) yields { made(script.A) failed(Fault) fault }
contract script.A.class.new(Ctx) -> (script.A) delta 0 { ok fault stop }
contract script.Item.class.new(Ctx, String) -> (script.Item) delta 1 { ok fault stop }"
def itemNew := "script.Item.class.new(ctx: Ctx, n: String) -> (script.Item) {
    let (o) = op[ask object.new[script.Item]](op[type script.Item]() @ℓ) @ℓ in
    let (d) = op[ask value.default[String]](op[type String]() @ℓ) @ℓ in
    let (unset) = op[swapIn member.script.Item.name](o, d) @ℓ in
    let (old) = op[swapIn member.script.Item.name](o, n) @ℓ in
    return(o)
}
"
def newItem := let_ "i" (s!"op[direct script.Item.class.new](ctx, {ask "value.copy[String]" "\"a\""}) @go#func_1")
/-- `Item.new("a")` and `print("end")`, with the Core-E `body`. -/
def itemProgram (body : String) : Handed :=
  let h := Counted.drops [Counted.f [Refused.act (Counted.item "a"), Counted.say "end"] "go"]
  { h with
    program := { h.program with files := h.program.files.zipIdx.map fun (f, i) =>
      if i == 0 then { f with classes := f.classes.map ({ · with key := "script.A" }) } else f }
    files := h.files.zipIdx.map fun (f, i) => { f with core := .text (if i == 0 then text itemRows body (itemNew ++ Counted.new) else "") } }
def itemCase := "#> 4.3.1.1b: an item\n#> call go()\n#>   drop a\n#>   end\n"
-- §4.3.1.1b: the item goes at the end of its statement, on both sides and by the case.
#guard let t := Counted.count (itemProgram (do_ ("scope s_8 { " ++ newItem ++ "values() }") ++ say "end")) itemCase
  t.good && t.marked.same == 1 && t.core.same == 1
-- One that goes at the end of the function instead is seen.
#guard (Counted.count (itemProgram (newItem ++ say "end")) itemCase).core.differs == 1

/-! ## Orders that the text leaves open -/

/-- Whether a Core-E that shows `core` agrees with a tree that shows `tree`. -/
def agree (tree core : List Obs) : Bool := Compare.agrees true { log := tree.toArray } { log := core.toArray }
def two : Obs := .anyOrder [[.gone 0], [.gone 1]]
def fin : Obs := .line "end"
-- §4.3.1.4: either item first, and nothing else.
#guard agree [two, fin] [.gone 0, .gone 1, fin] && agree [two, fin] [.gone 1, .gone 0, fin] && agree [two, fin] [two, fin]
#guard agree [two, fin] [.anyOrder [[.gone 1], [.gone 0]], fin]
#guard [[.gone 0, fin, .gone 1], [fin, .gone 0, .gone 1], [.gone 0, fin], [.gone 0, .gone 0, .gone 1, fin], [.gone 0, .gone 1], []].all
  (!agree [two, fin] ·)
-- What the text puts in an order stays in it, also where the Core-E leaves it open.
#guard !agree [.gone 0] [two] && !agree [.gone 0, .gone 1] [two] && !agree [.gone 0, .gone 1] [.gone 1, .gone 0]
-- An item with items of its own goes as a whole, and they in any order.
def three : Obs := .anyOrder [[two], [.gone 2]]
#guard [[.gone 0, .gone 1, .gone 2], [.gone 2, .gone 1, .gone 0], [.gone 2, two], [three]].all (agree [three] ·)
#guard [[.gone 0, .gone 2, .gone 1], [.anyOrder [[.gone 0], [.gone 1], [.gone 2]]]].all (!agree [three] ·)

/-- `[Item.new("a"), Item.new("b")]` and `print("end")`, with the Core-E `body`. -/
def twoItems (body : String) : Handed :=
  let source := [Refused.source [Counted.f [Refused.act (do return .array (← Trial.node) [← Counted.item "a", ← Counted.item "b"]), Counted.say "end"] "go"],
    Refused.source Counted.itemFile]
  let p := Refused.mirror { Counted.claims [] with item := Counted.itemTy } source
  { name := "o"
    program := { p with files := p.files.zipIdx.map fun (f, i) =>
      if i == 0 then { f with classes := f.classes.map ({ · with key := "script.A" }) } else f }
    files := source.zipIdx.map fun (s, i) => HandedFile.make (if i == 0 then "t.pet" else "lib/item.pet") s []
      (.text (if i == 0 then text itemRows body (itemNew ++ Counted.new) else "")) (if i == 0 then none else some Cases.itemDrop) }
def itemAs (x : String) := let_ x (s!"op[direct script.Item.class.new](ctx, {ask "value.copy[String]" "\"a\""}) @go#func_1")
-- A Core-E without the array lets the items go one by one, the last one first.
#guard Compare.Handed.compare (twoItems (do_ ("scope s_7 { " ++ itemAs "i" ++ itemAs "j" ++ "values() }") ++ say "end")) [.call "go" []] matches .same
#guard Compare.Handed.compare (twoItems (itemAs "i" ++ do_ ("scope s_7 { " ++ itemAs "j" ++ "values() }") ++ say "end")) [.call "go" []]
  matches .differs "seen" ..

/-! ## Constants -/

def constRows := "
storage static.script.A.D(): Array[int] shared empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) }
request array.freeze[int](Array[int]) borrow [0] { done() }
request rt.ensure_class[script.A](Ctx, Type[script.A]) yields { ready() failed(Fault) fault }
request object.deliver[script.A](script.A) take [0] yields { done(script.A) failed(Fault) fault }
request object.new[script.A](Type[script.A]) yields { made(script.A) failed(Fault) fault }
contract script.A.class.new(Ctx) -> (script.A) delta 0 { ok fault stop }
contract script.A.class.static(Ctx) -> () ctx sync final { ok fault }"
def ensure := do_ "op[ask rt.ensure_class[script.A]](ctx, op[type script.A]() @go#func_1) @go#func_1"
def readD := let_ "r" "op[load static.script.A.D]() @go#func_1" ++ let_ "t" (ask "value.copy[Array[int]]" "r") ++ print "Array[int]" "t"
def fills (items : List Int) := "script.A.class.static(ctx: Ctx) -> () {\n seq(scope s_0 {\n" ++ ints "a" items
  ++ do_ (ask "array.freeze[int]" "a") ++ let_ "old" "op[swapIn static.script.A.D](a) @D#init_1" ++ "values() }, return())\n}\n"

open Meaning.Refused (source mirror const func ty nm) in
/-- `const D := [1, 2]` and `func go(): print(D)`, with Core-E that puts `items` into the slot of `D` as the class is loaded. -/
def withConst (items : List Int) (body := ensure ++ readD) : Handed :=
  let s := source [const "D" (do return .array (← Trial.node) [← Trial.number 1, ← Trial.number 2]),
    func "go" [] (ty "void") [Refused.print (nm "D")]]
  let p := mirror { value := fun s l => .const l .bare ⟨⟨0, 0⟩, Refused.id s⟩ (.array (.builtin .int)) } [s]
  { name := "c"
    program := { p with files := p.files.map fun f => { f with classes := f.classes.map ({ · with key := "script.A" }) } }
    files := [HandedFile.make "c.pet" s [] (.text (text constRows body (fills items ++ Counted.new)))] }
def constant (h : Handed) : Cases.Total := Counted.count h "#> 3.6.3.1: a constant\n#> call go()\n#>   [1, 2]\n"
-- §3.6.3.1: the Core-E keeps the constant in a slot of the class, which nobody can see.
#guard (constant (withConst [1, 2])).good && (constant (withConst [1, 2])).core.same == 1
-- Another value in the slot is seen where it is printed, and also where it is not.
#guard (constant (withConst [1, 3])).core.differs == 1
#guard Compare.Handed.compare (withConst [1, 3] (ensure ++ say "[1, 2]")) [.call "go" []] matches .differs "left" ..
#guard Compare.Handed.compare (withConst [1, 2] (ensure ++ say "[1, 2]")) [.call "go" []] matches .same
-- One that is read before it is filled is empty, and does not come from the tree.
#guard Compare.Handed.compare (withConst [1, 2] readD) [.call "go" []] matches .differs "seen" ..

end Meaning.Hosted
