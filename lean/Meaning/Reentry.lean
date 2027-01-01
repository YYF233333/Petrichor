/-
What the outside does in the middle of a statement: while it is told of a line, of a property, of an object that was made or is
gone. Each time it changes the thing that the statement is at work with, and what has to come of that is worked out from the
clause beside it.

Beside each rule stands the same by hand with one mistake, which these courses have to show.
-/
import Meaning.Waits

namespace Meaning.Reentry
open CoreK (Value)
open Types (Ty ClassRef DeclId)
open Meaning.Trial (n as_ lit cls int ints)
open Meaning.Waits

/-! ## The program -/

def node : Ty := .cls (.engine (id "Node")) []
def gradient : Ty := .cls (.engine (id "Gradient")) []
def floats : Ty := .builtin .packedFloat32Array
def refs : Ty := .array (.cls (.engine (id "RefCounted")) [])
def class_ (i : UInt32) : DeclId := ⟨0, i⟩
def typeOf (i : UInt32) : Ty := .cls (.script (class_ i)) []
def itemT : Ty := typeOf 1
def unitT : Ty := typeOf 5

def rc : ClassRef := .engine (id "RefCounted")
/-- An inner class. -/
def inner (i : UInt32) (name : String) (base : ClassRef) (vars : List Var := []) (funcs : List Func := []) : Class :=
  { loc := n 0, name := some (id name), outer := some cls, id := class_ i, key := s!"script.A.{name}", base, vars, funcs }
def field (name : String) (ty : Ty) (init : Option Into := none) : Var :=
  { head := { loc := n 0, name := id name }, piece := name, type := none, ty, init := init.map ((0, ·)) }
def method (f : String) (params : List (String × Ty)) (body : List Stmt) (ret : Ty := .void) : Func :=
  { func f params body ret with static := false }

def new (i : UInt32) (c : UInt32) (name : String) (args : List Expr := []) : Expr :=
  .new (n i) [⟨n (i + 1), id name⟩] ⟨n (i + 2), id "new"⟩ (.script (class_ c)) (args.map as_) [] (typeOf c)
def callOf (i : UInt32) (f : String) (args : List Expr) (ty : Ty := .void) : Expr :=
  .call (n i) (.static (n (i + 1)) .bare ⟨cls, id f⟩) (args.map as_) ty
def says (i : UInt32) (s : String) : Stmt := print i [.lit (n (i + 5)) (.string s) (.builtin .string)]
def do_ (e : Expr) : Stmt := .expr (n 0) e
def onSelf (c : UInt32) (i : UInt32) (x : String) (ty : Ty) : Expr := .read (.member (n i) (.self (n (i + 1)) (typeOf c)) ⟨class_ c, id x⟩) ty
def said (i : UInt32) : Expr := callOf i "said" [] int
/-- `u.hit(said())`: the call is node 1, `.hit` node 2. -/
def hits : Expr := .call (n 1) (.method (n 2) (var 3 0 "u" unitT) ⟨class_ 5, id "hit"⟩) [as_ (said 4)] int

/-
static func said() -> int:
	print("s")
	return 0
static func line(xs: Array[int]) -> void: print(xs, said())
static func ranked(xs: Array[int], node: Node) -> void: xs[node.process_priority] += 3
static func coloured(g: Gradient, colours: PackedFloat32Array) -> void: g.offsets = colours
static func held(xs: Array[int]) -> void: Holder.new(xs)
static func swapped(items: Array[Item]) -> void: items[0] = Item.new()
static func emptied(items: Array[Item]) -> void: items.clear()
static func dies() -> void: Sub.new()
static func kept() -> void: Dying.new()
static func hits(u: Unit) -> void: print(u.hit(said()))
static func sets(node: Node) -> void: node.process_priority = said()
static func lost(u: Unit) -> void: print(u.loses())
static func again(units: Array[Unit]) -> void: print(units[said()].hp)
static func deep() -> void: print("d")
static async func rests() -> void: await a()
static func grown(items: Array[Struct]) -> void: items.resize(1)
static func opens() -> void:
	Last.any = Last.new()
	Last.any = 1
static func empties() -> void:
	Last.rows = [Last.new()]
	Last.rows = []
static func lifts() -> void:
	Last.one = Last.new()
	Last.one = None
static func gives() -> void:
	Last.keeper.any = Last.new()
	Last.keeper.any = 2

class Item
class Holder:
	func _init(xs: Array[int]) -> void: print(xs)
class Base:
	func _notification(what: int) -> void: print("base ", what)
class Sub extends Base:
	func _notification(what: int) -> void: print("sub ", what)
class Unit extends Node:
	var hp: int = 5
	var kept: Item = Item.new()
	func hit(i: int) -> int: return self.hp
	func loses() -> int:
		print("s")
		return self.hp
class Elite extends Unit
class Dying:
	var keeper: Array[RefCounted]
	func _notification(what: int) -> void:
		print("dies")
		self.keeper.append(self)
static func copies(gs: Array[Gradient]) -> void: print(gs.duplicate_deep())
static func fails(nodes: Array[Node]) -> void: Broken.new(nodes)
static func failsToo(nodes: Array[RefCounted]) -> void: BrokenToo.new(nodes)
static func keyed(table: Dictionary[Gradient, int]) -> void: print(table.duplicate_deep(2))
class Last:
	static var any: Variant
	static var rows: Array
	static var one: Last?
	static var keeper: Keeper = Keeper.new()
	func _notification(what: int) -> void: print(Last.any, Last.rows, Last.one, Last.keeper.any)
class Keeper:
	var any: Variant
class Broken extends Node:
	var kept: Item = Item.new()
	func _init(nodes: Array[Node]) -> void:
		nodes.append(self)
		print("s")
		print(1 / 0)
class BrokenToo: as `Broken`, and it extends RefCounted
struct Struct:
	var first: int = said()
-/

def lastT : Ty := typeOf 10
def keeperT : Ty := typeOf 11
def bareArray : Ty := .builtin .bareArray
def slotOfLast (x : String) : Slot := .static (n 1) .bare ⟨class_ 10, id x⟩
def ofLast (x : String) (ty : Ty) : Expr := .read (slotOfLast x) ty
def ofKeeper : Slot := .member (n 2) (ofLast "keeper" keeperT) ⟨class_ 11, id "any"⟩
/-- The slot gets an object with a destructor, and then `v`. -/
def twice (s : Slot) (ty : Ty) (first v : Expr) : List Stmt :=
  [first, v].map fun e => .assign (n 0) (.mk s ty []) (.mk e .same ty)
/-- A class whose `_init` puts the object into an array and fails then. -/
def broken (i : UInt32) (name : String) (base : Types.NameId) : Class :=
  let ty : Ty := .cls (.engine base) []
  inner i name (.engine base) [field "kept" itemT (some (as_ (new 0 1 "Item")))] [
    method "_init" [("nodes", .array ty)] [
      do_ (.method (n 1) (var 2 0 "nodes" (.array ty)) ⟨n 3, id "append"⟩ [.mk (.self (n 4) (typeOf i)) .upcast ty] .void),
      says 0 "s", print 0 [.binary (n 7) .divide (as_ (lit 8 1)) (as_ (lit 9 0)) int]]]
def q : Program where
  names := p.names
  files := [{
    classes := [
      { loc := n 0, name := none, id := cls, key := "script.A", base := rc
        funcs := [
          func "said" [] [says 0 "s", .ret (n 6) (some (as_ (lit 7 0)))] int,
          func "line" [("xs", ints)] [print 0 [var 3 0 "xs" ints, said 4]],
          func "ranked" [("xs", ints), ("node", node)] [.update (n 1) .add
            (.mk (.item (n 2) (var 3 0 "xs" ints) (as_ (.read (.prop (n 4) (var 5 1 "node" node) (id "process_priority")) int))) int [])
            .same int (as_ (lit 6 3)) int .same],
          func "coloured" [("g", gradient), ("colours", floats)] [.assign (n 1)
            (.mk (.prop (n 2) (var 3 0 "g" gradient) (id "offsets")) floats []) (as_ (var 4 1 "colours" floats))],
          func "held" [("xs", ints)] [do_ (new 1 2 "Holder" [var 4 0 "xs" ints])],
          func "swapped" [("items", .array itemT)] [.assign (n 1)
            (.mk (.item (n 2) (var 3 0 "items" (.array itemT)) (as_ (lit 4 0))) itemT []) (as_ (new 5 1 "Item"))],
          func "emptied" [("items", .array itemT)] [do_ (.method (n 1) (var 2 0 "items" (.array itemT)) ⟨n 3, id "clear"⟩ [] .void)],
          func "dies" [] [do_ (new 1 4 "Sub")],
          func "kept" [] [do_ (new 1 7 "Dying")],
          func "hits" [("u", unitT)] [print 20 [hits]],
          func "sets" [("node", node)] [.assign (n 1) (.mk (.prop (n 2) (var 3 0 "node" node) (id "process_priority")) int []) (as_ (said 4))],
          func "lost" [("u", unitT)] [print 20 [.call (n 1) (.method (n 2) (var 3 0 "u" unitT) ⟨class_ 5, id "loses"⟩) [] int]],
          func "again" [("units", .array unitT)] [print 20 [.read (.member (n 1)
            (.read (.item (n 2) (var 3 0 "units" (.array unitT)) (as_ (said 4))) unitT) ⟨class_ 5, id "hp"⟩) int]],
          func "deep" [] [says 0 "d"],
          func "rests" [] [do_ (wait 1 "a")],
          func "a" [] [] int,
          func "grown" [("items", .array (.struct_ (class_ 9) []))]
            [do_ (.method (n 1) (var 2 0 "items" (.array (.struct_ (class_ 9) []))) ⟨n 3, id "resize"⟩ [as_ (lit 4 1)] int)],
          func "opens" [] (twice (slotOfLast "any") .variant (new 5 10 "Last") (lit 8 1)),
          func "empties" [] (twice (slotOfLast "rows") bareArray (.array (n 4) [.mk (new 5 10 "Last") .same .variant] bareArray) (.array (n 8) [] bareArray)),
          func "lifts" [] (twice (slotOfLast "one") (.option lastT) (new 5 10 "Last") (.lit (n 8) .none (.option lastT))),
          func "gives" [] (twice ofKeeper .variant (new 5 10 "Last") (lit 8 2)),
          func "copies" [("gs", .array gradient)] [print 0 [.method (n 1) (var 2 0 "gs" (.array gradient)) ⟨n 3, id "duplicate_deep"⟩ [] (.array gradient)]],
          func "fails" [("nodes", .array node)] [do_ (new 1 12 "Broken" [var 4 0 "nodes" (.array node)])],
          func "failsToo" [("nodes", refs)] [do_ (new 1 13 "BrokenToo" [var 4 0 "nodes" refs])],
          func "keyed" [("table", .dict gradient int)]
            [print 0 [.method (n 1) (var 2 0 "table" (.dict gradient int)) ⟨n 3, id "duplicate_deep"⟩ [as_ (lit 4 2)] (.dict gradient int)]]] },
      inner 1 "Item" rc,
      inner 2 "Holder" rc [] [method "_init" [("xs", ints)] [print 0 [var 3 0 "xs" ints]]],
      inner 3 "Base" rc [] [method "_notification" [("what", int)] [print 0 [.lit (n 3) (.string "base ") (.builtin .string), var 4 0 "what" int]]],
      inner 4 "Sub" (.script (class_ 3)) [] [method "_notification" [("what", int)]
        [print 0 [.lit (n 3) (.string "sub ") (.builtin .string), var 4 0 "what" int]]],
      inner 5 "Unit" (.engine (id "Node")) [field "hp" int (some (as_ (lit 0 5))), field "kept" itemT (some (as_ (new 0 1 "Item")))] [
        method "hit" [("i", int)] [.ret (n 0) (some (as_ (onSelf 5 1 "hp" int)))] int,
        method "loses" [] [says 0 "s", .ret (n 6) (some (as_ (onSelf 5 7 "hp" int)))] int],
      inner 6 "Elite" (.script (class_ 5)),
      inner 7 "Dying" rc [field "keeper" refs] [method "_notification" [("what", int)] [says 0 "dies",
        do_ (.method (n 10) (onSelf 7 11 "keeper" refs) ⟨n 13, id "append"⟩ [as_ (.self (n 14) (typeOf 7))] .void)]],
      { inner 10 "Last" rc [] [method "_notification" [("what", int)]
          [print 0 [ofLast "any" .variant, ofLast "rows" bareArray, ofLast "one" (.option lastT), .read ofKeeper .variant]]] with
        statics := [field "any" .variant, field "rows" bareArray, field "one" (.option lastT), field "keeper" keeperT (some (as_ (new 0 11 "Keeper")))] },
      inner 11 "Keeper" rc [field "any" .variant],
      broken 12 "Broken" (id "Node"), broken 13 "BrokenToo" (id "RefCounted")]
    structs := [{ head := { loc := n 0, name := id "Struct" }, id := class_ 9, key := "script.A.Struct", outer := cls
                  fields := [field "first" int (some (as_ (said 0)))] }] }]

/-! ## Worlds -/

/-- The outside holds these, which `f` makes one after the other. -/
def holding (f : List (World → World × Value)) : World :=
  let (w, vs) := f.foldl (fun (w, vs) f => let (w, v) := f w; (w, vs ++ [v])) (q.start, ([] : List Value))
  { vs.foldl World.hold w with theirs := vs }
def array (ty : Ty) (xs : List Value) (w : World) : World × Value := w.newBox (.array xs.toArray) ty
def object (cls : String) (counted : Bool) (props : List (String × Value) := []) (w : World) : World × Value :=
  let (w, v) := w.newObject cls counted []
  ({ w with objects := w.objects.modify (w.objects.size - 1) ({ · with props }) }, v)
/-- An object with a script, as the program itself makes it, whose `hp` is 6 since then. -/
def aUnit (w : World) : World × Value :=
  let (r, s) := q.alone (statement do
    let o ← (Env.mk q).create (.node 0) (q.classes[5]?.getD default) [] []
    onWorld (·.hold o)
    return o) { w with log := #[] }
  let v := match r with | .ok v => v | .error _ => .unit
  (((s.world.addTo (-1) v).setSlot 0 ("script.A.Unit", "hp") (.int 6)).1, v)
where
  default : Class := { loc := n 0, name := none, id := cls, key := "", base := rc }

def setting (w : World) : Setting := { program := q, form := q.form, world := w, pickFirst := true }
def numbers : Setting := setting (holding [array ints [.int 1]])
def h (i : Nat) : Value := .handle i
def o (i : Nat) (counted : Bool := false) : Value := (World.ref i counted).unbind
def writes (xs : List Value) (r : Reach) : Reach := { r with boxes := r.boxes.zipIdx.map fun (b, i) => if i == 0 then b.map ({ · with items := .array xs.toArray }) else b }

/-! ## A line -/

def line : List Act := [call "line" [h 0], .at_ "s" (.done (writes [.int 7]))]
-- §4.1.1.1b §4.1.2.2: `print(xs, said())`: the array is the one that it was, and shows what is in it when all is evaluated.
#guard numbers.gives line ["s", "[7]0", ". [7]"]
-- The outside acts at the second line: that is said already.
#guard numbers.gives [call "line" [h 0], .at_ "[1]0" (.done (writes [.int 7]))] ["s", "[1]0", ". [7]"]
-- An entry within the entry, whose end comes first.
#guard numbers.gives [call "line" [h 0], .at_ "s" (call "line" [h 0])] ["s", "s", "[1]0", ". [1]", "[1]0", ". [1]"]

/-! ## An error -/

def indexOut : List Act := [bump, answer 0 (.value (.int 0)) (becomes []), .at_ "IndexOutOfRange at bump:2" (.done (writes [v 8 8]))]
-- §4.1.3.1b: it is reported before anything is let go, and what the outside does then does not take it back.
#guard here.gives indexOut ["! axis() [[1, 2]]", "IndexOutOfRange at bump:2", ". fault [[8, 8]]"]

/-! ## A property -/

def ranked : Setting := setting (holding [array ints [.int 1], object "Node" false [("process_priority", .int 0)]])
def asLast (r : Reach) : Reach :=
  { writes [.int 1, .int 2] r with objects := r.objects.map (·.map ({ · with props := [("process_priority", .int (-1))] })) }
def rank : List Act := [call "ranked" [h 0, o 0], .at_ "get 0.process_priority" (.done asLast)]
-- §4.3.2.2a: the index is what the engine has when it answers, and the array is then the longer one.
#guard ranked.gives rank ["get 0.process_priority", ". [1, 5]"]

def coloured : Setting := setting (holding [array floats [.float 0], object "Gradient" true [("offsets", .handle 0)]])
def half : Value := .float (0.5 : Float).toBits
/-- `0.offsets` is a container of its own, the second one in reach. -/
def recoloured : List Act := [call "coloured" [o 0 true, h 0], .at_ "set 0.offsets [0.0]" (.done (writes [half]))]
def colour : Setting :=
  let (w, own) := coloured.world.newBox (.array #[half, half]) floats
  { coloured with world := { w.hold own with objects := w.objects.modify 0 ({ · with props := [("offsets", own)] }) } }
-- §4.3.2.3b: the engine has a copy, so what the outside writes into the array behind that is not in the property.
#guard colour.gives recoloured ["set 0.offsets [0.0]", ". [0.500000] - [0.000000]"]

/-! ## An object that is made -/

def made : List Act := [call "held" [h 0], .at_ "made 0: script.A.Holder" (.done (writes [.int 7]))]
-- §5.1.2.2a §5.1.2.2b2: the arguments, then the object, then `_init`.
#guard numbers.gives made ["made 0: script.A.Holder", "[7]", "gone 0", ". [7]"]

/-! ## A release -/

def items (n : Nat) : Setting :=
  setting (holding [fun w =>
    let (w, xs) := (List.range n).foldl (fun (w, xs) _ => let (w, v) := object "script.A.Item" true [] w; (w, xs ++ [v])) (w, [])
    array (.array itemT) xs w])
def swap : List Act := [call "swapped" [h 0], .at_ "gone 0" (.done (writes []))]
-- §4.3.1.2b: the new item is in its place when the old one goes, and what the outside makes of the array stays.
#guard (items 1).gives swap ["made 1: script.A.Item", "gone 0", "gone 1", ". []"]
#guard (items 1).gives [call "swapped" [h 0]] ["made 1: script.A.Item", "gone 0", ". [o1]"]
/-- With a third item, which the outside holds itself. -/
def three : Setting :=
  let (w, v) := object "script.A.Item" true [] (items 2).world
  setting { w.hold v with theirs := w.theirs ++ [v] }
def refill : Reach → Reach := writes [o 2 true]
def clear : List Act := [call "emptied" [h 0], .at_ "gone 0" (.done refill)]
-- §4.1.2.1 §4.3.1.4: `clear` takes out what was there. An item that the outside puts in while they go stays.
#guard three.gives clear ["gone 0", "gone 1", ". [o2]"]

/-! ## The code at the end of an object -/

def nothing_ : Setting := setting (holding [])
-- §4.2.2.2c §6.3.2.3, and Godot 4.8 for GDScript: the derived class first, with 1 and then with 3.
#guard nothing_.gives [call "dies"] ["made 0: script.A.Sub", "sub 1", "base 1", "sub 3", "base 3", "gone 0", "."]
-- §4.1.3.1d: another entry in the middle of it.
#guard nothing_.gives [call "dies", .at_ "base 1" (call "deep")]
  ["made 0: script.A.Sub", "sub 1", "base 1", "d", ".", "sub 3", "base 3", "gone 0", "."]
-- §4.2.2.2c, ch4/binding.pet, "an object that is being destroyed can read its members but not be held again": it can read its members and be held by nothing. Its error is that of this one call (§4.1.3.1d).
#guard nothing_.gives [call "kept"]
  ["made 0: script.A.Dying", "dies", "HoldRefused at _notification:10", "dies", "HoldRefused at _notification:10", "gone 0", "."]

/-! ## A slot that is read while its old value goes (§4.1.2.4a) -/

/-- What is seen of the calls: the destructor runs twice, and each time shows the four slots of `Last`. -/
def last (lines : List String) (end_ : String := ".") : List String :=
  ["made 0: script.A.Keeper", "made 1: script.A.Last"] ++ lines ++ ["gone 1", end_]
def slot := "? a slot"
def reads (v : Value) (change : Reach → Reach := fun r => r) : Act := .at_ slot (.says (.value v) change)
-- The text leaves open what the read gives: here the new value, or what an implementation has there for the time.
#guard nothing_.gives [call "opens"] (last [slot, "1[]None<null>", slot, "1[]None<null>"])
#guard nothing_.gives [call "opens", reads (.variant (.int 7)), reads (.variant .unit)] (last [slot, "7[]None<null>", slot, "<null>[]None<null>"])
#guard nothing_.gives [call "gives", reads (.variant (.int 7))] (last [slot, "<null>[]None7", slot, "<null>[]None2"])
/-- The outside makes an array for its answer, which is out of its reach behind that. -/
def another (ty : Ty) (xs : List Value) (r : Reach) : Reach := { r with boxes := r.boxes ++ [some { items := .array xs.toArray, ty }] }
#guard nothing_.gives [call "empties", reads (.handle 0) (another bareArray [.int 5])] (last [slot, "<null>[5]None<null>", slot, "<null>[]None<null>"] ". -")
-- The clause is about arrays, dictionaries and `Variant` alone: this read has its value.
#guard nothing_.gives [call "lifts"] (last ["<null>[]None<null>", "<null>[]None<null>"])

/-! ## An object whose `_init` fails (§5.1.2.2d3) -/

def empty : Setting := setting (holding [array (.array node) []])
def begun : List String := ["made 0: script.A.Broken", "made 1: script.A.Item", "s"]
def failed := "IntDivByZero at _init:7"
-- It is given to nobody, and nobody counts a node, so it goes at once, behind the report of the error. The one that `_init` has put into
-- an array is a reference to a freed object now.
#guard empty.gives [call "fails" [h 0]] (begun ++ [failed, "gone 0", "gone 1", ". fault [o0]"])
-- The outside frees it before the error. It does not go twice.
#guard empty.gives [call "fails" [h 0], .at_ "s" (.enter (.free (o 0)))] (begun ++ ["gone 0", "gone 1", ". [o0]", failed, ". fault [o0]"])
-- It frees it when it hears of the error.
#guard empty.gives [call "fails" [h 0], .at_ failed (.enter (.free (o 0)))] (begun ++ [failed, "gone 0", "gone 1", ". [o0]", ". fault [o0]"])
-- One that has lost its script meanwhile goes as well.
#guard empty.gives [call "fails" [h 0], .at_ "s" (.enter (.script (o 0) none))] (begun ++ ["gone 1", ". [o0]", failed, "gone 0", ". fault [o0]"])

-- One that counts its holds stays where `_init` has put it, and goes with the array.
def emptyToo : Setting := setting (holding [array refs []])
#guard emptyToo.gives [call "failsToo" [h 0]] ["made 0: script.A.BrokenToo", "made 1: script.A.Item", "s", failed, ". fault [o0]"]
#guard emptyToo.gives [call "failsToo" [h 0], .enter (.step none (.call "deep" [])) (writes [])]
  ["made 0: script.A.BrokenToo", "made 1: script.A.Item", "s", failed, ". fault [o0]", "gone 0", "gone 1", "d", ". []"]

/-! ## A deep copy with resources in it (§4.5.1d) -/

/-- An array with one gradient in it twice. -/
def gradients : Setting := setting (holding [fun w =>
  let (w, g) := object "Gradient" true [] w
  array (.array gradient) [g, g] w])
def makes (cls : String) (r : Reach) : Reach := { r with objects := r.objects ++ [some { cls, counted := true }] }
def copied := "? copy Gradient o0 by 1"
-- The engine says whether there is a new one, once for each resource. Both places of the copy have the same, and it goes with the copy.
#guard gradients.gives [call "copies" [h 0]] [copied, "[<Gradient#0>, <Gradient#0>]", ". [o0, o0]"]
#guard gradients.gives [call "copies" [h 0], .at_ copied (.says (.value (o 1 true)) (makes "Gradient"))]
  [copied, "[<Gradient#1>, <Gradient#1>]", "gone 1", ". [o0, o0]"]
-- §4.1.2.3: what is to be copied is fixed before the engine has control.
#guard gradients.gives [call "copies" [h 0], .at_ copied (.done (writes []))] [copied, "[<Gradient#0>, <Gradient#0>]", "gone 0", ". []"]
-- A key as well.
def gradientKey : Setting := setting (holding [fun w =>
  let (w, g) := object "Gradient" true [] w
  w.newBox (.dict #[(g, .int 7)]) (.dict gradient int)])
#guard gradientKey.gives [call "keyed" [h 0], .at_ "? copy Gradient o0 by 2" (.says (.value (o 1 true)) (makes "Gradient"))]
  ["? copy Gradient o0 by 2", "{ <Gradient#1>: 7 }", "gone 1", ". [o0, 7]"]

/-! ## An object that is freed, or gets another script -/

def unit : Setting := setting (holding [aUnit])
def free : Act := .enter (.free (o 0))
def script (c : Option UInt32) : Act := .enter (.script (o 0) (c.map class_))
#guard unit.gives [call "hits" [o 0]] ["s", "6", "."]
-- §4.2.2.2a §4.2.2.2b, ch4/binding.pet, "using a freed object is an error, of its script and of the engine": the receiver is there, and is asked for behind the arguments.
#guard unit.gives [call "hits" [o 0], .at_ "s" free] ["s", "gone 0", "gone 1", ".", "BindingTerminated at hits:2", ". fault"]
#guard unit.gives [call "hits" [o 0], .at_ "s" (script none)] ["s", "gone 1", ".", "BindingTerminated at hits:2", ". fault"]
-- The same class again is no other script, a derived one is (§4.2.2.2a, ch4/binding.pet, "setting the same script again keeps the script instance").
#guard unit.gives [call "hits" [o 0], .at_ "s" (script (some 5))] ["s", ".", "6", "."]
#guard unit.gives [call "hits" [o 0], .at_ "s" (script (some 6))]
  ["s", "gone 1", "made 2: script.A.Item", ".", "BindingTerminated at hits:2", ". fault"]
-- §4.2.2.2b, ch4/together.pet, "the right side frees the object that is written to": a property of the engine asks for the object alone.
#guard unit.gives [call "sets" [o 0], .at_ "s" free] ["s", "gone 0", "gone 1", ".", "ObjectFreed at sets:2", ". fault"]
#guard unit.gives [call "sets" [o 0], .at_ "s" (script none)] ["s", "gone 1", ".", "set 0.process_priority 0", "."]
-- §4.2.2.2a, ch4/binding.pet, "a method goes on when its object loses its script, but reads no member any more": a method goes on without its object, and reads no member any more.
#guard unit.gives [call "lost" [o 0], .at_ "s" free] ["s", "gone 0", "gone 1", ".", "BindingTerminated at loses:7", ". fault"]

def units : Setting :=
  let w := unit.world
  let (w, xs) := w.newBox (.array #[World.ref 0 false]) (.array unitT)
  setting { w.hold xs with theirs := w.theirs ++ [xs] }
-- §6.1.2.2d, ch6/shared.pet, "an array that the engine could share asks each object anew": it gives the object with the script that it has now.
#guard units.gives [call "again" [h 0], .at_ "s" (script (some 6))] ["s", "gone 1", "made 2: script.A.Item", ". [o0]", "5", ". [o0]"]
-- §6.1.2.2f: without a script it is no `Unit` any more, and the read of the item fails. What the outside had there before is no fault of it.
#guard units.gives [call "again" [h 0], .at_ "s" (script none)] ["s", "gone 1", ". [o0]", "ElementType at again:2", ". fault [o0]"]
-- §6.1.2.2g1 §6.1.2.2g2 §4.2.2.2b, ch6/freed.pet, "using it is the error"
#guard units.gives [call "again" [h 0], .at_ "s" free] ["s", "gone 0", "gone 1", ". [o0]", "BindingTerminated at again:1", ". fault [o0]"]

/-! ## How deep (§4.1.3.2a) -/

def at1023 (s : Setting) : Setting := { s with world := { s.world with depth := 1023 } }
-- An entry in the middle of the 1024th layer is one too many, and one behind it is not.
#guard (at1023 nothing_).gives [call "deep", call "deep"] ["d", ".", "d", "."]
#guard ((at1023 nothing_).shows [call "deep", .at_ "d" (call "deep")]).drop 2 == [". fault", "."]
-- A wait gives its layer back, and needs one when it goes on. Within the 1024th it has none, and that is an error of its own.
#guard ((at1023 nothing_).shows [call "rests", call "deep", .at_ "d" (wakes 0)]).drop 3 == [". fault", "."]
#guard (at1023 nothing_).gives [call "rests", call "deep", wakes 0] ["! a()", "d", ".", "."]
-- §4.1.3.2a: with room left, a wait can go on in the middle of another entry.
#guard nothing_.gives [call "rests", call "deep", .at_ "d" (wakes 0)] ["! a()", "d", ".", "."]

/-! ## What is not stated -/

def structs : Setting := setting (holding [array (.array (.struct_ (class_ 9) [])) []])
-- §4.1.2.4 leaves open what comes of `resize` where the array changes as the new items are made.
#guard structs.gives [call "grown" [h 0]] ["s", ". [?]"]
#guard structs.shows [call "grown" [h 0], .at_ "s" (.done (writes [.product [.int 1]]))]
  == ["s", "nothing is stated: §4.1.2.4: an array that changes while its new items are made"]

/-! ## What the outside may not do -/

def lawful (s : Setting) (acts : List Act) : Bool := s.legal (s.course acts)
#guard [
  -- An object that is counted, one that is gone, and one whose property the engine is just giving (§6.2.3b1, §6.2.3b2).
  (coloured, [.enter (.free (o 0 true))]), (unit, [free, free]),
  (ranked, [call "ranked" [h 0, o 0], .at_ "get 0.process_priority" free]),
  -- A script of another class of the engine, on an object that is gone, and one whose `_init` asks for something.
  (coloured, [.enter (.script (o 0 true) (some (class_ 5)))]), (unit, [free, script none]), (coloured, [.enter (.script (o 0 true) (some (class_ 2)))]),
  -- §4.1.3.2a: what was called last on the stack comes back first.
  (nothing_, [call "deep", .at_ "d" (call "deep"), .at_ "d" .oldest]),
  -- §5.1.2.2b2: an object of a class of the program is made by its `new` and not by writing.
  (nothing_, [.enter (.step none (.call "deep" [])) fun r => { r with objects := r.objects ++ [some { cls := "script.A.Item", counted := true }] }]),
  -- §4.1.2.4a: a value of another type or out of reach for a slot, and to do anything else before that answer.
  (nothing_, [call "opens", reads (.int 7)]), (nothing_, [call "opens", reads (.variant (.handle 5))]),
  (nothing_, [call "empties", reads (.handle 0) (another floats [.float 0])]),
  (nothing_, [call "opens", .at_ slot (call "deep")]), (numbers, [call "opens", .at_ slot (.done (writes [.int 7]))]),
  -- §4.5.1d: a copy of another class, and one that was there before.
  (gradients, [call "copies" [h 0], .at_ copied (.says (.value (o 1 true)) (makes "Resource"))]),
  (gradients, [call "copies" [h 0], .at_ copied (.says (.value (o 0 true)))]),
  -- To answer what nobody asked, and to say how it lets go.
  (nothing_, [call "deep", .at_ "d" (wakes 0)]), (numbers, [.enter (.release [h 0])]),
  -- The class of an object, and whether it is there, change by an entry and not by writing.
  (unit, [.enter (.step none (.call "deep" [])) fun r => { r with objects := r.objects.map (·.map ({ · with alive := false })) }]),
  (unit, [.enter (.step none (.call "deep" [])) fun r => { r with objects := r.objects.map (·.map ({ · with cls := "Node" })) }])].all
  fun (s, acts) => lawful s acts.dropLast && !lawful s acts

/-! ## Wrong rules -/

/-- `body` on the first arguments, as the function `f`. -/
def byHand (f : String) (body : List Value → M Unit) (s : Setting) : Setting :=
  { s with form := fun steps w e => match e with
      | .step _ (.call g args) =>
        if g == f then q.act steps (layer (.node 0) none (.code f (some .func)) none args (do statement (body args); return .unit))
          { world := w, frame := { place := fun _ => .none } }
        else q.form steps w e
      | _ => q.form steps w e }

def E : Env := ⟨q⟩
def sayS : M Unit := do let _ ← (said 4).eval E
def text (xs : Value) : M String := return (← world).shown .plain xs

/-- By hand, with the mistake or without, and the course that has to show it. -/
structure Slip where
  what : String
  of : String
  body : Bool → List Value → M Unit
  setting : Setting
  acts : List Act

def slips : List Slip := [
  { what := "a line: the text of an argument is made before the next one is evaluated", of := "line", setting := numbers, acts := line
    body := fun wrong args => do
      let early ← text (args.headD .unit)
      sayS
      let late ← text (args.headD .unit)
      say (.line ((if wrong then early else late) ++ "0")) },
  { what := "a property: its value is taken before the engine is asked for it", of := "ranked", setting := ranked, acts := rank
    body := fun
      | wrong, [xs, node] => do
        let early := ((← world).objects[0]?).bind (·.props.lookup "process_priority")
        let (_, late) ← E.fetch (n 4) int false (.prop node "process_priority")
        let .int i := if wrong then early.getD .unit else late | later "an index"
        let (root, old) ← E.fetch (n 2) int false (.item xs i)
        E.store (n 2) (← operate (n 1) .add int int old (.int 3)) root
      | _, _ => later "arguments" },
  { what := "a property: the engine gets the array itself", of := "coloured", setting := colour, acts := recoloured
    body := fun
      | wrong, [g, colours] => do
        if !wrong then E.store (n 2) colours (.prop g "offsets") else
        let old := ((← world).objects[0]?).bind (·.props.lookup "offsets")
        onWorld fun w => { w.hold colours with objects := w.objects.modify 0 ({ · with props := [("offsets", colours)] }) }
        say (.prop 0 "offsets" (some (← text colours)))
        release old.toList
      | _, _ => later "arguments" },
  { what := "an object: `_init` runs before the engine is asked for it", of := "held", setting := numbers, acts := made
    body := fun wrong args => do
      if wrong then say (.line (← text (args.headD .unit)))
      let _ ← keep (← make "script.A.Holder" true [] [])
      if !wrong then say (.line (← text (args.headD .unit))) },
  { what := "a release: the old item goes before the new one is in its place", of := "swapped", setting := items 1, acts := swap
    body := fun wrong args => do
      let xs := args.headD .unit
      let item ← keep (← make "script.A.Item" true [] [class_ 1])
      if !wrong then E.store (n 2) item (.item xs 0) else
      release ((((← world).array? xs).getD #[]).toList.take 1)
      onWorld fun w => (w.hold item).setArray xs #[item] },
  { what := "a release: the items of `clear` are taken out one by one", of := "emptied", setting := three, acts := clear
    body := fun wrong args => do
      let xs := args.headD .unit
      let all := ((← world).array? xs).getD #[]
      if !wrong then onWorld (·.setArray xs #[]); release all.toList else
      for _ in [0, 1] do
        let now := ((← world).array? xs).getD #[]
        onWorld (·.setArray xs (now.extract 1 now.size))
        release (now.toList.take 1) },
  { what := "a method: the script is asked for before the arguments alone", of := "hits", setting := unit, acts := [call "hits" [o 0], .at_ "s" free]
    body := fun wrong args => do
      let u := args.headD .unit
      let (c, f) ← E.dispatch (n 2) u ⟨class_ 5, id "hit"⟩
      sayS
      if !wrong then let _ ← E.dispatch (n 2) u ⟨class_ 5, id "hit"⟩
      let v ← handedOver (← E.enter (.func (n 1) c f (some u) [.int 0]))
      say (.line (← text v)) },
  { what := "a method: another script is taken for the old one", of := "hits", setting := unit, acts := [call "hits" [o 0], .at_ "s" (script (some 6))]
    body := fun wrong args => do
      let u := args.headD .unit
      sayS
      let now : Value := World.scriptRef 0 false (((← world).objects[0]?.map (·.binding)).getD 0)
      let u := if wrong then now else u
      let (c, f) ← E.dispatch (n 2) u ⟨class_ 5, id "hit"⟩
      let v ← handedOver (← E.enter (.func (n 1) c f (some u) [.int 0]))
      say (.line (← text v)) },
  { what := "a property: whether the object is there is asked before the right side", of := "sets", setting := unit
    acts := [call "sets" [o 0], .at_ "s" free]
    body := fun wrong args => do
      let u := args.headD .unit
      let _ ← there (n 2) u
      sayS
      if !wrong then E.store (n 2) (.int 0) (.prop u "process_priority") else
      say (.prop 0 "process_priority" (some "0")) }]

/-- Whether it shows anything else than the rule: by hand and right it does not, and with the mistake it does. -/
def Slip.shown (s : Slip) (wrong : Bool) : Bool :=
  ((byHand s.of (s.body wrong) s.setting).shows s.acts) != s.setting.shows s.acts
#guard slips.all fun s => !s.shown false
#guard slips.all fun s => s.shown true
end Meaning.Reentry
