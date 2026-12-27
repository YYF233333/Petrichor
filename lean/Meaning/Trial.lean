/-
The form tried out on two small sources: trees and Core-E written by hand, run over the same
world. The right Core-E shows what the tree shows. Three wrong ones, which `checkE` accepts,
do not. The verifier takes the tree, and refuses five that differ from it in one choice.
-/
import CoreE.Lower
import Meaning.Compare
import Meaning.Run
import Meaning.Verify

namespace Meaning.Trial
open Types (Ty)

def names : List String := ["go", "right", "index", "xs", "ys", "append", "take", "item", "demo", "print", "Item", "new",
  "int", "Array", "void", "class_name", "Object", "RefCounted", "Resource", "PackedScene", "Node"]
def id (s : String) : Types.NameId := .ofNat (names.idxOf s)
def text (n : Types.NameId) : String := names[n.toNat]?.getD "?"

def cls : Types.DeclId := ⟨0, 0⟩
def item : Types.DeclId := ⟨0, 1⟩
def int : Ty := .builtin .int
def string : Ty := .builtin .string
def ints : Ty := .array int
def itemTy : Ty := .cls (.script item) []

def n (i : UInt32) : At := .node i
def as_ (e : Expr) : Into := .mk e .same e.ty
def lit (i : UInt32) (v : Int64) : Expr := .lit (n i) (.int v) int
def str (i : UInt32) (s : String) : Expr := .lit (n i) (.string s) string
def var (i : UInt32) (x : Local) (s : String) (t : Ty) : Expr := .read (.local (n i) x (id s)) t
def call (link name : UInt32) (f : String) (args : List Expr) (t : Ty) : Expr :=
  .call (n link) (.static (n name) .bare ⟨cls, id f⟩) (args.map as_) t
def print (stmt link name : UInt32) (args : List Expr) : Stmt := .expr (n stmt) (.print (n link) ⟨n name, id "print"⟩ args)

/-- A type of one name: the type is node `i` and its name the next one. -/
def named (i : UInt32) (s : String) (means : TypeName) (args : List Written := []) : Written :=
  .path (n i) (.mk (n (i + 1)) (id s) args means) [] 0
def intAt (i : UInt32) : Written := named i "int" (.builtin .int)
def intsAt (i : UInt32) : Written := named i "Array" (.builtin .bareArray) [intAt (i + 2)]
def voidAt (i : UInt32) : Written := named i "void" .void

/-
static func right(ys: Array[int]) -> int:
	print("right")
	ys.append(5)
	return 10

static func index() -> int:
	print("index")
	return -1

static func go() -> void:
	var xs: Array[int] = [1, 2]
	xs[index()] += right(xs)
	print(xs)

class Item: pass

static func take(item: Item) -> int: return 1

static func demo() -> void: print("got ", take(Item.new()))
-/

def go : List Stmt := [
  .var (n 1) 0 (id "xs") (some (intsAt 2)) ints (some (as_ (.array (n 6) [as_ (lit 7 1), as_ (lit 8 2)] ints))),
  .update (n 9) .add (.mk (.item (n 12) (var 11 0 "xs" ints) (as_ (call 15 14 "index" [] int))) int [])
    .same int (as_ (call 18 17 "right" [var 19 0 "xs" ints] int)) int .same,
  print 20 23 22 [var 24 0 "xs" ints]]

/-- The numbers of the functions and of their bodies are those that the parser gives this file. -/
def program (i : Int64) (body : List Stmt := go) : Program where
  names := names.zipIdx.map fun (s, i) => (.ofNat i, s)
  files := [{ classes := [
    { loc := n 0, name := none, id := cls, key := "script.A", base := .engine (id "RefCounted")
      funcs := [
        { head := { loc := n 1, name := id "right" }, piece := "right", static := true, ret := int, type := some (intAt 8)
          params := [{ loc := n 3, name := id "ys", type := some (intsAt 4), ty := ints }]
          root := 10, body := [
            print 1 4 3 [str 5 "right"],
            .expr (n 6) (.method (n 10) (var 8 0 "ys" ints) ⟨n 9, id "append"⟩ [as_ (lit 11 5)] .void),
            .ret (n 12) (some (as_ (lit 13 10)))] },
        { head := { loc := n 24, name := id "index" }, piece := "index", static := true, ret := int, params := []
          type := some (intAt 26)
          root := 28, body := [print 1 4 3 [str 5 "index"],
            .ret (n 6) (some (as_ (.unary (n 7) .negate (as_ (lit 8 (-i))) int)))] },
        { head := { loc := n 37, name := id "go" }, piece := "go", static := true, ret := .void, params := []
          type := some (voidAt 39), root := 41, body },
        { head := { loc := n 69, name := id "take" }, piece := "take", static := true, ret := int
          params := [{ loc := n 71, name := id "item", type := some (named 72 "Item" (.cls (.script item))), ty := itemTy }]
          type := some (intAt 74), root := 76, body := [.ret (n 1) (some (as_ (lit 2 1)))] },
        { head := { loc := n 79, name := id "demo" }, piece := "demo", static := true, ret := .void, params := []
          type := some (voidAt 81), root := 83, body := [print 1 4 3 [str 5 "got ",
            call 8 7 "take" [.new (n 12) [⟨n 10, id "Item"⟩] ⟨n 11, id "new"⟩ (.script item) [] [] itemTy] int]] }] },
    { loc := n 66, name := some (id "Item"), outer := some cls, id := item, key := "script.A.Item"
      base := .engine (id "RefCounted") }] }]

/-! ## The parser's tree of the file

Each node takes the next number before its parts are made, as the parser counts. -/

abbrev B := StateM UInt32

def node : B Syntax.Loc := modifyGet fun i => (⟨i, 0, 0, false⟩, i + 1)
def ident (s : String) : Option Syntax.Ident := some ⟨id s, 0⟩

def type (s : String) (args : List (B Syntax.TypeExpr) := []) : B Syntax.TypeExpr := do
  let (loc, part) := (← node, ← node)
  return .path (.mk loc (.mk part (id s) (← args.mapM fun a => a)) [] none) 0

def number (v : Int64) : B Syntax.Expr := return .literal (← node) (.int v)
def quoted (s : String) : B Syntax.Expr := return .literal (← node) (.string s)
def name (s : String) : B Syntax.Expr := return .name (← node) (id s)
def callArgs (args : List (B Syntax.Expr)) : B Syntax.Link := do
  return .call (← node) ((← args.mapM fun a => a).map .value)
def member (s : String) : B Syntax.Link := return .member (← node) (ident s)
def chain (first : B Syntax.Expr) (links : List (B Syntax.Link)) : B Syntax.Expr := do
  return .postfix (← node) (← first) (← links.mapM fun l => l)
def callOf (f : String) (args : List (B Syntax.Expr)) : B Syntax.Expr := chain (name f) [callArgs args]
def run (e : B Syntax.Expr) : B Syntax.Stmt := return .expr (← node) (← e)
def give (e : B Syntax.Expr) : B Syntax.Stmt := return .return_ (← node) (some (← e))
def function (f : String) (params : List (String × B Syntax.TypeExpr)) (ret : B Syntax.TypeExpr)
    (body : List (B Syntax.Stmt)) (pub := false) (static := true) : B Syntax.Item := do
  let (loc, list) := (← node, ← node)
  let params ← params.mapM fun (x, t) => return Syntax.Param.mk (← node) false (ident x) (some (← t)) false false none
  let ret ← ret
  return .func loc none pub static false (ident f) none (.present list params) (some ret)
    (some (.present (← node) (← body.mapM fun s => s)))

def intArray : B Syntax.TypeExpr := type "Array" [type "int"]

def goSource (xs : B Syntax.TypeExpr := intArray) (second : Int64 := 2) : List (B Syntax.Stmt) := [
  return .var (← node) (ident "xs") (some (← xs)) false (some (.array (← node) [← number 1, ← number second])),
  return .assign (← node) .plusEqual
    (← chain (name "xs") [return .subscript (← node) (← callOf "index" [])]) (← callOf "right" [name "xs"]),
  run (callOf "print" [name "xs"])]

def items (i : Int64) (body := goSource) : List (B Syntax.Item) := [
  function "right" [("ys", intArray)] (type "int") [run (callOf "print" [quoted "right"]),
    run (chain (name "ys") [member "append", callArgs [number 5]]), give (number 10)],
  function "index" [] (type "int") [run (callOf "print" [quoted "index"]), give do
    return .unary (← node) .negate (← number (-i))],
  function "go" [] (type "void") body,
  return .class_ (← node) none false (ident "Item") none none none (.block (← node) [.pass (← node)]),
  function "take" [("item", type "Item")] (type "int") [give (number 1)],
  function "demo" [] (type "void") [run (callOf "print" [quoted "got ",
    callOf "take" [chain (name "Item") [member "new", callArgs []]]])]]

def source (items : List (B Syntax.Item)) (spells : Types.NameId → String := text) : Source where
  root := ((do return .file (← node) (← items.mapM fun i => i) : B Syntax.Root).run 0).1
  text := spells

/-! ## Runs -/


/-- The rows that the programs need, as src/ops/library.e has them but for one: `checkE` refuses
to load `array.size` where the row names no error for an empty slot, and library.e names none. -/
def rows : String := "
type Task[R] = class
type Object = class
type RefCounted = class extends Object
type script.A.Item = class extends RefCounted bound
prim indexFrom(int, int) -> int
storage array.size[int](Array[int]): int ro shared empty ElementType
storage array.writable[int](Array[int]): bool ro shared
storage array.at[int](Array[int], int): int shared pre inRange(#1, @array.size[int](#0)) else IndexOutOfRange write pre @array.writable[int](#0) else ReadOnly empty ElementType
storage rt.depth(): int ro
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.IndexOutOfRange(Site) fails IndexOutOfRange { failed(Fault) fault }
request rt.fail.ReadOnly(Site) fails ReadOnly { failed(Fault) fault }
request rt.fail.ElementType(Site) fails ElementType { failed(Fault) fault }
request array.new[int](Type[int]) { done(Array[int]) }
request array.push[int](Array[int], int) borrow [0] pre @array.writable[int](#0) else ReadOnly { done() }
request value.copy[Array[int]](Array[int]) borrow [0] { done(Array[int]) failed(Fault) fault }
request value.copy[script.A.Item](script.A.Item) borrow [0] { done(script.A.Item) failed(Fault) fault }
request value.drop[Array[int]](Array[int]) take [0] yields releases { done() }
request value.drop[script.A.Item](script.A.Item) take [0] yields releases { done() }
request value.drop[String](String) take [0] yields releases { done() }
request value.text[Array[int]](Array[int]) borrow [0] yields { done(String) failed(Fault) fault }
request value.text[int](int) yields { done(String) failed(Fault) fault }
request text.concat(String, String) borrow [0, 1] { done(String) }
request object.new[script.A.Item](Type[script.A.Item]) yields { made(script.A.Item) failed(Fault) fault }
request rt.print(String) borrow [0] yields { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.A.func.right(Ctx, Array[int]) -> (int) delta 1 { ok fault stop }
contract script.A.func.index(Ctx) -> (int) delta 1 { ok fault stop }
contract script.A.func.go(Ctx) -> () delta 1 { ok fault stop }
contract script.A.func.take(Ctx, script.A.Item) -> (int) delta 1 { ok fault stop }
contract script.A.func.demo(Ctx) -> () delta 1 { ok fault stop }
"

/-- `update` is the middle statement of `go`, and `given` the argument of `take`. -/
def coreText (i : Int64) (update «given» : String) : String := rows ++ s!"
script.A.func.right(ctx: Ctx, ys: Array[int]) -> (int) \{
    seq(op[ask rt.print](\"right\") @right#func_4,
    seq(op[ask array.push[int]](ys, 5) @right#func_10, return(10)))
}

script.A.func.index(ctx: Ctx) -> (int) \{
    seq(op[ask rt.print](\"index\") @index#func_4, return({i}))
}

script.A.func.go(ctx: Ctx) -> () \{
    let (xs) = op[ask array.new[int]](op[type int]() @go#func_6) @go#func_6 in
    seq(op[ask array.push[int]](xs, 1) @go#func_6,
    seq(op[ask array.push[int]](xs, 2) @go#func_6,
    seq(scope s_1 \{ {update} },
    scope s_2 \{ op[ask rt.print](op[ask value.text[Array[int]]](xs) @go#func_23) @go#func_23 })))
}

script.A.func.take(ctx: Ctx, item: script.A.Item) -> (int) \{ return(1) }

script.A.func.demo(ctx: Ctx) -> () \{
    scope s_0 \{
        let (t) = op[ask object.new[script.A.Item]](op[type script.A.Item]() @demo#func_11) @demo#func_11 in
        let (got) = op[direct script.A.func.take](ctx, {given}) @demo#func_8 in
        op[ask rt.print](op[ask text.concat](\"got \", op[ask value.text[int]](got) @demo#func_4) @demo#func_4) @demo#func_4
    }
}
"

def core (i : Int64) (update «given» : String) : Except String CoreE.EProgram := CoreE.parse (coreText i update given)

def right := "let (r) = op[direct script.A.func.right](ctx, op[ask value.copy[Array[int]]](xs) @go#func_19) @go#func_18 in "
def index := "let (i) = op[direct script.A.func.index](ctx) @go#func_15 in "
def size := "let (n) = op[load array.size[int]](xs) @go#func_12 in "
def write := "let (j) = op[indexFrom](i, n) @go#func_12 in
  let (old) = op[swapIn array.at[int]](xs, j, op[addInt](op[load array.at[int]](xs, j) @go#func_12, r) @go#func_9) @go#func_9 in
  values()"
def copied := "op[ask value.copy[script.A.Item]](t) @demo#func_8"

/-- The whole comparison (`Meaning.Compare`), of two calls in one world. -/
def compares (i : Int64) (update : String) : Compare.Answer :=
  Compare.compare (program i) [coreText i update copied] [.call "go" [], .call "demo" []]

/-- Nothing is held any more. -/
def free (w : World) : Bool := w.boxes.all (·.holds == 0) && !w.objects.any (·.alive)

/-- What the tree and the Core-E show for one call of a function that leaves nothing behind. -/
def shows (i : Int64) (update «given» f : String) : Except String (List String × List String) := do
  let p ← core i update given
  CoreE.checkE p
  let tree ← ((program i).run (program i).start none [.call f []]).mapError reprStr
  let run ← Host.call p s!"script.A.func.{f}" [] {}
  unless free tree && free run do throw "something is still held"
  return (Obs.showsAll tree.log.toList, Obs.showsAll run.log.toList)

/-- Both show `lines`. -/
def both (r : Except String (List String × List String)) (lines : List String) : Bool :=
  match r with
  | .ok (a, b) => a == lines && b == lines
  | _ => false

/-- The tree shows `lines`, and the Core-E, which `checkE` accepts, shows `others`. -/
def caught (r : Except String (List String × List String)) (lines others : List String) : Bool :=
  match r with
  | .ok (a, b) => a == lines && b == others && a != b
  | _ => false

-- §4.3.2.1, §4.3.2.2c, §4.3.2.2d: the right side, the index, and only then which place -1 is.
#guard both (shows (-1) (right ++ index ++ size ++ write) copied "go") ["right", "index", "[1, 2, 15]"]
#guard caught (shows (-1) (index ++ right ++ size ++ write) copied "go")
  ["right", "index", "[1, 2, 15]"] ["index", "right", "[1, 2, 15]"]
#guard caught (shows (-1) (size ++ right ++ index ++ write) copied "go")
  ["right", "index", "[1, 2, 15]"] ["right", "index", "[1, 12, 5]"]

-- §4.1.3.1a: an error has its place in both.
def outside := "! IndexOutOfRange at CoreK.Loc.code \"go\" (some (CoreK.Role.func)) (CoreK.Spot.node 12)"
#guard both (shows 7 (right ++ index ++ size ++ write) copied "go") ["right", "index", outside]

-- §4.3.1.1b: an argument is held to the end of the statement.
#guard both (shows 0 (right ++ index ++ size ++ write) copied "demo") ["made 0: script.A.Item", "got 1", "gone 0"]
#guard caught (shows 0 (right ++ index ++ size ++ write) "t" "demo")
  ["made 0: script.A.Item", "got 1", "gone 0"] ["made 0: script.A.Item", "gone 0", "got 1"]

#guard compares (-1) (right ++ index ++ size ++ write) matches .same
#guard compares 7 (right ++ index ++ size ++ write) matches .same
#guard compares (-1) (index ++ right ++ size ++ write) matches .differs "seen" 0 ..
-- The error of the write stands at the operator, and not at the link.
#guard compares 7 (right ++ index ++ size ++ write.replace "xs, j) @go#func_12, r)" "xs, j) @go#func_9, r)") matches .places 0 ..
-- One more hold, which the scope lets go of, is nothing that a user could see.
#guard compares (-1) ("let (more) = op[ask value.copy[Array[int]]](xs) @go#func_19 in " ++ right ++ index ++ size ++ write)
  matches .same

/-! ## The verifier -/

/-- The rules that a tree breaks, each with the node of the source. -/
def breaks (p : Program) (s : Source) : List (String × UInt32) :=
  (p.report [s]).breaches.map fun b => (b.rule, b.node)

def ours : Source := source (items (-1))

#guard ((program (-1)).report [ours]).accepted
#guard ((program (-1)).report [ours]).items == 6 && ((program (-1)).report [ours]).compared == 6

/-- `go` with another first or second statement. -/
def goWith (first second : Option Stmt) : Program :=
  program (-1) (match go with
    | a :: b :: rest => first.getD a :: second.getD b :: rest
    | _ => [])

def float : Ty := .builtin .float
def place (x : Local) : Place := .mk (.item (n 12) (var 11 x "xs" ints) (as_ (call 15 14 "index" [] int))) int []
def rightCall : Expr := call 18 17 "right" [var 19 0 "xs" ints] int

-- The tree changes. The body of `go` begins at node 41.
-- The right side goes to `float`, as if the element were one.
#guard breaks (goWith none (some (.update (n 9) .add (place 0) .widen float (.mk rightCall .widen float) float .same))) ours
  == [("3.5.5.3", 50)]
-- The items of the literal are `float`s, while the type that is written says `int`.
#guard breaks (goWith (some (.var (n 1) 0 (id "xs") (some (intsAt 2)) ints
    (some (as_ (.array (n 6) [.mk (lit 7 1) .widen float, .mk (lit 8 2) .widen float] (.array float)))))) none) ours
  == [("3.2.2a", 47)]
-- A name of a type means another type than it says.
#guard breaks (goWith (some (.var (n 1) 0 (id "xs") (some (named 2 "Array" (.builtin .bareArray) [named 4 "int" (.builtin .bool)]))
    ints (some (as_ (.array (n 6) [as_ (lit 7 1), as_ (lit 8 2)] ints))))) none) ours == [("2.3.3c", 46), ("1.4.1.4", 43)]
-- `xs[index()] = xs[index()] + right(xs)`: the index is there twice.
#guard breaks (goWith none (some (.assign (n 9) (place 0)
    (as_ (.binary (n 9) .add (as_ (.read (.item (n 12) (var 11 0 "xs" ints) (as_ (call 15 14 "index" [] int))) int)) (as_ rightCall) int))))) ours
  == [("1.4.2", 50)]

-- The source changes, and the tree stays.
def ofGo (body : List (B Syntax.Stmt)) : Source := source (items (-1) body)
def itemsWith (i : Nat) (item : B Syntax.Item) : Source := source ((items (-1)).set i item)
def right_ (param : String) (ret : String) (pub static : Bool) : Source :=
  itemsWith 0 (function param [("ys", intArray)] (type ret) [run (callOf "print" [quoted "right"]),
    run (chain (name "ys") [member "append", callArgs [number 5]]), give (number 10)] pub static)

-- Another type is written, and another item stands in the literal.
#guard breaks (program (-1)) (ofGo (goSource (type "Array" [type "Item"]))) == [("1.4.1.4", 46)]
#guard breaks (program (-1)) (ofGo (goSource intArray 3)) == [("1.4.2", 49)]
-- The name, the result, `pub` and `static` of a function.
#guard breaks (program (-1)) (right_ "right" "int" false true) == []
#guard breaks (program (-1)) (right_ "take" "int" false true) == [("1.4.1", 1)]
#guard breaks (program (-1)) (right_ "right" "Item" false true) == [("1.4.1.4", 9)]
#guard breaks (program (-1)) (right_ "right" "int" true true) == [("1.4.1", 1)]
#guard breaks (program (-1)) (right_ "right" "int" false false) == [("1.4.1", 1)]
-- The same numbers with another spelling: every `right` is called `left`.
#guard (breaks (program (-1)) (source (items (-1)) fun n => if n == id "right" then "left" else text n)).map (·.2) == [1, 58]
-- A function that the source lacks, and an item that the tree leaves out without a reason.
#guard breaks (program (-1)) (source ((items (-1)).take 5)) == [("1.4.1", 0)]
def hides : Program := { program (-1) with files := (program (-1)).files.map fun f => { f with
  classes := f.classes.map fun c => { c with funcs := c.funcs.filter (·.head.name != id "take") }
  outside := [⟨n 69, cls, "too hard"⟩] } }
#guard breaks hides ours == [("left out", 69)]
#guard (hides.report [ours]).outside.map (·.node) == [69, 90]

end Meaning.Trial
