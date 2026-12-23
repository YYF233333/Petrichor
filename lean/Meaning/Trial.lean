/-
The form tried out on two small sources: trees and Core-E written by hand, run over the same
world. The right Core-E shows what the tree shows. Three wrong ones, which `checkE` accepts,
do not. The verifier takes the tree, and refuses five that differ from it in one choice.
-/
import CoreE.Lower
import Meaning.Host
import Meaning.Run
import Meaning.Verify

namespace Meaning.Trial
open Types (Ty)

def names : List String := ["go", "right", "index", "xs", "ys", "append", "take", "item", "demo", "print", "Item", "new"]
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
  .var (n 1) 0 (id "xs") true ints (some (as_ (.array (n 6) [as_ (lit 7 1), as_ (lit 8 2)] ints))),
  .update (n 9) .add (.mk (.item (n 12) (var 11 0 "xs" ints) (as_ (call 15 14 "index" [] int))) int [])
    .same int (as_ (call 18 17 "right" [var 19 0 "xs" ints] int)) int .same,
  print 20 23 22 [var 24 0 "xs" ints]]

def file (i : Int64) : File where
  text
  classes := [
    { id := cls, key := "script.A", base := .engine 0
      funcs := [
        { piece := "right", name := id "right", static := true, params := [(id "ys", ints)], ret := int
          body := [
            print 1 4 3 [str 5 "right"],
            .expr (n 6) (.method (n 10) (var 8 0 "ys" ints) ⟨n 9, id "append"⟩ [as_ (lit 11 5)] .void),
            .ret (n 12) (some (as_ (lit 13 10)))] },
        { piece := "index", name := id "index", static := true, params := [], ret := int
          body := [print 1 4 3 [str 5 "index"], .ret (n 6) (some (as_ (lit 7 i)))] },
        { piece := "go", name := id "go", static := true, params := [], ret := .void
          body := go },
        { piece := "take", name := id "take", static := true, params := [(id "item", itemTy)], ret := int
          body := [.ret (n 1) (some (as_ (lit 2 1)))] },
        { piece := "demo", name := id "demo", static := true, params := [], ret := .void
          body := [print 1 4 3 [str 5 "got ",
            call 8 7 "take" [.new (n 12) [⟨n 10, id "Item"⟩] ⟨n 11, id "new"⟩ (.script item) [] [] itemTy] int]] }] },
    { id := item, key := "script.A.Item", base := .engine 1 }]

/-- The rows that the programs need, as src/ops/library.e has them but for one: `checkE` refuses
to load `array.size` where the row names no error for an empty slot, and library.e names none. -/
def rows : String := "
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
def core (i : Int64) (update given : String) : Except String CoreE.EProgram := CoreE.parse (rows ++ s!"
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
")

def right := "let (r) = op[direct script.A.func.right](ctx, op[ask value.copy[Array[int]]](xs) @go#func_19) @go#func_18 in "
def index := "let (i) = op[direct script.A.func.index](ctx) @go#func_15 in "
def size := "let (n) = op[load array.size[int]](xs) @go#func_12 in "
def write := "let (j) = op[indexFrom](i, n) @go#func_12 in
  let (old) = op[swapIn array.at[int]](xs, j, op[addInt](op[load array.at[int]](xs, j) @go#func_12, r) @go#func_9) @go#func_9 in
  values()"
def copied := "op[ask value.copy[script.A.Item]](t) @demo#func_8"

/-- Nothing is held any more. -/
def free (w : World) : Bool := w.boxes.all (·.holds == 0) && !w.objects.any (·.alive)

/-- What the tree and the Core-E show for one call of a function that leaves nothing behind. -/
def shows (i : Int64) (update given f : String) : Except String (List String × List String) := do
  let p ← core i update given
  CoreE.checkE p
  let tree ← ((file i).run {} [.call f []]).mapError reprStr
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

/-! ## The verifier -/

def l (i : UInt32) : Syntax.Loc := ⟨i, 0, 0, false⟩
def named (i : UInt32) (s : String) : Syntax.Expr := .name (l i) (id s)

/-- The parser's tree of the body of `go`. -/
def source : List Syntax.Stmt := [
  .var (l 1) (some ⟨id "xs", 0⟩) (some (.hole (l 2) .missing)) false
    (some (.array (l 6) [.literal (l 7) (.int 1), .literal (l 8) (.int 2)])),
  .assign (l 9) .plusEqual
    (.postfix (l 10) (named 11 "xs") [.subscript (l 12) (.postfix (l 13) (named 14 "index") [.call (l 15) []])])
    (.postfix (l 16) (named 17 "right") [.call (l 18) [.value (named 19 "xs")]]),
  .expr (l 20) (.postfix (l 21) (named 22 "print") [.call (l 23) [.value (named 24 "xs")]])]

/-- No declarations but the engine's five classes, which nothing here asks for. -/
def H : Types.Hier where
  objectId := 100
  refCountedId := 101
  resourceId := 102
  packedSceneId := 103
  nodeId := 104
  conversionErrorId := ⟨9, 0⟩
  cancelReasonId := ⟨9, 1⟩
  positional i := .ofNat (200 + i)
  cls? _ := none
  iface? _ := none
  struct? _ := none
  enum? _ := none
  engineEnum? _ _ := none
  fieldTy? _ _ := none
  caseNumber? _ _ := none
  memberNames _ := []
  member? _ _ := none
  declCount _ := 0

/-- The rules that a tree of `go` breaks. -/
def breaks (body : List Stmt) : List String :=
  ((Func.check H (file 0) cls
    { piece := "go", name := id "go", static := true, params := [], ret := .void, body } source).map (·.rule)).eraseDups

/-- `go` with another first or second statement. -/
def goWith (first second : Option Stmt) : List Stmt :=
  match go with
  | a :: b :: rest => first.getD a :: second.getD b :: rest
  | _ => []

def float : Ty := .builtin .float
def place (x : Local) : Place := .mk (.item (n 12) (var 11 x "xs" ints) (as_ (call 15 14 "index" [] int))) int []
def rightCall : Expr := call 18 17 "right" [var 19 0 "xs" ints] int

#guard breaks go == []
-- The right side goes to `float`, as if the element were one.
#guard breaks (goWith none (some (.update (n 9) .add (place 0) .widen float (.mk rightCall .widen float) float .same)))
  == ["3.5.5.3"]
-- The items of the literal are `float`s.
#guard breaks (goWith (some (.var (n 1) 0 (id "xs") true ints
    (some (as_ (.array (n 6) [.mk (lit 7 1) .widen float, .mk (lit 8 2) .widen float] (.array float)))))) none)
  == ["3.2.2a"]
-- A number that no variable has: not what `xs` means, without a value and without a type.
#guard breaks (goWith none (some (.update (n 9) .add (place 1) .same int (as_ rightCall) int .same)))
  == ["2.3.3b", "3.7.1.1", "4.1.1.1"]
-- `xs[index()] = xs[index()] + right(xs)`: the index is there twice.
#guard breaks (goWith none (some (.assign (n 9) (place 0)
    (as_ (.binary (n 9) .add (as_ (.read (.item (n 12) (var 11 0 "xs" ints) (as_ (call 15 14 "index" [] int))) int)) (as_ rightCall) int)))))
  == ["1.4.2"]
-- A statement is lost.
#guard breaks (go.take 2) == ["1.4.2"]

end Meaning.Trial
