import Front.Ok

/-
Two small projects, as C++ would answer about them.

`legal` has what `FactsOk` and `ItemsOk` speak of: the prelude, a class that
another extends, an interface, a struct, a generic class with a class inside it,
an enum with fields, a constant that names a type, a class that extends one
declared in it (§2.3), and a class with an error. Its struct `S` and its class
`D` depend on each other without a cycle:

    class_name Base                          # file 1
    var n: int = 1

    class_name Main                          # file 2
    extends Node
    interface Holder[T: Ord]:
        func get() -> T
    struct S:
        var a := (D.new() as Base).n         # needs D ≤ Base and the type of n
    class D extends Base implements Holder[S]:   # legal if S is ordered, so if a is
        pub func get() -> S: return S()
    class Stack[T]:
        class Item:
            var value: T
    enum Shape { Empty, Circle(r: float) }
    class Broken extends Nowhere:            # an error, with a substitute
        pass
    const Ints = Stack[int]
    class Child extends Ints:
        pass
    class X extends Inner:
        class Inner extends Node:
            pass

`cyclic` replaces two lines, and no order of work finds the types (§3.2.2):

    struct S:
        var a := D.new().m
    class D extends Base ...:
        var m := S().a

`Front/Proof/Sample.lean` proves that `legal` meets both premises, and the
program `front-test` works both projects out as C++ does.
-/

namespace Front.Sample
open Types

/-! ## Names -/

def names : List String :=
  fixedNames ++ ["message", "REQUESTED", "OWNER_FREED", "AWAITED_FREED", "Base", "n", "Main",
    "Holder", "T", "get", "S", "a", "D", "Stack", "Item", "value", "Shape", "Empty", "Circle", "r",
    "Broken", "Nowhere", "Ints", "Child", "X", "Inner", "m", "Ord", "ProcessMode", "PROCESS_MODE_INHERIT",
    "void", "Variant", "Array", "Dictionary", "Result", "Task", "Settled"]

/-- `_0`, `_1`, ... have numbers from here on. -/
def positions : Nat := 1000000

def nameOf (s : String) : NameId :=
  match s.toList with
  | '_' :: c :: cs =>
    if (c :: cs).all Char.isDigit then .ofNat (positions + Nat.ofDigitChars 10 (c :: cs) 0)
    else .ofNat (names.idxOf s)
  | _ => .ofNat (names.idxOf s)

def textOf (n : NameId) : String :=
  if positions ≤ n.toNat then "_" ++ toString (n.toNat - positions) else names.getD n.toNat ""

/-! ## Declarations -/

def preludeFile : DeclId := ⟨0, 0⟩
def conversionError : DeclId := ⟨0, 1⟩
def message : DeclId := ⟨0, 2⟩
def cancelReason : DeclId := ⟨0, 3⟩
def base : DeclId := ⟨1, 0⟩
def baseN : DeclId := ⟨1, 1⟩
def main : DeclId := ⟨2, 0⟩
def holder : DeclId := ⟨2, 1⟩
def holderGet : DeclId := ⟨2, 2⟩
def s : DeclId := ⟨2, 3⟩
def sA : DeclId := ⟨2, 4⟩
def d : DeclId := ⟨2, 5⟩
def dGet : DeclId := ⟨2, 6⟩
def stack : DeclId := ⟨2, 7⟩
def item : DeclId := ⟨2, 8⟩
def itemValue : DeclId := ⟨2, 9⟩
def shape : DeclId := ⟨2, 10⟩
def circle : DeclId := ⟨2, 12⟩
def circleR : DeclId := ⟨2, 13⟩
def broken : DeclId := ⟨2, 14⟩
def ints : DeclId := ⟨2, 15⟩
def child : DeclId := ⟨2, 16⟩
def x : DeclId := ⟨2, 17⟩
def inner : DeclId := ⟨2, 18⟩
def dM : DeclId := ⟨2, 19⟩

def decl (kind : DeclKind) (parent : DeclId) (name : String) : Decl :=
  { kind, parent := some parent, name := some (nameOf name) }

def shared : List (DeclId × Decl) :=
  [(preludeFile, { kind := .cls, parent := none, name := none }),
   (conversionError, decl .struct_ preludeFile "ConversionError"),
   (message, { decl .field conversionError "message" with typed := true }),
   (cancelReason, decl .enum_ preludeFile "CancelReason"),
   (⟨0, 4⟩, decl .case cancelReason "REQUESTED"),
   (⟨0, 5⟩, decl .case cancelReason "OWNER_FREED"),
   (⟨0, 6⟩, decl .case cancelReason "AWAITED_FREED"),
   (base, { kind := .cls, parent := none, name := some (nameOf "Base") }),
   (baseN, { decl .var base "n" with pub := true, typed := true, init := true }),
   (main, { kind := .cls, parent := none, name := some (nameOf "Main") }),
   (holder, { decl .iface main "Holder" with typeParams := [nameOf "T"] }),
   (holderGet, { decl .func holder "get" with typed := true }),
   (s, decl .struct_ main "S"),
   (sA, { decl .field s "a" with init := true }),
   (d, decl .cls main "D"),
   (dGet, { decl .func d "get" with pub := true, typed := true, body := true }),
   (stack, { decl .cls main "Stack" with typeParams := [nameOf "T"] }),
   (item, decl .cls stack "Item"),
   (itemValue, { decl .var item "value" with typed := true }),
   (shape, { decl .enum_ main "Shape" with payload := true }),
   (⟨2, 11⟩, decl .case shape "Empty"),
   (circle, decl .case shape "Circle"),
   (circleR, { decl .field circle "r" with typed := true }),
   (broken, decl .cls main "Broken"),
   (ints, { decl .const main "Ints" with init := true }),
   (child, decl .cls main "Child"),
   (x, decl .cls main "X"),
   (inner, decl .cls x "Inner")]

/-! ## The host -/

def engine (s : String) : ClassRef := .engine (nameOf s)

def hosts : List (ClassRef × HostClass) :=
  [(engine "Object", { base := none, depth := 0, create := none }),
   (engine "RefCounted", { base := some (engine "Object"), depth := 1, create := none }),
   (engine "Resource", { base := some (engine "RefCounted"), depth := 2, create := none }),
   (engine "PackedScene", { base := some (engine "Resource"), depth := 3, create := none }),
   (engine "Node", { base := some (engine "Object"), depth := 1, create := none })]

/-! ## The answers of C++ -/

def under (ds : List (DeclId × Decl)) (d : DeclId) : List DeclId :=
  (ds.filter fun m => m.2.parent == some d).map (·.1)

def facts (ds : List (DeclId × Decl)) : (f : Fact) → f.Ans
  | .text n => textOf n
  | .name s => nameOf s
  | .path _ => ""
  | .counts => ⟨16, 8⟩
  | .decl d => ds.lookup d
  | .members d => under ds d
  -- No enum here lacks a name.
  | .named d n => (ds.filter fun m => m.2.parent == some d && m.2.name == some n).map (·.1)
  | .global n =>
    if n = nameOf "Base" then [.decl base]
    else if n = nameOf "Main" then [.decl main]
    else if n = nameOf "ConversionError" then [.decl conversionError]
    else if n = nameOf "CancelReason" then [.decl cancelReason]
    else if (hosts.lookup (.engine n)).isSome then [.host (.engine n)]
    else []
  | .hostClass c => hosts.lookup c
  | .hostNames c => if c = engine "Node" then [nameOf "ProcessMode"] else []
  | .hostMember h n =>
    if h = .cls (engine "Node") ∧ n = nameOf "ProcessMode" then some (some (engine "Node"), .enum_ false)
    else none
  | .hostEnum o n =>
    if o = some (nameOf "Node") ∧ n = nameOf "ProcessMode" then
      some ⟨[(nameOf "PROCESS_MODE_INHERIT", 0)], false, true⟩
    else none
  | .builtin _ => ⟨[], none, false⟩
  | .operators .. => []
  | .resource .. => .missing
  | .nodes .. => ⟨[], [], true⟩
  | .sharers .. | .autoloads => []
  | .saved _ | .headless => none

/-! ## What the calls answer for `legal` -/

def int : Ty := .builtin .int
def app (c : ClassRef) (args : List Ty := []) : ClassApp := ⟨c, args⟩
def links (base : ClassApp) (depth : Nat) (implements : List IfaceApp := []) (fault : Bool := false) :
    Header ClassLinks := ⟨{ base, implements, depth }, fault⟩

def bases : List (DeclId × Option ClassApp) :=
  [(preludeFile, some (app (engine "RefCounted"))), (base, some (app (engine "RefCounted"))),
   (main, some (app (engine "Node"))), (d, some (app (.script base))),
   (stack, some (app (engine "RefCounted"))), (item, some (app (engine "RefCounted"))),
   (broken, none), (child, some (app (.script stack) [int])), (x, some (app (.script inner))),
   (inner, some (app (engine "Node")))]

def classes : List (DeclId × Header ClassLinks) :=
  [(preludeFile, links (app (engine "RefCounted")) 2), (base, links (app (engine "RefCounted")) 2),
   (main, links (app (engine "Node")) 2), (d, links (app (.script base)) 3 [⟨holder, [.struct_ s []]⟩]),
   (stack, links (app (engine "RefCounted")) 2), (item, links (app (engine "RefCounted")) 2),
   (broken, links (app (engine "Object")) 1 [] true), (child, links (app (.script stack) [int]) 3),
   (x, links (app (.script inner)) 3), (inner, links (app (engine "Node")) 2)]

def types : List ((DeclId × Part) × View) :=
  [((message, .value), .builtin .string), ((baseN, .value), .builtin .int),
   ((holderGet, .result), .param ⟨holder, 0⟩), ((sA, .value), .builtin .int),
   ((dGet, .result), .struct_ s []), ((itemValue, .value), .param ⟨stack, 0⟩),
   ((circleR, .value), .builtin .float)]

def items : (i : Item) → i.Ans
  | .alias k _ => if k = ints then .named (.type (.cls (.script stack) [int])) else .failed
  | .base c => (bases.lookup c).getD none
  | .params d =>
    if d = holder then ⟨[{ caps := [.ord] }], false⟩ else if d = stack then ⟨[{}], false⟩ else ⟨[], true⟩
  | .cls c => (classes.lookup c).getD ⟨default, true⟩
  | .iface _ => ⟨{ parents := [], depth := 0 }, false⟩
  | .type d p => types.lookup (d, p)
  | .const d =>
    if d.file = 0 ∧ 4 ≤ d.path ∧ d.path ≤ 6 then .value (.int (d.path - 4).toNat.toInt64) else .failed
  | .legal d => d != broken
  | i => (inferInstance : Inhabited i.Ans).default

def legal : DeclView := ⟨facts shared, items⟩

end Front.Sample
