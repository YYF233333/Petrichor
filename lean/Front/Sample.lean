module

public import Front.Facts

public section

/-
Small projects, as C++ would answer about them. Their sources are in
tests/front/projects, and what is said here of the engine is true of Godot 4.8.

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

/-- Those of the projects, beside the words of the language. -/
def own : List String :=
  ["message", "REQUESTED", "OWNER_FREED", "AWAITED_FREED", "Base", "n", "Main",
    "Holder", "T", "S", "a", "D", "Stack", "Item", "value", "Shape", "Empty", "Circle", "r",
    "Broken", "Nowhere", "Ints", "Child", "X", "Inner", "m", "ProcessMode", "PROCESS_MODE_INHERIT",
    "PROCESS_MODE_PAUSABLE", "PROCESS_MODE_WHEN_PAUSED", "PROCESS_MODE_ALWAYS", "PROCESS_MODE_DISABLED"] ++
  -- Of the project `scene`.
  ["CanvasItem", "Node2D", "Control", "Container", "BoxContainer", "VBoxContainer", "BaseButton", "Button",
    "AnimationMixer", "AnimationPlayer", "AudioStreamPlayer", "StyleBox", "StyleBoxFlat", "AnimationLibrary",
    "Animation", "Game", "score", "Hud", "start", "_on_pressed", "times", "MyCtrl", "text", "skin", "align", "side",
    "onready", "export", "AlignmentMode", "ALIGNMENT_BEGIN", "ALIGNMENT_CENTER", "ALIGNMENT_END", "Side", "SIDE_LEFT",
    "SIDE_TOP", "SIDE_RIGHT", "SIDE_BOTTOM", "add_spacer", "alignment", "get_alignment", "is_reverse_sort",
    "is_vertical", "reverse_sort", "set_alignment", "set_reverse_sort", "set_vertical", "vertical", "get_text",
    "set_text", "pressed", "add_child", "node", "force_readable_name", "internal", "InternalMode",
    "INTERNAL_MODE_DISABLED", "INTERNAL_MODE_FRONT", "INTERNAL_MODE_BACK", "from", "x", "y", "gone"] ++
  -- Of the project `names`.
  ["Scene", "NodeScene", "List", "Table", "Ages", "Outcome", "Loaded", "Job", "Wait", "Settle", "Ended", "Call", "Sig",
    "Any", "E", "g", "h", "Plain", "Under", "Typed", "Stock", "Holds", "Twin",
    "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15",
    "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30",
    "v31", "v32", "v33", "v34", "v35", "v36", "v37", "v38", "v39", "v40", "v41", "v42"]

def names : List String := words.toList ++ own

/-- `_0`, `_1`, ... have numbers from here on. -/
def positions : Nat := 1000000

/-! The proofs have the kernel look up each name of the sample. It takes a lot of memory for the characters
of a text and to compare texts, and little for its bytes and for numbers: hence the tree. -/

/-- The bytes of a text as one number. -/
def key (s : String) : Nat := s.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

inductive Tree where
  | leaf
  | node (l : Tree) (key place : Nat) (r : Tree)

namespace Tree

/-- The first place of a key counts. -/
def insert (k i : Nat) : Tree → Tree
  | leaf => node leaf k i leaf
  | node l m j r => bif Nat.beq k m then node l m j r else bif Nat.blt k m then node (insert k i l) m j r else node l m j (insert k i r)

def find (k : Nat) : Tree → Option Nat
  | leaf => none
  | node l m j r => bif Nat.beq k m then some j else bif Nat.blt k m then find k l else find k r

end Tree

/-- The places of `names`. -/
def places : Tree := names.zipIdx.foldl (fun t (s, i) => t.insert (key s) i) .leaf

/-- The number behind the `_` of `_0`, `_1`, ... -/
def position? (s : String) : Option Nat :=
  bif s.toByteArray.data.toList.head? == some 95 then
    match s.toList with
    | '_' :: c :: cs => if (c :: cs).all Char.isDigit then some (Nat.ofDigitChars 10 (c :: cs) 0) else none
    | _ => none
  else none

def nameOf (s : String) : NameId :=
  match position? s with
  | some i => .ofNat (positions + i)
  | none => .ofNat ((places.find (key s)).getD names.length)

def textOf (n : NameId) : String :=
  if positions ≤ n.toNat then "_" ++ toString (n.toNat - positions) else names.getD n.toNat ""

/-! ## Declarations

A path has one number in all files, as in C++ (base::DeclPathTable): the same way
through the same names is the same path. The numbers go up without a gap, so that a
test of C++ gives its paths the same ones. -/

def preludeFile : DeclId := ⟨0, 0⟩
def message : DeclId := ⟨0, 2⟩
def base : DeclId := ⟨1, 0⟩
def baseN : DeclId := ⟨1, 7⟩
def main : DeclId := ⟨2, 0⟩
def holder : DeclId := ⟨2, 8⟩
def holderGet : DeclId := ⟨2, 9⟩
def s : DeclId := ⟨2, 10⟩
def sA : DeclId := ⟨2, 11⟩
def d : DeclId := ⟨2, 12⟩
def dGet : DeclId := ⟨2, 13⟩
def stack : DeclId := ⟨2, 14⟩
def item : DeclId := ⟨2, 15⟩
def itemValue : DeclId := ⟨2, 16⟩
def shape : DeclId := ⟨2, 17⟩
def circle : DeclId := ⟨2, 19⟩
def circleR : DeclId := ⟨2, 20⟩
def broken : DeclId := ⟨2, 21⟩
def ints : DeclId := ⟨2, 22⟩
def child : DeclId := ⟨2, 23⟩
def x : DeclId := ⟨2, 24⟩
def inner : DeclId := ⟨2, 25⟩
def dM : DeclId := ⟨2, 26⟩

def decl (kind : DeclKind) (parent : DeclId) (name : String) : Decl :=
  { kind, parent := some parent, name := some (nameOf name) }

def shared : List (DeclId × Decl) :=
  [(preludeFile, { kind := .cls, parent := none, name := none }),
   (conversionError, { decl .struct_ preludeFile "ConversionError" with pub := true }),
   (message, { decl .field conversionError "message" with typed := true }),
   (cancelReason, { decl .enum_ preludeFile "CancelReason" with pub := true }),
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
   (⟨2, 18⟩, decl .case shape "Empty"),
   (circle, decl .case shape "Circle"),
   (circleR, { decl .field circle "r" with typed := true }),
   (broken, decl .cls main "Broken"),
   (ints, { decl .const main "Ints" with init := true }),
   (child, decl .cls main "Child"),
   (x, decl .cls main "X"),
   (inner, decl .cls x "Inner")]

/-! ## The host -/

def engine (s : String) : ClassRef := .engine (nameOf s)

/-- A class of the engine, which `new` creates without arguments. -/
def host (name base : String) (depth : Nat) (create : Bool := true) : ClassRef × HostClass :=
  (engine name, { base := some (engine base), depth
                  create := if create then some { params := [], result := .cls (engine name) [] } else none })

def hosts : List (ClassRef × HostClass) :=
  [(engine "Object", { base := none, depth := 0, create := some { params := [], result := .cls (engine "Object") [] } }),
   host "RefCounted" "Object" 1, host "Resource" "RefCounted" 2, host "PackedScene" "Resource" 3,
   host "Node" "Object" 1, host "CanvasItem" "Node" 2 false, host "Node2D" "CanvasItem" 3,
   host "Control" "CanvasItem" 3, host "Container" "Control" 4, host "BoxContainer" "Container" 5,
   host "VBoxContainer" "BoxContainer" 6, host "BaseButton" "Control" 4, host "Button" "BaseButton" 5,
   host "AnimationMixer" "Node" 2 false, host "AnimationPlayer" "AnimationMixer" 3, host "AudioStreamPlayer" "Node" 2,
   host "StyleBox" "Resource" 3, host "StyleBoxFlat" "StyleBox" 4, host "AnimationLibrary" "Resource" 3,
   host "Animation" "Resource" 3]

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
  | .hostNames _ => []
  | .hostMember h n =>
    if h = .cls (engine "Node") ∧ n = nameOf "ProcessMode" then some (some (engine "Node"), .enum_ false)
    else none
  | .hostEnum o n =>
    if o = some (nameOf "Node") ∧ n = nameOf "ProcessMode" then
      some ⟨[(nameOf "PROCESS_MODE_INHERIT", 0), (nameOf "PROCESS_MODE_PAUSABLE", 1),
        (nameOf "PROCESS_MODE_WHEN_PAUSED", 2), (nameOf "PROCESS_MODE_ALWAYS", 3),
        (nameOf "PROCESS_MODE_DISABLED", 4)], false, true⟩
    else none
  | .builtin _ => ⟨[], none, false⟩
  | .operators .. => []
  | .resource .. => .missing
  | .nodes .. => ⟨[], [], true⟩
  | .sharers .. | .autoloads => []
  | .saved _ | .headless => none

/-- What there is in a project of the declarations `ds`. -/
def seen (ds : List (DeclId × Decl)) : Seen where
  decls := ds.map (·.1)
  outer := ds.map (·.1)
  named := ds.filterMap fun (_, e) => match e.parent, e.name with
    | some p, some n => some (p, n)
    | _, _ => none
  globals := ["Base", "Main", "ConversionError", "CancelReason"].map nameOf ++ hosts.filterMap fun
    | (.engine n, _) => some n
    | _ => none
  hosts := hosts.map (·.1)
  members := [(.cls (engine "Node"), nameOf "ProcessMode")]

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
