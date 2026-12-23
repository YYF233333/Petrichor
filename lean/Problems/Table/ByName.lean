import Problems.Table.Engine

/-
Examples for names of members in strings (docs/spec 07 §7.1.2, with the rules of 06 §6.3), in the
project of Problems/Table/Engine.lean with three classes more:

    class_name Hero extends Node2D                  class_name Loose extends Node2D
    @reflect func go(n: int, k: float = 1.0)        var data: int
    func shy(n: int)                                func _get(name: StringName) -> Variant
    @export pub var hp: int
    @export var spot: Vector2                       class_name User extends Node2D
    var mana: int                                   var hero: Hero
    @reflect signal hurt(n: int)                    var loose: Loose
    signal quiet                                    var tween: Tween
    pub enum Mode { Near, Far }

`by e` works `e` out in a method of User and says which errors there are, at which nodes.
-/

namespace Problems.Table.ByName
open Check Out Types Syntax
open Front (Decl DeclView Fact HostFunc HostMember HostParam NameArg)
open Problems.Table.Walk (Is l int flt str bool intT strT fltT)
open Problems.Table.Engine

def in_ (file : UInt32) (kind : Front.DeclKind) (name : String) (notes : List String := []) (params : List Front.ParamDecl := []) : Decl :=
  { kind, parent := some ⟨file, 0⟩, name := some (w name), typed := true, body := kind == .func, annotations := notes.map w, params }
def param (name : String) (default : Bool := false) : Front.ParamDecl :=
  { name := some (w name), typed := true, default, elided := false, rest := false }

def more : List (DeclId × Decl) :=
  [(⟨5, 0⟩, cls "Hero"), (⟨5, 1⟩, in_ 5 .func "go" ["reflect"] [param "n", param "kind" true]), (⟨5, 2⟩, in_ 5 .func "shy" [] [param "n"]),
   (⟨5, 3⟩, { in_ 5 .var "hp" ["export"] with pub := true }), (⟨5, 4⟩, in_ 5 .var "spot" ["export"]), (⟨5, 5⟩, in_ 5 .var "mana"),
   (⟨5, 6⟩, in_ 5 .signal "hurt" ["reflect"] [param "n"]), (⟨5, 7⟩, in_ 5 .signal "quiet"),
   (⟨5, 8⟩, { in_ 5 .enum_ "Mode" with pub := true }), (⟨5, 9⟩, { kind := .case, parent := some ⟨5, 8⟩, name := some (w "Near") }),
   (⟨5, 10⟩, { kind := .case, parent := some ⟨5, 8⟩, name := some (w "Far") }),
   (⟨6, 0⟩, cls "Loose"), (⟨6, 1⟩, in_ 6 .var "data"), (⟨6, 2⟩, in_ 6 .func "_get" [] [param "name"]),
   (⟨7, 0⟩, { kind := .cls, parent := none, name := none }), (⟨7, 1⟩, in_ 7 .var "hero"), (⟨7, 2⟩, in_ 7 .var "loose"), (⟨7, 3⟩, in_ 7 .var "tween"),
   (⟨7, 4⟩, in_ 7 .func "f")]

def nameT : View := .builtin .stringName
def pathT : View := .builtin .nodePath
def named (index : Nat) (kind : Front.NameKind) (target value : Option Nat := none) (query path : Bool := false) : List NameArg :=
  [{ index, target, kind, query, path, value }]

def methods : List ((String × String) × HostMember) :=
  [(("Object", "call"), .method { params := [p nameT], rest := some .variant, result := .variant, names := named 0 .method }),
   (("Object", "get"), .method { params := [p nameT], result := .variant, names := named 0 .property }),
   (("Object", "set"), .method { params := [p nameT, p .variant], result := .void, names := named 0 .property none (some 1) }),
   (("Object", "set_indexed"),
     .method { params := [p pathT, p .variant], result := .void, names := named 0 .property none (some 1) false true }),
   (("Object", "emit_signal"), .method { params := [p nameT], rest := some .variant, result := intT, names := named 0 .signal }),
   (("Object", "has_method"), .method { params := [p nameT], result := .builtin .bool, names := named 0 .method none none true }),
   (("Tween", "tween_property"),
     .method { params := [p (eng "Object"), p pathT, p .variant, p fltT], result := .void, names := named 1 .property (some 0) (some 2) false true }),
   (("Node", "process_priority"), .prop intT (some intT) (some (w "get_process_priority")) (some (w "set_process_priority")) none none),
   (("Node", "set_process_priority"), fn [p intT] .void),
   (("Node", "Speed"), .enum_ false)]

def memberOf : Nat → String → NameId → Option (Option ClassRef × HostMember)
  | 0, _, _ => none
  | k + 1, c, n => match (methods.find? fun m => m.1.1 == c && w m.1.2 == n) with
    | some m => some (some (engine c), m.2)
    | none => match c with | "Tween" => memberOf k "Object" n | _ => (above.lookup c).bind (memberOf k · n)

def vector : List NameId := ["x", "y"].map w

def fact : (f : Fact) → f.Ans
  | .decl x => (more.lookup x).or (Engine.fact (.decl x))
  | .members x => if x.file < 5 then Engine.fact (.members x) else (more.filter (·.2.parent == some x)).map (·.1)
  | .named x m => if x.file < 5 then Engine.fact (.named x m) else (more.filter fun e => e.2.name == some m && e.2.parent == some x).map (·.1)
  | .hostClass c => if c = engine "Tween" then some { base := some (engine "Object"), depth := 1, create := none } else Engine.fact (.hostClass c)
  | .hostMember (.cls (.engine c)) n => (memberOf 9 (words.getD c.toNat "") n).or (Engine.fact (.hostMember (.cls (.engine c)) n))
  | .hostMember (.builtin .vector2) n => if n = w "x" then some (none, .prop fltT (some fltT) none none none none) else none
  | .global n => if n = w "Hero" then [.decl ⟨5, 0⟩] else Engine.fact (.global n)
  | .hostEnum (some k) n =>
    if k = Front.Word.Node && n = w "Speed" then some { cases := [(w "SLOW", 0), (w "FAST", 4)], bitfield := false, hasZero := true } else none
  | .hostMember (.builtin .bareDict) n => if n = w "is_typed_key" then some (none, fn [] (.builtin .bool)) else none
  | .builtin .bareCallable =>
    let new (ps : List HostParam) : HostFunc := { params := ps, result := .builtin .bareCallable }
    { (default : Front.HostBuiltin) with create := [new [], new [p (.builtin .bareCallable)], new [p (eng "Object"), p nameT]] }
  | .builtin .color => { (default : Front.HostBuiltin) with
      create := [new .color [], new .color [.color], new .color [.color, .float], new .color [.string]] }
  | .builtin .aabb => { (default : Front.HostBuiltin) with create := [new .aabb [], new .aabb [.aabb], new .aabb [.vector3, .vector3]] }
  | .builtin .rid => { (default : Front.HostBuiltin) with create := [new .rid [], new .rid [.rid]] }
  | f => Engine.fact f
where
  new (t : Builtin) (ps : List Builtin) : HostFunc := { params := ps.map fun b => p (.builtin b), result := .builtin t }

def item : (i : Front.Item) → i.Ans
  | .type ⟨5, 1⟩ (.param i) => some (if i = 0 then intT else fltT)
  | .type ⟨5, 1⟩ .result => some .void
  | .type ⟨5, 4⟩ _ => some v2
  | .type ⟨5, _⟩ _ => some intT
  | .type ⟨6, 2⟩ (.param _) => some nameT
  | .type ⟨6, 2⟩ .result => some .variant
  | .type ⟨6, _⟩ _ => some intT
  | .type ⟨7, 1⟩ _ => some (script 5)
  | .type ⟨7, 2⟩ _ => some (script 6)
  | .type ⟨7, 3⟩ _ => some (eng "Tween")
  | i => Engine.item i

def by_ (e : Expr) : List (String × UInt32) :=
  match Engine.go e none ⟨7, 4⟩ (script 7) ⟨fact, item⟩ with
  | .a _ => []
  -- A call without a value is right as a statement.
  | .err es => es.filter (· ≠ ("no_value", 0))
  | .unwritten ps => [(s!"unwritten {ps}", 0)]
  | .unfit why => [(why, 0)]

def hero := nm 1 "hero"
def loose := nm 1 "loose"
def tween := nm 1 "tween"
/-- `hero.hp`, an int that no literal says. -/
def hp (n : Nat) : Expr := .postfix (l n) (nm (n + 100) "hero") [.member (l (n + 200)) (some { name := w "hp", token := 0 })]

/-! ## Methods -/

#guard by_ (m hero "call" [text 20 "go", int 21]) = []
#guard by_ (m hero "call" [text 20 "go", int 21, flt 22]) = []
-- As from the engine: an int for a float, and a float without a fraction for an int.
#guard by_ (m hero "call" [text 20 "go", .literal (l 21) (.float 0x4008000000000000), int 22]) = []
#guard by_ (m hero "call" [text 20 "go", flt 21]) = [("mismatch", 21)]
#guard by_ (m hero "call" [text 20 "go", hp 21, hp 22]) = []
#guard by_ (m hero "call" [text 20 "go", text 21 "a"]) = [("mismatch", 21)]
#guard by_ (m hero "call" [text 20 "go", nm 21 "hero"]) = [("mismatch", 21)]
#guard by_ (m hero "call" [text 20 "go"]) = [("arg_count", 10)]
#guard by_ (m hero "call" [text 20 "go", int 21, int 22, int 23]) = [("arg_count", 10)]
-- It is there, and the engine does not find it.
#guard by_ (m hero "call" [text 20 "shy", int 21]) = [("not_by_name", 20)]
#guard by_ (m hero "call" [text 20 "mana"]) = [("not_by_name", 20)]
-- A class below can have it, and a name in a variable says nothing.
#guard by_ (m hero "call" [text 20 "z"]) = []
#guard by_ (m hero "call" [.postfix (l 20) (nm 21 "hero") [dot 22 "name"]]) = []
#guard by_ (m hero "has_method" [text 20 "shy"]) = []
-- The engine's own.
#guard by_ (m hero "call" [text 20 "set_process_priority", int 21]) = []
#guard by_ (m hero "call" [text 20 "set_process_priority", text 21 "a"]) = [("mismatch", 21)]
#guard by_ (m hero "call" [text 20 "set_process_priority"]) = [("arg_count", 10)]
-- `Callable(hero, "shy")`
#guard by_ (f "Callable" [nm 20 "hero", text 21 "go"]) = []
#guard by_ (f "Callable" [nm 20 "hero", text 21 "shy"]) = [("not_by_name", 21)]

/-! ## Signals -/

#guard by_ (m hero "emit_signal" [text 20 "hurt", int 21]) = []
#guard by_ (m hero "emit_signal" [text 20 "hurt"]) = [("arg_count", 10)]
#guard by_ (m hero "emit_signal" [text 20 "hurt", text 21 "a"]) = [("mismatch", 21)]
#guard by_ (m hero "emit_signal" [text 20 "quiet"]) = [("not_by_name", 20)]

/-! ## Properties -/

#guard by_ (m hero "get" [text 20 "hp"]) = []
#guard by_ (m hero "get" [text 20 "mana"]) = [("not_by_name", 20)]
#guard by_ (m hero "set" [text 20 "hp", int 21]) = []
#guard by_ (m hero "set" [text 20 "hp", text 21 "a"]) = [("mismatch", 21)]
#guard by_ (m hero "set" [text 20 "hp", bool 21]) = [("mismatch", 21)]
#guard by_ (m hero "set" [text 20 "process_priority", text 21 "text"]) = [("mismatch", 21)]
#guard by_ (m hero "set" [text 20 "z", text 21 "a"]) = []
-- With `_get` any name can be one.
#guard by_ (m loose "get" [text 20 "data"]) = []
-- A path, part by part.
#guard by_ (m hero "set_indexed" [text 20 "spot:x", flt 21]) = []
#guard by_ (m hero "set_indexed" [text 20 ":spot:x", flt 21]) = []
#guard by_ (m hero "set_indexed" [text 20 "spot:x", text 21 "a"]) = [("mismatch", 21)]
#guard by_ (m hero "set_indexed" [text 20 "spot:z", flt 21]) = [("no_member", 20)]
#guard by_ (m hero "set_indexed" [text 20 "hp:x", flt 21]) = [("no_member", 20)]
-- Of the object that another argument gives. What goes in is not known before it.
#guard by_ (m tween "tween_property" [nm 20 "hero", text 21 "spot:x", flt 22, flt 23]) = []
#guard by_ (m tween "tween_property" [nm 20 "hero", text 21 "mana", flt 22, flt 23]) = [("not_by_name", 21)]
#guard by_ (m tween "tween_property" [nm 20 "hero", text 21 "spot:z", flt 22, flt 23]) = [("no_member", 21)]
#guard by_ (m tween "tween_property" [nm 20 "loose", text 21 "data", flt 22, flt 23]) = []

/-! ## What a Variant holds, as a `T` (03 §3.1.2)

`hero.get("hp")` gives a Variant. -/

/-- `T(e)`, and what it gives. -/
def made (T : String) (e : Expr) : Is := Engine.go (f T [e]) none ⟨7, 4⟩ (script 7) ⟨fact, item⟩
def held : Expr := .postfix (l 20) (nm 21 "hero") [dot 22 "get", call 23 [text 24 "hp"]]

#guard ["int", "float", "bool", "String", "StringName", "NodePath", "Color", "AABB"].map (made · held) =
  [.int, .float, .bool, .string, .stringName, .nodePath, .color, .aabb].map fun b => .a (.builtin b)
-- Nothing becomes a Variant for it.
#guard made "int" (nm 20 "hero") = .err [("overload", 9)]
#guard made "int" (.array (l 20) [int 21]) = .err [("overload", 9)]
#guard made "Color" (int 20) = .err [("overload", 9)]
#guard made "AABB" (int 20) = .err [("overload", 9)]
#guard made "AABB" (nm 20 "hero") = .err [("overload", 9)]
-- What has a type goes as before.
#guard made "int" (flt 20) = .a intT
#guard made "int" (text 20 "12") = .a intT
#guard made "Color" (text 20 "red") = .a (.builtin .color)
-- `null` is one, and has no constructor when it runs.
#guard made "int" (.literal (l 20) .null) = .a intT
#guard made "Color" (.literal (l 20) .null) = .a (.builtin .color)
#guard made "PackedInt32Array" held = .a (.builtin .packedInt32Array)
-- No handle.
#guard ["RID", "Callable"].map (made · held) = [.err [("overload", 9)], .err [("overload", 9)]]

/-! ## `is_instance_of` with a number or a script (03 §3.1.3 point 2) -/

def tested (x y : Expr) : Is := Engine.go (f "is_instance_of" [x, y]) none ⟨7, 4⟩ (script 7) ⟨fact, item⟩
def ofScript : Expr := .postfix (l 30) (nm 31 "preload") [call 32 [text 33 "res://main.pet"]]

#guard tested held (int 30) = .a (.builtin .bool)
#guard tested held ofScript = .a (.builtin .bool)
-- Anything that the engine can hold.
#guard tested (nm 20 "hero") (int 30) = .a (.builtin .bool)
-- That is a type (§2.3 point 7), so it is `20 is Main`.
#guard tested (int 20) ofScript = .err [("not_testable", 30)]
#guard tested held (text 30 "a") = .err [("overload", 9)]

/-! ## The name of an enum as a value (02 §2.1.4 point 1) -/

def onEnum (C E : String) (ls : List Link) : Is :=
  Engine.go (.postfix (l 0) (nm 1 C) (dot 2 E :: ls)) none ⟨7, 4⟩ (script 7) ⟨fact, item⟩
def modeT : View := .enum_ (.script ⟨5, 8⟩) []
def speedT : View := .enum_ (.engine (some Front.Word.Node) (w "Speed")) []

#guard onEnum "Hero" "Mode" [] = .a (.dict strT modeT)
#guard onEnum "Node" "Speed" [] = .a (.dict strT speedT)
#guard onEnum "Hero" "Mode" [dot 3 "keys", call 4 []] = .a (.array strT)
#guard onEnum "Node" "Speed" [dot 3 "keys", call 4 []] = .a (.array strT)
-- One of the engine's own methods.
#guard onEnum "Hero" "Mode" [dot 3 "is_typed_key", call 4 []] = .a (.builtin .bool)
-- A case is one, and what is neither is no key.
#guard onEnum "Node" "Speed" [dot 3 "FAST"] = .a speedT
#guard onEnum "Hero" "Mode" [dot 3 "NOPE"] = .err [("no_member", 3)]
#guard onEnum "Node" "Speed" [dot 3 "NOPE"] = .err [("no_member", 3)]
-- `int(Hero.Mode(1))` and its kin: of the types that an enum becomes, the one that is written.
#guard ["int", "float", "bool"].map (fun t => Engine.go (Engine.f t [.postfix (l 20) (nm 21 "Hero") [dot 22 "Mode", call 23 [int 24]]]) none ⟨7, 4⟩
  (script 7) ⟨fact, item⟩) = [.a intT, .a fltT, .a (.builtin .bool)]
-- The type goes on: `Hero.Mode(1)`.
#guard onEnum "Hero" "Mode" [call 3 [int 4]] = .a modeT

end Problems.Table.ByName
