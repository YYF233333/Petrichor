import Problems.Table.Calls
import CoreE.Text

/-
Examples for what the project says of the engine's objects (docs/spec 06 §6.2 and §6.6), in a
project with these classes:

    class_name Main extends Node2D        @parent(Main) @owner(Main)
    var foe: Enemy                        class_name Enemy extends Node2D
    var other: Main
    var label: Label                      class_name Boss extends Enemy
    func f() -> void
    static func g() -> void               class_name Data extends Resource

Main stands on the roots of a.tscn (file 11) and b.tscn (12), Enemy in both under them. What a
path leads to from there is in `nodes`. The autoload `Game` has a global name and is a Main,
`Music` has none, and `Gone` is a scene that cannot be read.

`go e goal` works `e` out in `Main.f`, and holds the code to `Check.Fit`. An error or a hint says
at which node it stands, and with `files` which scenes it points to.
-/

namespace Problems.Table.Engine
open Check Out Types Syntax
open Front (Decl DeclView Fact HostFunc HostMember HostParam NodeClass Nodes Resource)
open Problems.Table.Walk (Is l int flt str bool intT strT)

def words : List String :=
  Front.words.toList ++ ["Main", "Enemy", "Boss", "Data", "foe", "other", "label", "f", "g", "parent", "owner", "Node2D", "Sprite2D", "Camera2D",
    "Control", "Label", "Window", "Texture2D", "name", "text", "position", "get_name", "get_text", "get_position", "Game", "Music", "Gone", "x",
    "Input", "is_action_pressed", "split", "FileAccess", "open", "try_open", "get_open_error", "get_file_as_string", "try_get_file_as_string",
    "try_lock", "push_back", "can_instantiate", "is_same_typed", "set_text", "tint", "set_tint",
    -- For Problems/Table/ByName.lean.
    "Hero", "Loose", "hero", "loose", "go", "shy", "hp", "mana", "spot", "hurt", "quiet", "kind", "reflect", "export", "_get", "Tween", "tween",
    "Mode", "Near", "Far", "keys", "Speed", "SLOW", "FAST", "NOPE", "is_typed_key", "tween_property", "process_priority", "set_process_priority", "get_process_priority", "has_method", "set_indexed", "data", "n", "z",
    -- For Problems/Table/Function.lean.
    "hurt", "pressed", "moved", "plain", "on_hurt", "on_boss", "far", "many", "strange", "twice", "wait", "Hittable", "hit", "User", "target", "act",
    "run", "by", "y", "call_deferred", "is_valid", "is_same", "tween_callback", "loot", "Loot", "take", "odd", "cb", "o", "who", "loot2", "xs", "sure", "sig", "get_connections"]
def w (s : String) : NameId := .ofNat (words.idxOf s)
def engine (s : String) : ClassRef := .engine (w s)
def eng (s : String) : View := .cls (engine s) []
def script (file : UInt32) : View := .cls (.script ⟨file, 0⟩) []
def main := script 1
def enemy := script 2
def boss := script 3

def cls (name : String) (notes : List String := []) : Decl :=
  { kind := .cls, parent := none, name := some (w name), annotations := notes.map w }
def var_ (file : UInt32) (name : String) : Decl := { kind := .var, parent := some ⟨file, 0⟩, name := some (w name), typed := true }

def decls : List (DeclId × Decl) :=
  [(⟨1, 0⟩, cls "Main"), (⟨1, 1⟩, var_ 1 "foe"), (⟨1, 2⟩, var_ 1 "other"), (⟨1, 3⟩, var_ 1 "label"),
   (⟨1, 4⟩, { kind := .func, parent := some ⟨1, 0⟩, name := some (w "f"), body := true }),
   (⟨1, 5⟩, { kind := .func, parent := some ⟨1, 0⟩, name := some (w "g"), body := true, static := true }),
   (⟨2, 0⟩, cls "Enemy" ["parent", "owner"]), (⟨3, 0⟩, cls "Boss"), (⟨4, 0⟩, cls "Data")]

def above : List (String × String) :=
  [("Node", "Object"), ("Node2D", "Node"), ("Sprite2D", "Node2D"), ("Camera2D", "Node2D"), ("Control", "Node"), ("Label", "Control"),
   ("Window", "Node"), ("RefCounted", "Object"), ("Resource", "RefCounted"), ("PackedScene", "Resource"), ("Texture2D", "Resource"),
   ("Script", "Resource"), ("Input", "Object"), ("FileAccess", "RefCounted")]
def depth : Nat → String → Nat
  | 0, _ => 0
  | k + 1, c => match above.lookup c with | some b => depth k b + 1 | none => 0

def on (native : String) (s : Option UInt32 := none) : NodeClass := ⟨w native, s.map fun f => .script ⟨f, 0⟩⟩

/-- From the nodes that run a class. -/
def nodes : List ((UInt32 × String) × Nodes) :=
  [((1, "Head"), ⟨[on "Sprite2D"], [], false⟩),
   ((1, "%Head"), ⟨[on "Sprite2D"], [], false⟩),
   ((1, "Foe"), ⟨[on "Sprite2D" (some 2)], [], false⟩),
   -- An Enemy in one scene and a Boss in the other; two engine classes.
   ((1, "Any"), ⟨[on "Node2D" (some 2), on "Node2D" (some 3)], [], false⟩),
   ((1, "Pair"), ⟨[on "Sprite2D", on "Camera2D"], [], false⟩),
   -- Only a.tscn has it; none has it; b.tscn cannot be read.
   ((1, "Half"), ⟨[on "Sprite2D"], [12], false⟩),
   ((1, "None"), ⟨[], [11, 12], false⟩),
   ((1, "Dark"), ⟨[], [], true⟩),
   ((1, "HalfDark"), ⟨[], [11], true⟩),
   -- a.tscn has it and b.tscn cannot be read; and with a third scene, which lacks it.
   ((1, "Lit"), ⟨[on "Sprite2D"], [], true⟩),
   ((1, "HalfLit"), ⟨[on "Sprite2D"], [13], true⟩),
   ((1, "Head/Cam"), ⟨[on "Camera2D"], [], false⟩),
   ((1, "Foe/Gun"), ⟨[on "Sprite2D"], [12], false⟩),
   ((2, "../Head"), ⟨[on "Sprite2D"], [], false⟩),
   ((2, "Eye"), ⟨[on "Camera2D"], [12], true⟩)]

def files : List (String × Resource) :=
  [("res://ui/a.tscn", .scene (some (.script ⟨1, 0⟩))), ("res://ui/icon.png", .other (w "Texture2D") none), ("res://main.pet", .script (.script ⟨1, 0⟩)),
   ("res://dark.tscn", .scene none), ("res://odd.res", .unknown)]

def error : View := .enum_ (.engine none Front.Word.Error) []
def p (type : View) (default : Option Front.ConstVal := none) : HostParam := { name := 0, type, default }
def fn (ps : List HostParam) (result : View) : HostMember := .method { params := ps, result }
def node := eng "Node"
def v2 : View := .builtin .vector2
def flag : HostParam := p (.builtin .bool) (some (.bool true))

/-- As the API of 4.8 has them. -/
def members : List ((String × String) × HostMember) :=
  [(("Node", "get_node"), fn [p (.builtin .nodePath)] node),
   (("Node", "get_node_or_null"), fn [p (.builtin .nodePath)] (.option node)),
   (("Node", "get_parent"), fn [] (.option node)),
   (("Node", "get_owner"), fn [] (.option node)),
   (("Node", "owner"), .prop (.option node) (some (.option node)) (some (w "get_owner")) none none none),
   (("Node", "duplicate"), fn [p intT (some (.int 15))] node),
   (("Node", "find_children"),
     .method { params := [p strT, p strT (some (.string "")), flag, flag], result := .array node, filter := some 1 }),
   (("Node", "name"), .prop (.builtin .stringName) (some (.builtin .stringName)) (some (w "get_name")) none none none),
   (("Node", "get_name"), fn [] (.builtin .stringName)),
   -- Of a property that the engine reads as something else, and of one whose method is not in the API.
   (("Label", "text"), .prop strT (some strT) (some (w "get_text")) (some (w "set_text")) none none),
   (("Label", "set_text"), fn [p strT] .void),
   (("Label", "tint"), .prop v2 (some v2) none (some (w "set_tint")) (some 4) none),
   (("Label", "set_tint"), fn [p (.enum_ (.engine none (w "x")) []), p v2] .void),
   (("Label", "get_text"), fn [] (.builtin .stringName)),
   (("Control", "position"), .prop v2 (some v2) (some (w "get_position")) none none none),
   (("PackedScene", "instantiate"), fn [p intT (some (.int 0))] node),
   (("PackedScene", "can_instantiate"), fn [] (.builtin .bool)),
   (("Resource", "duplicate"), fn [p (.builtin .bool) (some (.bool false))] (eng "Resource")),
   (("FileAccess", "open"),
     .method { params := [p strT], result := .option (eng "FileAccess"), static := true, error := some (w "get_open_error") }),
   (("FileAccess", "get_file_as_string"),
     .method { params := [p strT], result := strT, static := true, error := some (w "get_open_error") }),
   (("FileAccess", "get_open_error"), .method { params := [], result := error, static := true }),
   (("Input", "is_action_pressed"), fn [p (.builtin .stringName), p (.builtin .bool) (some (.bool false))] (.builtin .bool))]

def memberAt : Nat → String → NameId → Option (Option ClassRef × HostMember)
  | 0, _, _ => none
  | k + 1, c, n => match (members.find? fun m => m.1.1 == c && w m.1.2 == n) with
    | some m => some (some (engine c), m.2)
    | none => (above.lookup c).bind (memberAt k · n)

def fact : (f : Fact) → f.Ans
  | .text m => words.getD m.toNat ""
  | .name s => w s
  | .path f => if f = 1 then "res://ui/main.pet" else ""
  | .counts => ⟨8, 4⟩
  | .decl x => decls.lookup x
  | .members x => (decls.filter (·.2.parent == some x)).map (·.1)
  | .named x m => (decls.filter fun e => e.2.name == some m && e.2.parent == some x).map (·.1)
  | .global m =>
    let s := words.getD m.toNat ""
    match ["Main", "Enemy", "Boss", "Data"].idxOf? s with
    | some i => [.decl ⟨.ofNat (i + 1), 0⟩]
    | none =>
      if s == "Game" then [.autoload (some (.script ⟨1, 0⟩))]
      else if s == "Gone" then [.autoload none]
      else if s == "Object" || (above.lookup s).isSome then [.host (.engine m)]
      else []
  | .hostClass (.engine m) =>
    let s := words.getD m.toNat ""
    if s == "Object" then some { base := none, depth := 0, create := none }
    else (above.lookup s).map fun b =>
      { base := some (engine b), depth := depth 9 s, singleton := s == "Input", create := if s == "Label" then some { params := [], result := eng s } else none }
  | .hostMember (.cls (.engine c)) n => memberAt 9 (words.getD c.toNat "") n
  | .hostMember (.builtin .string) n =>
    if n = w "split" then
      some (none, fn [p strT (some (.string "")), flag, p intT (some (.int 0))] (.builtin .packedStringArray))
    else none
  | .hostMember (.builtin .bareArray) n =>
    if n = w "push_back" then some (none, fn [p .variant] .void)
    else if n = w "is_same_typed" then some (none, fn [p (.builtin .bareArray)] (.builtin .bool))
    else none
  | .nodes (.script d) path => (nodes.lookup (d.file, path)).getD default
  | .autoloads =>
    [⟨"Game", .script (.script ⟨1, 0⟩), true⟩, ⟨"Music", .scene (some (engine "Node2D")), false⟩, ⟨"Gone", .scene none, true⟩]
  | .resource within path => (files.lookup (Check.Engine.absolute (if within = some 1 then "res://ui/main.pet" else "res://x") path)).getD .missing
  | f => (inferInstance : Inhabited f.Ans).default

def item : (i : Front.Item) → i.Ans
  | .base c => some (match c.file with
    | 3 => ⟨.script ⟨2, 0⟩, []⟩
    | 4 => ⟨engine "Resource", []⟩
    | _ => ⟨engine "Node2D", []⟩)
  | .cls c => ⟨match c.file with
    | 3 => { base := ⟨.script ⟨2, 0⟩, []⟩, implements := [], depth := 5 }
    | 4 => { base := ⟨engine "Resource", []⟩, implements := [], depth := 3 }
    | _ => { base := ⟨engine "Node2D", []⟩, implements := [], depth := 4 }, false⟩
  | .iface _ => ⟨default, false⟩
  | .params _ => ⟨[], false⟩
  | .type ⟨1, 1⟩ _ => some enemy
  | .type ⟨1, 2⟩ _ => some main
  | .type ⟨1, 3⟩ _ => some (eng "Label")
  | .type ⟨2, 0⟩ _ => some main
  | i => (inferInstance : Inhabited i.Ans).default

def view : DeclView := ⟨fact, item⟩

/-- Resources are counted, and nodes are not. -/
def names : Names :=
  let counted (t : Ty) : Bool := t matches .packedScene _ ||
    [script 4, script 8, eng "FileAccess", eng "Resource", eng "Texture2D", eng "Script", eng "PackedScene"].any (·.ty == t)
  { Sample.names with
    weight := fun t => if counted t then { owns := true, object := true, seen := true } else Sample.weight t
    field := fun n => words.getD n.toNat "" }

def context (v : DeclView) (d : DeclId) (C : View) (self : Option Any) : Cx :=
  { N := names, here := Check.here v { piece := .body ⟨d, .func⟩, decl := d, self := d.path != 5 }, decl := "f", self, view := C }

def out (e : Expr) (goal : Option View) (d : DeclId) (C : View) (v : DeclView := view) : St :=
  let cx := context v d C none
  (cx.valueFor e.id (pure goal) (Walk.expr cx e)).run v {}

def go (e : Expr) (goal : Option View := none) (d : DeclId := ⟨1, 4⟩) (C : View := main) (v : DeclView := view) : Is :=
  let s := out e goal d C v
  let missing := s.reports.filterMap fun d => match d.issue with | .internal m => (m.splitOn ": not written yet").head? | _ => none
  if !missing.isEmpty then .unwritten missing.reverse
  else if !s.reports.isEmpty then
    .err <| (s.reports.map fun d => (d.issue.code, match d.at_ with | .code ⟨_, .node n⟩ | .code ⟨_, .name n⟩ => n | _ => 999)).mergeSort (·.2 ≤ ·.2)
  else match (s.slot e.id).got with
    | Got.val t =>
      let code : Vals [Rows.receiver names C.ty] → W (Val t.ty) := fun | .cons self .nil => fun w =>
        let cx := context v d C (some ⟨_, self⟩)
        let s := (cx.valueFor e.id (pure goal) (Walk.expr cx e)).run v { code := w }
        match (s.slot e.id) with
        | { got := .val _, made := some v, .. } => ((v.checked t.ty).getD (nothing t.ty), s.code)
        | _ => (.lit t.ty .none 0, s.code)
      -- `enum Mode { Near, Far }` of Hero, for Problems/Table/ByName.lean.
      match (Sample.written code names (pure [.enum "Enum5_8" false #[("Near", 0), ("Far", 1)]])).2 with
      | none => .a t
      | some why => .unfit why
    | _ => .unfit "no type"

/-- The type that `e` has beside its reports, and the scenes that they point to. -/
def files_ (e : Expr) (goal : Option View := none) : Option View × List UInt32 :=
  let s := out e goal ⟨1, 4⟩ main
  (match (s.slot e.id).got with | .val t => some t | _ => none,
    s.reports.flatMap (·.also) |>.filterMap fun | .saved f _ => some f | _ => none)

/-! ## Writing trees -/

def nm (n : Nat) (s : String) : Expr := .name (l n) (w s)
def dot (n : Nat) (s : String) : Link := .member (l n) (some { name := w s, token := 0 })
def text (n : Nat) (s : String) : Expr := .literal (l n) (.string s)
def call (n : Nat) (as : List Expr) : Link := .call (l n) (as.map .value)
/-- `$path` at node 0. -/
def at_ (path : String) : Expr := .getNode (l 0) (some path)
/-- `f(args)`, `x.f(args)`: the call is node 9 or 10, its arguments 20, 21, ... -/
def f (name : String) (args : List Expr) : Expr := .postfix (l 0) (nm 1 name) [call 9 args]
def m (x : Expr) (name : String) (args : List Expr) : Expr := .postfix (l 0) x [dot 2 name, call 10 args]
def path (s : String) : List Expr := [text 20 s]
def foe := nm 1 "foe"
def other := nm 1 "other"

/-! ## `$Path` (§6.6.2 point 2) -/

#guard go (at_ "Head") = .a (eng "Sprite2D")
#guard go (at_ "%Head") = .a (eng "Sprite2D")
-- The script goes before the class of the node.
#guard go (at_ "Foe") = .a enemy
#guard go (at_ "Any") = .a enemy
#guard go (at_ "Pair") = .a (eng "Node2D")
-- A scene that lacks the node. The type is still that of the others, so that no second error comes.
#guard go (at_ "Half") = .err [("no_node", 0)]
#guard files_ (at_ "Half") = (some (eng "Sprite2D"), [12])
#guard go (at_ "None") = .err [("no_node", 0)]
#guard files_ (at_ "None") = (none, [11, 12])
-- What could not be read is not missing; a scene that was read, and lacks it, is.
#guard go (at_ "Dark") = .a node
#guard go (at_ "HalfDark") = .err [("no_node", 0)]
-- The type is that of the scenes that could be read, whatever the others have.
#guard go (at_ "Lit") = .a (eng "Sprite2D")
#guard go (at_ "Lit") (some (eng "Camera2D")) = .err [("not_testable", 0)]
#guard files_ (at_ "HalfLit") = (some (eng "Sprite2D"), [13])
#guard go (f "get_node_or_null" (path "Lit")) = .a (.option (eng "Sprite2D"))
-- No scene uses the class, or none is known.
#guard go (at_ "Nowhere") = .a node
#guard go (.getNode (l 0) none) = .unfit "no type"
#guard go (at_ "Head") none ⟨1, 5⟩ = .err [("no_self", 0)]
#guard go (at_ "Head") none ⟨4, 0⟩ (script 4) = .err [("mismatch", 0)]

-- With a type that the place wants: each node by its script or by its own class.
#guard go (at_ "Foe") (some enemy) = .a enemy
#guard go (at_ "Foe") (some (eng "Sprite2D")) = .a (eng "Sprite2D")
#guard go (at_ "Foe") (some (.option (eng "Sprite2D"))) = .a (.option (eng "Sprite2D"))
#guard go (at_ "Foe") (some (eng "Camera2D")) = .err [("not_testable", 0)]
#guard go (at_ "Pair") (some (eng "Sprite2D")) = .err [("not_testable", 0)]
#guard go (at_ "Nowhere") (some (eng "Sprite2D")) = .a (eng "Sprite2D")
#guard go (at_ "Head") (some node) = .a node
#guard go (at_ "Head") (some .variant) = .a .variant
#guard go (at_ "Head") (some intT) = .err [("mismatch", 0)]

-- `get_node` and `get_node_or_null` on `self`
#guard go (f "get_node" (path "Head")) = .a (eng "Sprite2D")
#guard go (f "get_node" (path "Half")) = .err [("no_node", 20)]
#guard go (m (.self (l 1)) "get_node" (path "Half")) = .err [("no_node", 20)]
#guard go (f "get_node_or_null" (path "Head")) = .a (.option (eng "Sprite2D"))
#guard go (f "get_node_or_null" (path "Half")) = .a (.option (eng "Sprite2D"))
#guard go (f "get_node_or_null" (path "None")) = .err [("node_nowhere", 20)]
#guard files_ (f "get_node_or_null" (path "None")) = (some (.option node), [])
#guard go (f "get_node_or_null" (path "HalfDark")) = .a (.option node)
#guard go (f "get_node_or_null" (path "Foe")) (some (.option (eng "Sprite2D"))) = .a (.option (eng "Sprite2D"))
#guard go (f "get_node" [.postfix (l 20) (nm 21 "label") [dot 22 "text"]]) = .a node
#guard go (f "get_node" []) = .err [("arg_count", 9)]

-- On another object, only what is the same everywhere, and no error for a scene without it.
#guard go (m other "get_node" (path "Head")) = .a (eng "Sprite2D")
#guard go (m other "get_node" (path "Any")) = .a node
#guard go (m other "get_node" (path "Half")) = .a (eng "Sprite2D")
#guard go (m other "get_node" (path "None")) = .a node
#guard go (m other "get_node_or_null" (path "None")) = .a (.option node)
#guard go (m foe "get_node" (path "Eye")) = .a (eng "Camera2D")
#guard go (m (nm 1 "label") "get_node" (path "Head")) = .a node

-- From a node at a path that is known, as if it were one path.
#guard go (m (.getNode (l 1) (some "Head")) "get_node" (path "Cam")) = .a (eng "Camera2D")
#guard go (m (.paren (l 1) (.getNode (l 3) (some "Head"))) "get_node_or_null" (path "Cam")) = .a (.option (eng "Camera2D"))
#guard go (m (.getNode (l 1) (some "Foe")) "get_node" (path "Gun")) = .err [("no_node", 20)]
#guard go (m (.getNode (l 1) (some "Foe")) "get_node" (path "..")) = .a main
#guard go (m (.getNode (l 1) (some "/root/Music")) "get_node" (path "Cam")) = .a node

/-! ## `@parent`, `@owner` (§6.6.2 point 3) -/

#guard go (at_ "..") = .a node
#guard go (at_ "..") none ⟨2, 9⟩ enemy = .a main
#guard go (at_ "./..") none ⟨2, 9⟩ enemy = .a main
-- What the class above says holds below.
#guard go (at_ "..") none ⟨3, 9⟩ boss = .a main
#guard go (at_ "../Head") none ⟨2, 9⟩ enemy = .a (eng "Sprite2D")
#guard go (m foe "get_parent" []) = .a main
#guard go (m other "get_parent" []) = .a (.option node)
#guard go (m foe "get_node" (path "..")) = .a main
#guard go (m foe "get_node_or_null" (path "..")) = .a (.option node)
#guard go (.postfix (l 0) foe [dot 2 "owner"]) = .a main
#guard go (.postfix (l 0) other [dot 2 "owner"]) = .a (.option node)
#guard go (m foe "get_owner" []) = .a (.option node)

/-! ## The root of the tree (§6.6.2 point 4) -/

#guard go (nm 0 "Game") = .a main
#guard go (nm 0 "Gone") = .a node
#guard go (at_ "/root/Game") = .err [("root_path", 0)]
#guard files_ (at_ "/root/Game") = (some main, [])
#guard files_ (f "get_node_or_null" (path "/root/Game")) = (some (.option main), [])
-- Without a global name, and further down.
#guard go (at_ "/root/Music") = .a node
#guard go (at_ "/root/Game/Head") = .a node

/-! ## Files (§6.6.3 point 2) -/

#guard go (f "preload" (path "a.tscn")) = .a (.packedScene main)
#guard go (f "preload" (path "res://ui/a.tscn")) = .a (.packedScene main)
#guard go (f "preload" (path "../main.pet")) = .a (eng "Script")
#guard go (f "preload" (path "icon.png")) = .a (eng "Texture2D")
#guard go (f "preload" (path "../dark.tscn")) = .a (eng "PackedScene")
#guard go (f "preload" (path "../odd.res")) = .a (eng "Resource")
#guard go (f "preload" (path "gone.tscn")) = .err [("no_file", 20)]
#guard go (f "preload" []) = .err [("arg_count", 9)]
#guard go (.postfix (l 0) (nm 1 "preload") [call 9 (path "a.tscn"), dot 11 "instantiate", call 12 []]) = .a main
-- The engine's method of the same name gives a Node. What only the engine has is there too.
#guard go (.postfix (l 0) (nm 1 "preload") [call 9 (path "../dark.tscn"), dot 11 "instantiate", call 12 []]) = .a node
#guard go (.postfix (l 0) (nm 1 "preload") [call 9 (path "a.tscn"), dot 11 "can_instantiate", call 12 []]) = .a (.builtin .bool)
-- From the project, and only when the call runs.
#guard go (f "load" (path "ui/a.tscn")) = .a (.option (.packedScene main))
#guard go (f "load" (path "a.tscn")) = .a (.option (eng "Resource"))
#guard go (f "load" [.postfix (l 20) (nm 21 "label") [dot 22 "text"]]) = .a (.option (eng "Resource"))
#guard [("a/b.pet", "c.png"), ("a/b.pet", "../c/./d.png"), ("a/b.pet", "res://x//y.png"), ("a/b.pet", "uid://abc")].map
    (fun (a, b) => Check.Engine.absolute ("res://" ++ a) b) = ["res://a/c.png", "res://c/d.png", "res://x/y.png", "uid://abc"]

/-! ## Members that are set by name on a new object (§5.1.2 point 2) -/

/-- `x = e`, where the name stands at `n`. -/
def set (n : Nat) (x : String) (e : Expr) : Arg := .named (l n) { name := w x, token := 0 } e
def new (c : String) (as : List Arg) : Expr := .postfix (l 0) (nm 1 c) [dot 2 "new", .call (l 9) as]
def instance_ (file : String) (as : List Arg) : Expr :=
  .postfix (l 0) (nm 1 "preload") [call 9 (path file), dot 11 "instantiate", .call (l 12) as]
def three := int 31 3

#guard go (instance_ "a.tscn" [set 30 "foe" (nm 31 "foe")]) = .a main
#guard go (instance_ "a.tscn" [.value (int 40), set 30 "foe" (nm 31 "foe"), set 32 "other" (.self (l 33))]) = .a main
#guard go (new "Main" [set 30 "other" (nm 31 "other"), set 32 "name" (nm 33 "nowhere")]) = .err [("undeclared", 33)]
#guard go (new "Main" [set 30 "other" (nm 31 "other")]) = .a main
#guard go (new "Label" [set 30 "text" (text 31 "a")]) = .a (eng "Label")
#guard go (instance_ "../dark.tscn" [set 30 "name" (text 31 "a")]) = .a node
#guard go (instance_ "a.tscn" [set 30 "foe" three]) = .err [("mismatch", 31)]
#guard go (instance_ "../dark.tscn" [set 30 "foe" (nm 31 "foe")]) = .err [("no_member", 30)]
#guard go (new "Main" [set 30 "nowhere" three]) = .err [("no_member", 30)]
#guard go (new "Main" [set 30 "f" three]) = .err [("not_writable", 30)]
#guard go (new "Main" [set 30 "other" (nm 31 "other"), set 32 "other" (nm 33 "other")]) = .err [("duplicate", 32)]
#guard go (.postfix (l 0) foe [dot 2 "duplicate", .call (l 9) [set 30 "other" (nm 31 "other")]]) = .err [("named_arg", 30)]

/-! ## The engine's own members (§6.2) -/

-- What a condition is worth as a constant is asked too, and a call on `self` is worth nothing.
#guard go (.ternary (l 0) [(int 1, .binary (l 2) (.postfix (l 3) (nm 4 "get_node") [call 5 (path "Head"), dot 6 "name"]) [(.equal, text 7 "a")])] (int 8)) = .a intT

#guard go (.postfix (l 0) foe [dot 2 "name"]) = .a (.builtin .stringName)
#guard go (.postfix (l 0) (nm 1 "label") [dot 2 "text"]) = .a strT
#guard go (.postfix (l 0) (nm 1 "label") [dot 2 "position"]) = .a v2
#guard go (m foe "duplicate" []) = .a enemy
#guard go (m foe "duplicate" [int 20 7]) = .a enemy
-- Without the script, and with flags that nobody knows here.
#guard go (m foe "duplicate" [int 20 3]) = .a (eng "Node2D")
#guard go (m (nm 1 "label") "duplicate" []) = .a (eng "Label")
#guard go (f "find_children" [text 20 "*", text 21 "Sprite2D"]) = .a (.array (eng "Sprite2D"))
#guard go (f "find_children" [text 20 "*", text 21 "Enemy"]) = .a (.array enemy)
-- No node, no class, and nothing said.
#guard go (f "find_children" [text 20 "*", text 21 "Texture2D"]) = .a (.array node)
#guard go (f "find_children" [text 20 "*", text 21 "x"]) = .a (.array node)
#guard go (f "find_children" [text 20 "*"]) = .a (.array node)
#guard go (m (nm 1 "Input") "is_action_pressed" [text 20 "jump"]) = .a (.builtin .bool)
#guard go (m (.postfix (l 1) (nm 3 "label") [dot 4 "text"]) "split" [text 20 ","]) = .a (.builtin .packedStringArray)

-- `try_`, where the engine says why there is nothing (§6.2 point 3)
#guard go (m (nm 1 "FileAccess") "open" [text 20 "a"]) = .a (.option (eng "FileAccess"))
#guard go (m (nm 1 "FileAccess") "try_open" [text 20 "a"]) = .a (.result (eng "FileAccess") error)
#guard go (m (nm 1 "FileAccess") "try_get_file_as_string" [text 20 "a"]) = .a (.result strT error)
#guard go (m (nm 1 "FileAccess") "try_open" []) = .err [("arg_count", 10)]
#guard go (m (nm 1 "FileAccess") "try_get_open_error" []) = .err [("no_member", 2)]
#guard go (m (nm 1 "FileAccess") "try_lock" []) = .err [("no_member", 2)]
-- What only the engine says of an array (03 §3.5.2 point 2)
#guard go (m (.array (l 1) [int 3]) "is_same_typed" [.array (l 20) [int 21]]) = .a (.builtin .bool)
#guard go (m (.array (l 1) [int 3]) "split" []) = .err [("no_member", 2)]

/-! ### How they are written -/

/-- The row that `label.x = v` asks for, and whether its code keeps the rules. -/
def writes (x : String) (t : View) : List String :=
  match memberAt 9 "Label" (w x) with
  | some (some (.engine k), .prop _ _ _ set index _) =>
    match (Check.Engine.setter k (w x) t set index).run view {} with
    | (.ok s, _) =>
      let code : Vals [s.on, s.type.ty] → W (Val .void) := s.form.run names .none
      let (program, why) := Sample.written code names (pure [])
      why.toList ++ ((CoreE.EProgram.print program).splitOn "\n").filterMap fun l =>
        if (l.splitOn "op[ask ").length == 2 then (l.splitOn "op[ask ")[1]? else none
    | _ => ["no setter"]
  | _ => ["no property"]

#guard (writes "text" strT).map (·.endsWith ".set_text](x_1, x_2) @ℓ,") = [true]
-- One of several that share a method, by its number.
#guard (writes "tint" v2).map (·.endsWith ".set_tint](x_1, 4, x_2) @ℓ,") = [true]
-- The setter is not in the API. The label is only lent for it.
#guard (writes "position" v2).map (fun l => (l.splitOn "](").headD "") = ["variant.of[Vector2]", "object.set"]

/-! ## Texts for names and paths -/

/-- The code of `e` converts a text when it runs. -/
def converts (e : Expr) (goal : Option View := none) : Bool :=
  let code : Vals [Rows.receiver names main.ty] → W (Val .void) := fun | .cons self .nil => fun w =>
    let cx := context view ⟨1, 4⟩ main (some ⟨_, self⟩)
    (nothing .void, ((cx.valueFor e.id (pure goal) (Walk.expr cx e)).run view { code := w }).code)
  ((CoreE.EProgram.print (Sample.written code names (pure [])).1).splitOn "text.").length != 1

#guard !converts (m (nm 1 "Input") "is_action_pressed" [text 20 "jump"])
#guard !converts (f "get_node" [text 20 "Head"])
#guard !converts (text 0 "a") (some (.option (.builtin .stringName)))
#guard converts (m (nm 1 "Input") "is_action_pressed" [.postfix (l 20) (nm 21 "label") [dot 22 "text"]])
#guard go (text 0 "a") (some (.option (.builtin .stringName))) = .a (.option (.builtin .stringName))
#guard go (text 0 "a") = .a strT

end Problems.Table.Engine
