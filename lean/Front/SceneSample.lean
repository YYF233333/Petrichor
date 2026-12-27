module

public import Front.Sample

public section

/-
Two projects with scenes, as C++ would answer about them. Their sources are
tests/front/projects/scene and gaps.

`scene` has a script on the root of the main scene, another scene inside that with
some of its values replaced, a resource that two nodes share, an animation that
names a property, a connection, one autoload with a global name and one without,
and a scene that nobody uses. `MyCtrl` publishes the name `text` and stands on a
`Button`, whose class has it already, so the scene gets an error (§6.3.1).

In `gaps` the main scene has an instance of a scene that is not there.
-/

namespace Front.SceneSample
open Types Sample

/-! ## Files and declarations -/

def paths : List String :=
  ["", "res://game.pet", "res://main.pet", "res://my_ctrl.pet", "res://hud.tscn", "res://main.tscn", "res://music.tscn",
    "res://old.tscn"]

def game : DeclId := ⟨1, 0⟩
def main : DeclId := ⟨2, 0⟩
def hud : DeclId := ⟨2, 8⟩
def start : DeclId := ⟨2, 9⟩
def myCtrl : DeclId := ⟨3, 0⟩
def text : DeclId := ⟨3, 11⟩
def skin : DeclId := ⟨3, 12⟩
def align : DeclId := ⟨3, 13⟩
def side : DeclId := ⟨3, 14⟩

def prelude_ : List (DeclId × Decl) := shared.filter (·.1.file == 0)

def decls : List (DeclId × Decl) :=
  prelude_ ++
  [(game, { kind := .cls, parent := none, name := none }),
   (⟨1, 7⟩, { decl .var game "score" with typed := true, init := true }),
   (main, { kind := .cls, parent := none, name := some (nameOf "Main") }),
   (hud, { decl .const main "Hud" with init := true }),
   (start, { decl .var main "start" with init := true, annotations := [nameOf "onready"] }),
   (⟨2, 10⟩, { decl .func main "_on_pressed" with
      typed := true, body := true
      params := [{ name := some (nameOf "times"), typed := true, default := false, elided := false, rest := false }] }),
   (myCtrl, { kind := .cls, parent := none, name := some (nameOf "MyCtrl") }),
   (text, { decl .var myCtrl "text" with typed := true, annotations := [nameOf "export"] }),
   (skin, { decl .var myCtrl "skin" with typed := true, annotations := [nameOf "export"] }),
   (align, { decl .var myCtrl "align" with typed := true, init := true }),
   (side, { decl .var myCtrl "side" with typed := true, init := true })]

/-! ## The engine -/

def hostMembers : List ((HostRef × NameId) × (Option ClassRef × HostMember)) :=
  [((.cls (engine "BoxContainer"), nameOf "AlignmentMode"), (some (engine "BoxContainer"), .enum_ false)),
   ((.cls (engine "BoxContainer"), nameOf "ALIGNMENT_BEGIN"),
     (some (engine "BoxContainer"),
       .const (.enum_ (.engine (some (nameOf "BoxContainer")) (nameOf "AlignmentMode")) []) (some (.int 0)))),
   ((.cls (engine "Button"), nameOf "text"),
     (some (engine "Button"), .prop (.builtin .string) (some (.builtin .string)) (some ⟨nameOf "get_text", []⟩)
       (some ⟨nameOf "set_text", [none]⟩) none)),
   -- Of a class above.
   ((.cls (engine "Button"), nameOf "pressed"), (some (engine "BaseButton"), .signal (.signal default []))),
   ((.cls (engine "Button"), nameOf "add_child"),
     (some (engine "Node"), .method
       { params :=
           [{ name := nameOf "node", type := .cls (engine "Node") [] },
            { name := nameOf "force_readable_name", type := .builtin .bool, default := some (.bool false) },
            { name := nameOf "internal", type := .enum_ (.engine (some (nameOf "Node")) (nameOf "InternalMode")) []
              default := some (.enum_ (.engine (some (nameOf "Node")) (nameOf "InternalMode")) 0) }]
         result := .void, hash := 3863233950 }))]

def hostEnums : List ((Option NameId × NameId) × HostEnum) :=
  [((some (nameOf "BoxContainer"), nameOf "AlignmentMode"),
     ⟨[(nameOf "ALIGNMENT_BEGIN", 0), (nameOf "ALIGNMENT_CENTER", 1), (nameOf "ALIGNMENT_END", 2)], false, true⟩),
   ((some (nameOf "Node"), nameOf "InternalMode"),
     ⟨[(nameOf "INTERNAL_MODE_DISABLED", 0), (nameOf "INTERNAL_MODE_FRONT", 1), (nameOf "INTERNAL_MODE_BACK", 2)], false, true⟩),
   ((none, nameOf "Side"),
     ⟨[(nameOf "SIDE_LEFT", 0), (nameOf "SIDE_TOP", 1), (nameOf "SIDE_RIGHT", 2), (nameOf "SIDE_BOTTOM", 3)], false, true⟩)]

/-- What `BoxContainer` declares itself, by the texts. -/
def boxNames : List NameId :=
  ["ALIGNMENT_BEGIN", "ALIGNMENT_CENTER", "ALIGNMENT_END", "AlignmentMode", "add_spacer", "alignment", "get_alignment",
    "is_reverse_sort", "is_vertical", "reverse_sort", "set_alignment", "set_reverse_sort", "set_vertical", "vertical"].map nameOf

def vector2 : HostBuiltin :=
  let new (ps : List (String × Builtin)) : HostFunc :=
    { params := ps.map fun (n, t) => { name := nameOf n, type := .builtin t }, result := .builtin .vector2 }
  { create := [new [], new [("from", .vector2)], new [("from", .vector2i)], new [("x", .float), ("y", .float)]]
    index := some (.builtin .float), single := true }

/-! ## The scenes -/

def ofScript (native : String) (d : DeclId) : NodeClass := ⟨nameOf native, some (.script d)⟩
def ofEngine (native : String) : NodeClass := ⟨nameOf native, none⟩

/-- What the file writes itself. -/
def own (values : List (String × ConstVal)) : List SavedValue := values.map fun (n, v) => ⟨n, v, true⟩
def inner (values : List (String × ConstVal)) : List SavedValue := values.map fun (n, v) => ⟨n, v, false⟩

/-- hud.tscn as it opens. -/
def hudSaved : Saved where
  objects :=
    [⟨some ".", ofEngine "VBoxContainer", none, none, true, true, none, [], {}⟩,
     ⟨some "Start", ofScript "Button" myCtrl, some 0, some 0, true, true, none, own [("text", .int 3), ("skin", .object 3)], {}⟩,
     ⟨some "Quit", ofScript "Button" myCtrl, some 0, some 0, true, true, none, own [("text", .int 1), ("skin", .object 3)], {}⟩,
     ⟨none, ofEngine "StyleBoxFlat", none, none, true, true, none, own [("bg_color", .value .color)], {}⟩]
  connections := []
  uses := []
  partial_ := false
  role := .used

/-- main.tscn as it opens, with the nodes of hud.tscn. It says where the root of the
instance stands and puts one value in the place of another. -/
def mainSaved : Saved where
  objects :=
    [⟨some ".", ofScript "Node2D" main, none, none, true, true, none, [], {}⟩,
     ⟨some "Menu", ofEngine "VBoxContainer", some 0, some 0, false, true, none, [], {}⟩,
     -- hud.tscn stores 3, and main.tscn puts 5 in its place.
     ⟨some "Menu/Start", ofScript "Button" myCtrl, some 1, some 1, false, false, none,
       own [("text", .int 5)] ++ inner [("skin", .object 5)], {}⟩,
     ⟨some "Menu/Quit", ofScript "Button" myCtrl, some 1, some 1, false, false, none,
       inner [("text", .int 1), ("skin", .object 5)], {}⟩,
     ⟨some "Anim", ofEngine "AnimationPlayer", some 0, some 0, true, true, none,
       own [("unique_name_in_owner", .bool true), ("libraries/", .object 6)], {}⟩,
     ⟨none, ofEngine "StyleBoxFlat", none, none, false, false, none, inner [("bg_color", .value .color)], {}⟩,
     ⟨none, ofEngine "AnimationLibrary", none, none, true, true, none,
       own [("_data", .dict none [(.stringName "fade", .object 7)])], {}⟩,
     ⟨none, ofEngine "Animation", none, none, true, true, none,
       own [("length", .float 0x3FE0000000000000), ("tracks/0/type", .string "value"),
        ("tracks/0/path", .nodePath "Menu/Start:text"),
        ("tracks/0/keys", .dict none
          [(.string "times", .value .packedFloat32Array), (.string "transitions", .value .packedFloat32Array),
           (.string "update", .int 1), (.string "values", .array none [.int 1])])], {}⟩]
  -- What the engine takes where the file writes no flags: CONNECT_PERSIST.
  connections := [⟨2, "pressed", some 0, "_on_pressed", 2, 0, [.int 2], true⟩]
  uses := [⟨some 2, .property, "text", [], true⟩]
  partial_ := false
  role := .entry

/-- A scene of one node, without a script. -/
def single (native : String) (role : SavedRole) : Saved :=
  ⟨[⟨some ".", ofEngine native, none, none, true, true, none, [], {}⟩], [], [], false, role⟩

/-- What a path leads to from the nodes that run a class. -/
def nodes : List ((DeclId × String) × Nodes) :=
  [((main, "Menu/Start"), ⟨[ofScript "Button" myCtrl], [], false⟩),
   ((main, "%Anim"), ⟨[ofEngine "AnimationPlayer"], [], false⟩),
   ((main, "/root/Game"), ⟨[ofScript "Node" game], [], false⟩),
   ((main, "Menu/Nope"), ⟨[], [5], false⟩),
   ((myCtrl, ".."), ⟨[ofEngine "VBoxContainer"], [], false⟩),
   -- `Anim` is unique in main.tscn, and what owns `Start` is the root of hud.tscn.
   ((myCtrl, "%Anim"), ⟨[], [4, 5], false⟩),
   -- It leaves hud.tscn, which nobody opens by itself.
   ((myCtrl, "../../Anim"), ⟨[ofEngine "AnimationPlayer"], [], true⟩)]

/-! ## The answers -/

def root (c : NodeClass) : Resource := .scene (some (c.script.getD (.engine c.native)))

def files : List (String × Resource) :=
  [("res://game.pet", .script (.script game)), ("res://main.pet", .script (.script main)),
   ("res://my_ctrl.pet", .script (.script myCtrl)), ("res://hud.tscn", root (ofEngine "VBoxContainer")),
   ("res://main.tscn", root (ofScript "Node2D" main)), ("res://music.tscn", root (ofEngine "AudioStreamPlayer")),
   ("res://old.tscn", root (ofEngine "Node2D"))]

def facts : (f : Fact) → f.Ans
  | .path f => paths.getD f.toNat ""
  -- The prelude, three classes of files; two types of the prelude.
  | .counts => ⟨8, 4⟩
  | .global n =>
    if n = nameOf "Main" then [.decl main]
    else if n = nameOf "MyCtrl" then [.decl myCtrl]
    else if n = nameOf "ConversionError" then [.decl conversionError]
    else if n = nameOf "CancelReason" then [.decl cancelReason]
    else if n = nameOf "Game" then [.autoload (some (.script game))]
    else if n = nameOf "Side" then [.enum_ false]
    else if n = nameOf "SIDE_LEFT" then [.const (.enum_ (.engine none (nameOf "Side")) []) (some 0)]
    else if (hosts.lookup (.engine n)).isSome then [.host (.engine n)]
    else []
  | .hostNames c => if c = engine "BoxContainer" then boxNames else []
  | .hostMember h n => hostMembers.lookup (h, n)
  | .hostEnum o n => hostEnums.lookup (o, n)
  | .builtin b => if b = .vector2 then vector2 else default
  | .operators unary op l =>
    if l ≠ .vector2 then []
    else if unary then if op = SyntaxKinds.UnaryOp.negate.code then [(none, .builtin .vector2)] else []
    else if op = SyntaxKinds.BinaryOp.multiply.code then
      [.int, .float, .vector2, .transform2D].map fun r => (some (.builtin r), .builtin .vector2)
    else []
  | .resource _ path =>
    -- Every file here is in the folder `res://`, from which `load` starts too.
    (files.lookup (if path.startsWith "res://" then path else "res://" ++ path)).getD .missing
  | .nodes c path => match c with
    | .script d => (nodes.lookup (d, path)).getD default
    | _ => default
  | .sharers c leaf => if c = myCtrl ∧ leaf = "skin" then [4, 5] else []
  | .saved f => [none, none, none, none, some hudSaved, some mainSaved, some (single "AudioStreamPlayer" .entry),
      some (single "Node2D" .alone)].getD f.toNat none
  | .autoloads => [⟨"Game", .script (.script game), true⟩, ⟨"Music", root (ofEngine "AudioStreamPlayer"), false⟩]
  | f => Sample.facts decls f

/-- What there is, and questions to which the answer is that there is nothing. -/
def seen : Seen :=
  { Sample.seen decls with
    globals := ["Main", "MyCtrl", "ConversionError", "CancelReason", "Game", "Side", "SIDE_LEFT", "score"].map nameOf ++
      hosts.filterMap fun
        | (.engine n, _) => some n
        | _ => none
    members := hostMembers.map (·.1) ++ [(.cls (engine "Control"), nameOf "text")]
    resources := [(some 2, "hud.tscn"), (none, "hud.tscn"), (none, "res://gone.tscn")] ++
      files.map fun (p, _) => (none, p) }

def further : List Fact :=
  (List.range paths.length).map (.path ·.toUInt32) ++ [.hostNames (engine "BoxContainer"), .hostNames (engine "VBoxContainer")] ++
  hostEnums.map (fun ((o, n), _) => .hostEnum o n) ++
  [.builtin .vector2, .operators false SyntaxKinds.BinaryOp.multiply.code .vector2,
    .operators true SyntaxKinds.UnaryOp.negate.code .vector2, .operators false SyntaxKinds.BinaryOp.and.code .vector2] ++
  nodes.map (fun ((d, p), _) => .nodes (.script d) p) ++ [.sharers myCtrl "skin", .sharers myCtrl "text"] ++
  [4, 5, 6, 7].map .saved ++ [.autoloads]

/-! ## `gaps` -/

namespace Gaps

def paths : List String := ["", "res://main.pet", "res://main.tscn"]
def main : DeclId := ⟨1, 0⟩
def gone : DeclId := ⟨1, 7⟩

def decls : List (DeclId × Decl) :=
  prelude_ ++
  [(main, { kind := .cls, parent := none, name := some (nameOf "Main") }),
   (gone, { decl .var main "gone" with init := true })]

/-- Without the instance, of which nothing is known. -/
def saved : Saved := ⟨[⟨some ".", ofScript "Node" main, none, none, true, true, none, [], {}⟩], [], [], true, .entry⟩

def facts : (f : Fact) → f.Ans
  | .path f => paths.getD f.toNat ""
  | .counts => ⟨4, 4⟩
  | .global n => if n = nameOf "Main" then [.decl main] else if n = nameOf "Base" then [] else Sample.facts decls (.global n)
  | .resource _ path =>
    if path = "res://main.pet" then .script (.script main) else if path = "res://main.tscn" then root (ofScript "Node" main)
    else .missing
  | .nodes c path => if c = .script main ∧ (path = "Gone" ∨ path = "Other") then ⟨[], [], true⟩ else default
  | .saved f => if f = 2 then some saved else none
  | f => Sample.facts decls f

def seen : Seen :=
  { Sample.seen decls with resources := [(none, "res://gone.tscn"), (none, "res://main.tscn"), (none, "res://main.pet")] }

def further : List Fact :=
  (List.range paths.length).map (.path ·.toUInt32) ++
  [.hostEnum (some (nameOf "Node")) (nameOf "ProcessMode"), .nodes (.script main) "Gone", .nodes (.script main) "Other",
    .saved 2, .autoloads]

end Gaps
end Front.SceneSample
