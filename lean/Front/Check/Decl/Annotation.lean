module

public import Front.Check.Decl.Names

public section

/-
Annotations (§2.5), as far as their arguments do not matter: which go together, and what a
declaration has to be for them. The errors stand at the name of the annotation.

The parser reports what the tree alone shows: an annotation that the language does not have, or
on another kind of declaration, `@abstract` on what has a body, and the second one of a kind on
the class of a file.
-/

namespace Check
open Out Types
open Front (DeclView Decl)

section
variable {σ : Type}

/-! ## The annotations of a declaration -/

/-- The `i`-th annotation of `d`, at its name. -/
def noteAt (d : DeclId) (i : Nat) : Place := ⟨.body ⟨d, .annotation i⟩, .name 0⟩

/-- With their texts and numbers. -/
def notes (e : Decl) : J σ (List (String × NameId × Nat)) :=
  e.annotations.zipIdx.mapM fun (n, i) => return (← text n, n, i)

def misused (d : DeclId) (n : NameId) (i : Nat) (why : Misuse) (also : List Stand := []) : J σ Unit :=
  .refuse (.annotation n why) (noteAt d i) also

/-! ## Exports

The annotations that show a variable in the inspector, with the values that each can edit (engine
6b1d992 modules/gdscript/gdscript_parser.cpp:153-180, 4668-5005). -/

inductive Edits where
  /-- Whatever can be exported. -/
  | all
  | one (hint : UInt32) (kind : Builtin) (also : List Builtin := []) (variant : Bool := true)
  /-- A button calls what the variable has (§2.5, §7.1.1). -/
  | button

def exportName (s : String) : Bool := s.startsWith "export"

def exports : List (String × Edits) :=
  let flags (n : UInt32) : Edits := .one n .int [.float]
  let layers (name : String) (n : UInt32) := (s!"export_flags_{name}", flags n)
  [("export", .all), ("export_storage", .all), ("export_custom", .all),
   ("export_range", .one 1 .float [.int]), ("export_enum", .one 2 .int [.string, .stringName]),
   ("export_exp_easing", .one 4 .float [.int]), ("export_flags", flags 6),
   layers "2d_render" 7, layers "2d_physics" 8, layers "2d_navigation" 9, layers "3d_render" 10,
   layers "3d_physics" 11, layers "3d_navigation" 12, layers "avoidance" 37,
   ("export_file", .one 13 .string), ("export_dir", .one 14 .string), ("export_global_file", .one 15 .string),
   ("export_global_dir", .one 16 .string), ("export_file_path", .one 44 .string),
   ("export_multiline", .one 18 .string [.bareDict] false), ("export_placeholder", .one 20 .string),
   ("export_color_no_alpha", .one 21 .color), ("export_node_path", .one 26 .nodePath),
   ("export_tool_button", .button)]

/-- They stand alone, before the variables that they are for. -/
def groups : List String := ["export_category", "export_group", "export_subgroup"]

/-- What an editor of single values goes through: the elements of an array and the keys of a
dictionary. -/
def edited : Ty → Ty
  | .array t => t
  | .dict k _ => k
  | .builtin b => match b.elem? with | some x => .builtin x | none => .builtin b
  | t => t

/-- What can be called without an argument, at once (§2.5). -/
def isButton : Ty → Bool
  | .builtin .bareCallable => true
  | .func async req _ _ _ => !async && req.isEmpty
  | _ => false

def Edits.takes (x : Edits) (t : Ty) : Bool :=
  match x with
  | .all => true
  | .button => isButton t
  | .one _ kind also variant => match edited t with
    | .variant => variant && !(t matches .array _)
    | .builtin b => b == kind || also.contains b
    | _ => false

/-! ## Rules -/

/-- §2.5: each annotation once, one of the exports, and `@late` or `@onready`, but not both. The
error stands at the later one. A `@warning_ignore` can be one of the declaration and stand apart from it
(§1.4.1 item 1), and then it is not in `e`. So whoever has all of the file counts these
(`Front.Check.Program.Scripts.directives`). -/
def clash_2_5 (d : DeclId) (e : Decl) : J σ Unit := do
  let all ← notes e
  .each <| all.map fun (s, n, i) => do
    if s == "warning_ignore" then return
    let excludes (t : String) : Bool :=
      s == t || (exports.lookup s).isSome && (exports.lookup t).isSome ||
        s == "late" && t == "onready" || s == "onready" && t == "late"
    match (all.take i).find? fun (t, _, _) => excludes t with
    | some (_, _, j) => misused d n i .clash [.code (noteAt d j)]
    | none => return

/-- The class around `d`, or `d` itself if it is one, is below `Node`. -/
def inNode (d : DeclId) (e : Decl) : J σ Bool := do
  let c := if e.kind == .cls then d else e.parent.getD d
  below (← scopeEnv c) (.cls (.script c) ((← paramsAt c).map .param)) (.cls (.engine Front.Word.Node) [])

/-- §2.2.3, §2.5: what each needs of the declaration that it stands before. `@late` waits for a
value and has none, `@onready` has one and a node that gets ready. `@rpc`, `@parent` and `@owner`
are for nodes. -/
def fits_2_5 (d : DeclId) (e : Decl) : J σ Unit := do
  .each <| (← notes e).map fun (s, n, i) => do
    match s with
    | "late" => if e.init then misused d n i .value
    | "onready" => if !e.init then misused d n i .value else ofNode n i
    | "rpc" | "parent" | "owner" => ofNode n i
    | _ =>
      -- The parser knows the other names.
      if exportName s && (exports.lookup s).isNone && !groups.contains s then
        .refuse (.undeclared n) (noteAt d i)
where
  ofNode (n : NameId) (i : Nat) : J σ Unit := do if !(← inNode d e) then misused d n i .node

/-- §2.5: an export is for a type that its editor can show, and a button is in a file that runs in
the editor. -/
def edits_2_5 (d : DeclId) (e : Decl) : J σ Unit := do
  .each <| (← notes e).map fun (s, n, i) => do
    let some x := exports.lookup s | return
    if x matches .button then
      let top := (← around d).getLast?.getD d
      let isTool ← (do match ← decl? top with
        | some o => return o.annotations.contains (← .fact (.name "tool"))
        | none => return false : J σ Bool)
      if !isTool then misused d n i .tool
    match ← .item (.type d .value) with
    | none => .stop (.item (.type d .value))
    | some t => if !x.takes t.ty then misused d n i .type

/-- §2.2.3: a value that waits for the node writes over the one that the scene stores. -/
def onready_2_2_3 (d : DeclId) (e : Decl) : J σ Unit := do
  let all ← notes e
  if all.any fun (s, _, _) => (exports.lookup s).isSome then
    if let some (_, _, i) := all.find? (·.1 == "onready") then
      .report ⟨.onreadyExport, .code (noteAt d i), []⟩

end

end Check
