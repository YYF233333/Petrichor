module

public import Front.Check.Program.Notes
import Front.Check.Decl.Host
import Front.Check.Required

public section

/-
How the inspector shows the exported variables of a class, and how scenes store them (§6.5): the rows `property` of its
program.

As GDScript does it, so that scenes and the inspector take both alike (engine 6b1d992, modules/gdscript/gdscript_parser.cpp:153-180
and 4604-5130, gdscript_compiler.cpp:2872-2908 and 2958-2976; the numbers are those of core/object/property_info.h).
-/

namespace Front.Check.Program
open Types Out Syntax

/-- A button only calls what it has, and its name is open to nobody (§6.3.1). -/
def isExport (name : String) : Bool := (Check.exports.lookup name).any fun x => !(x matches .button)

/-- The engine's classes from `c` upwards, up to `n`. -/
def engineAbove (v : DeclView) : Nat → ClassRef → List String
  | 0, _ => []
  | n + 1, .script d => engineAbove v n (v.item (.cls d)).says.base.cls
  | n + 1, .engine c => v.text c :: match (v.fact (.hostClass (.engine c))).bind (·.base) with
    | some b => engineAbove v n b
    | none => []

namespace Exports

/-- `PropertyUsageFlags` -/
def storage : UInt32 := 2
def standard : UInt32 := 6
def category : UInt32 := 128
def group : UInt32 := 64
def subgroup : UInt32 := 256
def ofScript : UInt32 := 4096
def classIsEnum : UInt32 := 65536

abbrev Cases := Array (String × Int64)

structure Shown where
  usage : UInt32 := standard
  hint  : UInt32 := 0
  text  : String := ""
  kind  : Option UInt32 := none
  className : String := ""
  parts : Array (String × Cases) := #[]
  numbers : Array UInt64 := #[]

def Shown.property (owner name : String) (x : Shown) : CoreK.HostProperty :=
  { owner, name, usage := x.usage ||| ofScript, hint := x.hint, text := x.text,
    kind := x.kind, className := x.className, parts := x.parts, numbers := x.numbers }

/-! ## A plain `@export` -/

/-- The name by which the inspector knows a class: its own if it is one of the engine or has a `class_name`, and else that of
the nearest class above it which has one (gdscript_parser.cpp:4605-4661). `n` classes are looked at, at most. -/
def globalName (v : DeclView) : Nat → ClassRef → Option String
  | _, .engine c => some (v.text c)
  | 0, .script _ => none
  | n + 1, .script d => match v.decl? d with
    | some { parent := none, name := some x, .. } => some (v.text x)
    | _ => globalName v n (v.item (.cls d)).says.base.cls

def enumName (v : DeclView) : EnumRef → String
  | .engine o n => ".".intercalate ((o.toList ++ [n]).map v.text)
  | .script d =>
    let file := ((v.decl? ⟨d.file, 0⟩).bind (·.name)).map v.text |>.getD (v.fact (.path d.file))
    file ++ "." ++ v.pathText d

def casesOf (v : DeclView) : EnumRef → Cases
  | .engine o n => ((v.fact (.hostEnum o n)).toList.flatMap (·.cases)).toArray.map fun (x, i) => (v.text x, i)
  | .script d => (((Check.Read.numbers d).run v ()).1.toOption.getD []).toArray

/-- A scalar or a direct container item. Storage hints use its name, inspector hints its kind. -/
structure ItemHint where
  kind : UInt32
  name : String
  hint : UInt32 := 0
  cases : Cases := #[]

def itemHint (v : DeclView) (t : Ty) : ItemHint :=
  match t.peel.2 with
  | .cls c _ =>
    let bound := v.classDepth c + 1
    let hint := if (engineAbove v bound c).contains "Node" then 34 else 17
    { kind := 24, name := (globalName v bound c).getD "", hint }
  | .packedScene _ => { kind := 24, name := "PackedScene", hint := 17 }
  | .enum_ e _ => { kind := 2, name := enumName v e, hint := 2, cases := casesOf v e }
  | .array _ => { kind := 28, name := "Array" }
  | .dict .. => { kind := 27, name := "Dictionary" }
  | .builtin b => { kind := (Check.Folding.kindId b).toInt.toNat.toUInt32, name := builtinText b }
  | _ => { kind := 0, name := "Variant" }

def ItemHint.part (i : ItemHint) : String × Cases :=
  let hint := if i.hint == 0 then "" else s!"/{i.hint}"
  (s!"{i.kind}{hint}:" ++ (if i.kind == 24 then i.name else ""), i.cases)

/-- PackedScene needs node hints even without an inspector (§6.5.1.4,
6b1d992 scene/resources/packed_scene.cpp:970-1060). -/
def container (v : DeclView) (store : Bool) (items : List Ty) : Shown :=
  let items := items.map (itemHint v)
  if store && !items.any (·.hint == 34) then
    { usage := storage, hint := if items.length == 1 then 31 else 38, text := ";".intercalate (items.map (·.name)) }
  else
    { usage := if store then storage else standard, hint := 23, parts := items.toArray.map ItemHint.part }

def plain (v : DeclView) (store : Bool) (t : Ty) : Shown :=
  let usage := if store then storage else standard
  match t with
  | .array .variant => { usage }
  | .array u => container v store [u]
  | .dict k u => container v store [k, u]
  | .builtin b => match b.elem? with
    | some u => if store then { usage } else container v false [.builtin u]
    | none => { usage }
  | .enum_ e _ =>
    let usage := usage ||| classIsEnum
    let className := enumName v e
    if store then { usage, className } else { usage, className, hint := 2, parts := #[("", casesOf v e)] }
  | .cls .. | .packedScene _ | .option (.cls ..) | .option (.packedScene _) =>
    let item := itemHint v t
    if store && item.hint != 34 then { usage } else { usage, hint := item.hint, text := item.name }
  | _ => { usage }

/-! ## The others -/

def rangeNumber : ConstVal → Option UInt64
  | .float bits => some bits
  | .int n | .enum_ _ n => some (Float.ofInt n.toInt).toBits
  | _ => none

def flags : ConstVal → Option UInt32
  | .int n | .enum_ _ n => some n.toUInt64.toUInt32
  | _ => none

/-- GDScript keeps the declared scalar kind, but writes the annotation's kind
inside an array hint and for a Variant (6b1d992 gdscript_parser.cpp:4750-5002). -/
def single (t : Ty) (name : String) (hint : UInt32) (kind : Builtin) (text : String) (numbers : Array UInt64) : Shown :=
  let kind := match name, Check.edited t with
    | "export_range", .builtin b | "export_enum", .builtin b | "export_multiline", .builtin b => b
    | _, _ => kind
  let id := (Check.Folding.kindId kind).toInt.toNat.toUInt32
  if t matches .variant then { kind := some id, hint, text, numbers }
  else if (t matches .array _) || (match t with | .builtin b => b.elem?.isSome | _ => false) then
    { hint := 23, parts := #[(s!"{id}/{hint}:", #[])], text, numbers }
  else { hint, text, numbers }

def shown (v : DeclView) (name : String) (args : List ConstVal) : Option (Ty → Shown) := do
  match name, args with
  | "export", _ => return plain v false
  | "export_storage", _ => return plain v true
  | "export_custom", hint :: .string text :: usage =>
    let usage ← match usage with
      | [] => some standard
      | x :: _ => flags x
    let hint ← flags hint
    return fun t =>
      let className := match t with | .enum_ e _ => enumName v e | _ => ""
      { usage, hint, text, className }
  | _, _ =>
    let .one hint kind .. ← Check.exports.lookup name | none
    let numbers := args.filterMap rangeNumber
    let text := ",".intercalate (args.filterMap fun | .string s => some s | _ => none)
    return fun t => single t name hint kind text numbers.toArray

/-! ## Those of a class -/

/-- An annotation that says how something is shown: the declaration in whose scope it stands, and its number there. -/
structure Note where
  owner : DeclId
  i     : Nat
  name  : NameId
  tree  : Annotation
  /-- Its number in the file, or that of the variable. -/
  node  : UInt32

def Note.args (a : Note) : List Expr := match a.tree with | .mk _ _ _ args => args

def Note.body (a : Note) : (b : BodyId) × b.role.Tree := ⟨⟨a.owner, .annotation a.i⟩, a.tree⟩

/-- The one that exports the variable `m`, and nothing for any other declaration. -/
def ofVariable (v : DeclView) (m : Made) : Option Note :=
  if m.decl.kind != .var || m.decl.static then none else m.bodies.findSome? fun
    | { role := .annotation i, tree := tree@(.mk _ (some n) _ _), .. } =>
      if isExport (v.text n.name) then some { owner := m.id, i, name := n.name, tree, node := m.node } else none
    | _ => none

/-- The groups of variables, which stand among the members of the class that owns them. -/
def headings (v : DeclView) (script : Script) (nodes : Array Raw) : List Note :=
  (Scripts.amongMembers v script nodes).filterMap fun (d, n, note) => do
    if !Grammar.exportGroups.contains (v.text n) then none
    return { owner := d, i := 0, name := n, tree := ← Annotation.ofRaw? note.alone, node := note.loc.id }

/-- What the arguments are worth. None where something is wrong with them, which the check of the annotations says. -/
def Note.values (v : DeclView) (a : Note) : Option (List ConstVal) :=
  match argued v ⟨a.owner, .annotation a.i⟩ a.name a.args with
  | (.ok xs, ds) => if ds.any (·.isError) then none else some xs
  | (.error _, _) => none

/-- The row of a heading, in the class `owner`. -/
def Note.heading (v : DeclView) (owner : String) (a : Note) : Option ExportRow := do
  let usage := match v.text a.name with
    | "export_category" => category
    | "export_group" => group
    | _ => subgroup
  match ← a.values v with
  | [.string name] => some { owner, name, usage, hint := 0, text := "" }
  | [.string name, .string prefix_] => some { owner, name, usage, hint := 0, text := prefix_ }
  | _ => none

def written (v : DeclView) (fallback : DeclId → ConstVal) (d : DeclId) (e : Expr) (t : View) : ConstVal :=
  let e := e.grouped
  let result := Check.inside v ⟨d, .init⟩ (fun c => c.initial (pure t) e) fun c => do
    return match ← Check.Constant.taken c e.id (← Check.Constant.expr c (some fallback) e) with
      | .ok (_, x) => Check.Constant.kept x
      | .error _ => .later
  result.1.toOption.getD .later

/-- Share repeated reads, e.g. a chain of X + X starting at a load-time constant.
A well-founded chain cannot have more steps than declarations. -/
def defaultsOf (s : Scripts) (v : DeclView) : DeclId → ConstVal :=
  let sources := s.made.filter fun _ m => m.decl.init && (m.decl.kind matches .field | .const)
  let all := Thunk.mk fun _ => build sources sources.size
  fun d => lookup all.get d
where
  lookup (all : Std.HashMap DeclId (Thunk ConstVal)) (d : DeclId) : ConstVal :=
    ((all.get? d).map (·.get)).getD .later
  build (sources : Std.HashMap DeclId Made) : Nat → Std.HashMap DeclId (Thunk ConstVal)
    | 0 => {}
    | n + 1 =>
      let next := Thunk.mk fun _ => build sources n
      sources.map fun d m => Thunk.mk fun _ =>
        let known := match v.item (.const d) with | .value x => x | _ => .later
        if Check.Folding.complete true known then known else
          match m.init?, v.item (.type d .value) with
          | some e, some t => written v (fun f => lookup next.get f) d e t
          | _, _ => .later

/-- A missing struct can take a default from a field. A written initializer, even
one that only runs in the game, supersedes those defaults (§6.5.2, §7.1.1). -/
def initial (v : DeclView) (fallback : DeclId → ConstVal) (m : Made) (t : View) : Option ConstVal :=
  match Check.firstValue v m.id, m.init? with
  | .ok .written, some e => some (written v fallback m.id e t)
  | .ok .default, _ =>
    if t matches .struct_ .. then none else
    some (((Check.Constant.enumDomain.run v {}).1.toOption.bind fun domain =>
      (Check.Folding.defaultValue domain `initial t.ty).toOption).getD .later)
  | .ok .missing, _ => none
  | _, _ => some .later

def leaf (v : DeclView) (fallback : DeclId → ConstVal) : Option ConstVal → List (Nat × DeclId) → ConstVal
  | some (.fields _ vs), (i, _) :: fs => leaf v fallback vs[i]? fs
  | none, (_, f) :: fs =>
    let value := if (v.decl? f).any (·.init) then some (fallback f) else none
    leaf v fallback value fs
  | some x, [] => if Check.Folding.complete true x then x else .later
  | _, _ => .later

end Exports

/-- The rows in source order, including each struct leaf in field order. -/
def exportsOf (fallback : DeclId → ConstVal) (v : DeclView) (owner : TypeName) (d : DeclId) (made : List Made) (headings : List Exports.Note) :
    List ExportRow :=
  let owner := (Sym.of owner .self).text
  let generic := !(v.scopeIds d).isEmpty
  let member (m : Made) : Option (UInt32 × List ExportRow) := do
    guard (m.decl.parent == some d && m.decl.kind == .var && !m.decl.static)
    let name := v.text (← m.decl.name)
    let some a := Exports.ofVariable v m | do
      guard (m.decl.annotations.contains (v.name "reflect"))
      return (m.node, [{ owner, name, usage := Exports.ofScript, hint := 0, text := none }])
    let t ← v.item (.type m.id .value)
    let showType ← Exports.shown v (v.text a.name) (← a.values v)
    let .ok leaves := ((Check.exportLeaves name t).run v ()).1 | none
    let value := Exports.initial v fallback m t
    let rows := leaves.map fun (name, type, fields) =>
      let property := fun t => (showType t).property owner name
      { toHostProperty := property type.ty, type, initial := Exports.leaf v fallback value fields,
        specialize := if generic then some property else none : ExportRow }
    return (m.node, rows)
  let groups := headings.filterMap fun a => do
    guard (a.owner == d)
    return (a.node, [← a.heading v owner])
  let rows := (made.filterMap member ++ groups).mergeSort (·.1 ≤ ·.1)
  let path := v.fact (.path d.file)
  let title := ((v.decl? d).bind (·.name)).map v.text |>.getD ((path.splitOn "/").getLast?.getD path)
  let category : ExportRow := { owner, name := title, usage := Exports.category, hint := 0, text := path }
  category :: rows.flatMap (·.2)

end Front.Check.Program
