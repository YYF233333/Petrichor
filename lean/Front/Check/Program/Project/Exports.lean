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

/-- The usage, the hint and its text. -/
structure Shown where
  usage : UInt32 := standard
  hint  : UInt32 := 0
  text  : Option String := some ""

/-! ## A plain `@export` -/

/-- The name by which the inspector knows a class: its own if it is one of the engine or has a `class_name`, and else that of
the nearest class above it which has one (gdscript_parser.cpp:4605-4661). `n` classes are looked at, at most. -/
def globalName (v : DeclView) : Nat → ClassRef → Option String
  | _, .engine c => some (v.text c)
  | 0, .script _ => none
  | n + 1, .script d => match v.decl? d with
    | some { parent := none, name := some x, .. } => some (v.text x)
    | _ => globalName v n (v.item (.cls d)).says.base.cls

def objectHint (v : DeclView) : Ty → Option Shown
  | .packedScene _ => some { hint := 17, text := v.text Word.PackedScene }
  | .cls c _ =>
    let bound := v.classDepth c + 1
    let above := engineAbove v bound c
    let hint? : Option UInt32 := if above.contains "Resource" then some 17 else if above.contains "Node" then some 34 else none
    hint?.bind fun hint => (globalName v bound c).map fun text => { hint, text }
  | .option t => objectHint v t
  | _ => none

/-- Godot 6b1d992, modules/gdscript/gdscript_parser.cpp:4874-4956,4991-5002. An object needs
its class name even inside a container. The engine supplies the label text for enums. -/
def container (v : DeclView) (items : List Ty) : Option Shown := do
  if items.all (fun t => match t with
      | .builtin _ | .variant | .array _ | .dict .. => true
      | .enum_ (.script d) [] => v.hier.isPlainEnum (.script d)
      | _ => false) then
    return { hint := 23, text := none }
  let parts ← items.mapM fun
    | .builtin b => some s!"{Check.Folding.kindId b}:"
    | .variant => some "0:"
    | .array _ => some s!"{Check.Folding.kindId .bareArray}:"
    | .dict .. => some s!"{Check.Folding.kindId .bareDict}:"
    | t => do
      let item ← objectHint v t
      return s!"24/{item.hint}:{← item.text}"
  return { hint := 23, text := ";".intercalate parts }

/-- A nullable value other than an object needs a Variant property (§6.5.1 point 4). -/
def plain (v : DeclView) : Ty → Option Shown
  | .variant => some {}
  | .enum_ (.script d) [] => do
    guard (v.hier.isPlainEnum (.script d))
    return { usage := standard ||| classIsEnum, hint := 2, text := none }
  | .array t => container v [t]
  | .dict k t => container v [k, t]
  | .builtin b => if b.elem?.isSome then none else some {}
  | .option (.builtin _) | .option (.enum_ _ []) => some {}
  | t => objectHint v t

/-! ## The others -/

/-- The number of the hint that an annotation stands for, and the types that the engine keeps under it. It shows an `int` that
is marked for a `float`, and the other way round, as the type of the annotation, which our rows cannot say. -/
def hints : List (String × UInt32 × List Builtin) :=
  let layers (name : String) (n : UInt32) := (s!"export_flags_{name}", n, [Builtin.int])
  [("export_range", 1, [.int, .float]), ("export_enum", 2, [.int, .string, .stringName]), ("export_exp_easing", 4, [.float]),
   ("export_flags", 6, [.int]), layers "2d_render" 7, layers "2d_physics" 8, layers "2d_navigation" 9, layers "3d_render" 10,
   layers "3d_physics" 11, layers "3d_navigation" 12, layers "avoidance" 37,
   ("export_file", 13, [.string]), ("export_dir", 14, [.string]), ("export_global_file", 15, [.string]),
   ("export_global_dir", 16, [.string]), ("export_file_path", 44, [.string]), ("export_multiline", 18, [.string]),
   ("export_placeholder", 20, [.string]), ("export_color_no_alpha", 21, [.color]), ("export_node_path", 26, [.nodePath])]

/-- A number as the engine puts it into a text: 14 places behind the point, one less for each digit of the whole part after the
first, and no zeros at the end but for one behind the point. `Meaning.floatText` is the rule for the language (§6.4.2). -/
def numberText (x : Float) : Option String :=
  if !x.isFinite then none else
  let size := x.abs
  let whole := size.floor
  let digits := (toString whole.toUInt64).length
  -- Behind that the parts of a number are no longer exact.
  if digits > 14 then none else
  let places := 15 - digits
  let scale := 10 ^ places
  let part := ((size - whole) * scale.toFloat).round.toUInt64.toNat
  let all := whole.toUInt64.toNat * scale + part
  let behind := toString (all % scale)
  let behind := (List.replicate (places - behind.length) '0' ++ behind.toList).reverse.dropWhile (· == '0')
  some s!"{if x < 0 then "-" else ""}{all / scale}.{if behind.isEmpty then "0" else String.ofList behind.reverse}"

#guard [0, 100, 0.05, 1e-3, -0.1, 0.3, 12.5, 1234567.891].map numberText ==
  ["0.0", "100.0", "0.05", "0.001", "-0.1", "0.3", "12.5", "1234567.891"].map some

def whole : ConstVal → Option Int
  | .int n | .enum_ _ n => some n.toInt
  | _ => none

/-- Numbers stand only in a range, which takes them as `float`. -/
def argText : ConstVal → Option String
  | .string s => some s
  | .float bits => numberText (.ofBits bits)
  | x => (whole x).bind fun n => numberText (.ofInt n)

def flags (x : ConstVal) : Option UInt32 := (whole x).bind fun n => if 0 ≤ n && n < 4294967296 then some n.toNat.toUInt32 else none

/-- How a variable of the type `t` is shown that the annotation `name` exports, with these arguments. None where that is not
worked out yet. -/
def shown (v : DeclView) (t : Ty) (name : String) (args : List ConstVal) : Option Shown := do
  match name, args with
  | "export", _ => plain v t
  -- Only stored, whatever a plain export would say.
  | "export_storage", _ => (plain v t).map fun _ => { usage := storage }
  | "export_custom", hint :: .string text :: usage =>
    let usage ← match usage with
      | [] => some standard
      | x :: _ => flags x
    -- Such a row is a heading for the host, and no variable.
    if usage &&& (category ||| group ||| subgroup) != 0 then none
    (plain v t).bind fun _ => return { usage, hint := ← flags hint, text }
  | _, _ =>
    let (hint, ts) ← hints.lookup name
    let .builtin b := t | none
    if !ts.contains b then none
    return { hint, text := ",".intercalate (← args.mapM argText) }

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

/-- The rows of the class `d` with the name `owner`, in the order of the source, and the exported variables whose rows are not
worked out yet. `made` and `headings` are those of its file. -/
def exportsOf (fallback : DeclId → ConstVal) (v : DeclView) (owner : TypeName) (d : DeclId) (made : List Made) (headings : List Exports.Note) :
    List ExportRow × List DeclId :=
  let owner := (Sym.of owner .self).text
  let own := made.filterMap fun m => if m.decl.parent == some d then (Exports.ofVariable v m).map (m, ·) else none
  let row (m : Made) (a : Exports.Note) : Option (Except DeclId (List ExportRow)) := do
    let e ← v.decl? a.owner
    let (n, t) := (← e.name, ← v.item (.type a.owner .value))
    let args ← a.values v
    let .ok leaves := ((Check.exportLeaves (v.text n) t).run v ()).1 | none
    let value := Exports.initial v fallback m t
    return leaves.mapM fun (name, type, fields) => do
      let some x := Exports.shown v type.ty (v.text a.name) args | throw a.owner
      return { owner, name, usage := x.usage ||| Exports.ofScript, hint := x.hint, text := x.text,
               type, initial := Exports.leaf v fallback value fields }
  let reflected := made.filterMap fun m => do
    guard (m.decl.parent == some d && m.decl.kind == .var && !m.decl.static && m.decl.annotations.contains (v.name "reflect"))
    guard (Exports.ofVariable v m).isNone
    let name := v.text (← m.decl.name)
    let x : ExportRow := { owner, name, usage := Exports.ofScript, hint := 0, text := none }
    return (m.node, some (.ok [x]))
  let rows := reflected ++ own.map (fun (m, a) => (a.node, row m a)) ++
    (headings.filter (·.owner == d)).map fun a => (a.node, (a.heading v owner).map fun h => .ok [h])
  let all := (rows.mergeSort (·.1 ≤ ·.1)).filterMap (·.2)
  let path := v.fact (.path d.file)
  let title := ((v.decl? d).bind (·.name)).map v.text |>.getD ((path.splitOn "/").getLast?.getD path)
  let category : ExportRow := { owner, name := title, usage := Exports.category, hint := 0, text := path }
  (category :: (all.filterMap (·.toOption)).flatten, all.filterMap fun | .error d => some d | .ok _ => none)

end Front.Check.Program
