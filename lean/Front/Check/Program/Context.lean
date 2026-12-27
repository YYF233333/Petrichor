module

public import Front.Check.Program.Contract
public import Front.Check.Cx
public import Front.Check.Host
public import Front.DeclNames
public import Front.Input

public section

/- Inputs and intermediate results used only during checking. -/

namespace Front.Check.Program
open Types

/-- Only the code and its local variables cross into emission. -/
structure BodyResult extends Body where
  /-- The classes and interfaces that it goes by, also where nothing in `code` is of them (`Uses.ofBody`). -/
  uses : List DeclId
  /-- The warnings and hints of its check. -/
  said : List Out.Diag := []

namespace Selected
open _root_.Check

def assemble {Γ : List Ty} (type : Ty) (tag : String) (fields : List ((t : Ty) × Form Γ t)) : Form Γ type :=
  let args := fields.foldr (init := (⟨[], .nil⟩ : (ts : List Ty) × Forms Γ ts))
    fun ⟨t, f⟩ ⟨ts, fs⟩ => ⟨t :: ts, .cons f fs⟩
  .row ⟨.str `make tag⟩ args.2

/-- Evaluate the supplied arguments in source order and the omitted ones in
declaration order. Only the uses of these values in `make` are reordered (§5.1.2). -/
def construct (at_ : Out.Place) (type : Ty) (tag : String) (fields : List (DeclId × Ty))
    («given» : List (DeclId × Exp)) : Option Exp := do
  let ownerArgs := match type with | .struct_ _ args | .enum_ _ args => args | _ => []
  let defaults := fields.filterMap fun (d, t) =>
    if given.any (·.1 == d) then none else some (d, Exp.call at_ (.initial d t ownerArgs) [])
  let ordered := given ++ defaults
  let args := ordered.map (·.2)
  let Γ := args.map Exp.type
  let fs ← fields.mapM fun (d, t) => do
    let i ← ordered.findIdx? (·.1 == d)
    if h : Γ[i]? = some t then return (⟨t, .arg i h⟩ : (t : Ty) × Form Γ t)
    else none
  return .op at_ { wants := Γ, form := assemble type tag fs, handsOver := true } args

end Selected

/-- The value that a variable of the type `t` has without one that is written, a local as well as one of a class
(§2.2.3). None where the compiler has no code for it yet. The code stands at `at_`. -/
def defaultOf (classes : Option Classes) (at_ : Out.Place) (t : Ty) : Option Exp := do
  if let .struct_ d args := t then
    let (_, { layout := .record fs, typeParams, .. }) ← classes.bind (·.values.get? d) | none
    return ← Selected.construct at_ t "" (fs.map fun f => (f.decl, Ty.subst (typeParams.zip args) f.type)) []
  return .op at_ { wants := [], gives := t, form := ← Check.Builtin.fresh t } []

/-- A container constant must have a representation for every element,
including the element type of an empty literal. Packed arrays cannot use
the read-only storage of an Array (§4.4.4 point 2). -/
def constantData (H : Hier) : Ty → Bool
  | .variant | .builtin .bareArray | .builtin .bareDict => true
  | .array t => constantData H t
  | .dict k v => scalar k && constantData H v
  | t => scalar t
where
  scalar : Ty → Bool
    | .builtin b => !(storedMembers b).isEmpty ||
        [Types.Builtin.int, .bool, .float, .string, .stringName, .nodePath].contains b
    | .enum_ e [] => H.isPlainEnum e
    | _ => false

mutual

/-- A wrapper or a conversion to Variant can hide the container from the
declared type. Re-evaluating such an initializer would lose its protection. -/
def holdsContainer : ConstVal → Bool
  | .array .. | .dict .. => true
  | .parts b _ | .value b => b.elem?.isSome
  | .some v | .ok v | .err v => holdsContainer v
  | .fields _ vs => fieldsHoldContainer vs
  | _ => false

def fieldsHoldContainer : List ConstVal → Bool
  | [] => false
  | v :: vs => holdsContainer v || fieldsHoldContainer vs

end

mutual

/-- A packed array nested inside a container has no independent
copy on every path out of that container yet (§4.4.4). -/
private def canFreeze (H : Hier) : ConstVal → Bool
  | .parts b _ => b.elem?.isNone
  | .array tag xs => tag.all (fun t => constantData H t.ty) && canFreezeAll H xs
  | .dict tag xs => tag.all (fun (k, v) => constantData H (.dict k.ty v.ty)) && canFreezePairs H xs
  | .some x | .ok x | .err x => canFreeze H x
  | _ => true

private def canFreezeAll (H : Hier) : List ConstVal → Bool
  | [] => true
  | x :: xs => canFreeze H x && canFreezeAll H xs

private def canFreezePairs (H : Hier) : List (ConstVal × ConstVal) → Bool
  | [] => true
  | (x, y) :: xs => canFreeze H x && canFreeze H y && canFreezePairs H xs

end

/-- Build from the folded value. Evaluating the initializer again could
start another class at a constant reference (§3.6.3). A packed constant
has its own storage from which each read makes a copy (§4.4.4). -/
def frozenContainer? (H : Hier) (at_ : Out.Place) (t : Ty) (v : ConstVal) : Option Exp := do
  if let .parts b vs := v then
    let e ← b.elem?
    let xs ← Check.Builtin.Host.makeAll (Γ := [.builtin b]) (.builtin e) vs
    let ready : Check.Builtin.Host.Made [] := ⟨_, Check.Builtin.newPacked b e (← xs.mapM (·.as (.builtin e)))⟩
    return .op at_ { form := ← ready.as t } []
  guard (holdsContainer v && canFreeze H v && constantData H t.peel.2)
  let item ← (← Check.Builtin.Host.make (Γ := []) t v).as t
  let ready := Check.Builtin.of1 (Check.Library.value_freeze t) item
  return .op at_ { form := ready } []

/-- The class or interface that a declaration stands in. -/
def homeOf (v : DeclView) (d : DeclId) : Option DeclId :=
  (v.around d).tail.find? fun a => (v.decl? a).any (·.kind matches .cls | .iface)

/-- A place as the program names it. -/
def locOf (v : DeclView) (p : Out.Place) : CoreK.Loc :=
  let (decl, role) := v.pieceText p.piece
  .code decl role p.spot

/-- A name of a warning in `@warning_ignore` or `@warning_ignore_start` (§2.5). -/
structure Ignored where
  code : String
  /-- The word that says it, and where that stands. -/
  word : UInt32
  at_  : Option Position
  /-- Where the warning is ignored. -/
  over : Span

structure File where
  id     : UInt32
  cls    : Class
  /-- The classes and interfaces in it, each before those in it, in the order of the source. -/
  inner  : List Class
  /-- Of all its declarations. -/
  heads  : List (DeclId × Head)
  /-- The types in `@parent(T)` and `@owner(T)`, which no head has. They stand in the scope of the class of the file. -/
  related : List Syntax.TypeExpr
  /-- The annotations that `Class.properties` is written from, those of variables and the groups. -/
  exports : List ((b : BodyId) × b.role.Tree)
  /-- But for the annotations, which are checked with the declarations. -/
  bodies : List ((b : BodyId) × b.role.Tree)
  /-- The errors in the declarations and annotations, and what in them is not supported yet. The bodies are checked all
  the same, but the file gets no program. -/
  problems : List Problem
  /-- The warnings and hints of the declarations. -/
  said    : List Out.Diag
  ignored : List Ignored

/-- The bodies needed before the project can decide which fields a constructor must initialize. -/
abbrev Inspections := Std.HashMap DeclId (List ((b : BodyId) × Check.Inspection b))

/-- A file whose text has an error has that in place of the rest. -/
structure Project where
  view : DeclView
  inspected : Inspections
  /-- One for each script of the snapshot, in its order. -/
  files : List (Except (List Problem) File)
  /-- Those of files with problems too: other files are checked by their declarations, and their programs rest on them. -/
  classes : Classes
  /-- Of a place in the code, by the file that it is in. -/
  position : Out.Place → Option Position
  /-- The words of a place in the code, in the file that it is in. -/
  span : Out.Place → Option Span
  /-- Of a file without an error of its own: where the reason leads. -/
  rests : (file : UInt32) → Out.Reason → Problem
  /-- What becomes of a report in the code. -/
  problem : Out.Diag → Problem

/-- Why there is no code of a body. -/
structure Refused where
  /-- With the warnings and hints of the check. -/
  diags   : List Out.Diag
  /-- Where nothing in `diags` is an error: what the body rests on has one, in another place. -/
  because : Option Out.Reason := none

end Front.Check.Program
