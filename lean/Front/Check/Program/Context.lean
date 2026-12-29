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

/-- The check cannot give a program, but has no evidence against the source (§6.6.1, §7.3.1). -/
def isGap (d : Out.Diag) : Bool := d.issue matches .internal _ | .unknownMember ..

/-- Only the code and its local variables cross into emission. -/
structure BodyResult extends Body where
  /-- The classes and interfaces that it goes by, also where nothing in `code` is of them (`Uses.ofBody`). -/
  uses : List DeclId
  /-- The warnings and hints of its check. -/
  said : List Out.Diag := []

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

def freeze (at_ : Out.Place) (e : Exp) : Exp :=
  .op at_ { wants := [e.type], form := Check.Builtin.of1 (Check.Library.value_constant e.type) (.arg 0) } [e]

def inlineConstant? (at_ : Out.Place) (t : Ty) (v : ConstVal) : Option Exp := do
  match t, v with
  | .builtin .int, .int _ | .builtin .float, .float _ | .builtin .bool, .bool _ | .builtin .string, .string _
  | .builtin .stringName, .stringName _ | .builtin .nodePath, .nodePath _ => return .const t v
  | _, _ =>
    guard (!holdsContainer v)
    let ready ← (← Check.Builtin.Host.make (Γ := []) t v).as t
    return .op at_ { form := ready } []

/-- Fold the items of a literal without expanding a reference to another
container, which has its own identity. -/
def constantInit (at_ : Out.Place) (v : ConstVal) (init : Exp) : Exp :=
  let folded := match v, init with
    | .array _ xs, .filled p (part := [t]) f es =>
      let values := (xs.zip es).map fun (x, e) => (inlineConstant? p t x).getD e
      .filled p f values
    | _, _ => init
  freeze at_ folded

def frozenContainer? (at_ : Out.Place) (t : Ty) (v : ConstVal) : Option Exp := do
  let item ← (← Check.Builtin.Host.make (Γ := []) t v).as t
  return freeze at_ (.op at_ { form := item } [])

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
  excerpt : (file : UInt32) → Span → Option String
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
