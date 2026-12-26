import Front.Check.Program.Contract
import Front.Check.Required
import Front.Input

/- Inputs and intermediate results used only during checking. -/

namespace Front.Check.Program
open Types

/-- Only the code and its local variables cross into emission. -/
structure BodyResult extends Body where
  /-- The classes and interfaces that it goes by, also where nothing in `code` is of them (`Uses.ofBody`). -/
  uses : List DeclId
  /-- The warnings and hints of its check. -/
  said : List Out.Diag := []

/-- The value that a variable of the type `t` has without one that is written, a local as well as one of a class
(§2.2.3). None where the compiler has no code for it yet. The code stands at `at_`. -/
def defaultOf (at_ : Out.Place) (t : Ty) : Option Exp :=
  match t with
  | .builtin .bool => some (.const t (.bool false))
  | .builtin .int => some (.const t (.int 0))
  | .builtin .float => some (.const t (.float 0))
  | .builtin .string => some (.const t (.string ""))
  | .builtin .stringName => some (.const t (.stringName ""))
  | .builtin .nodePath => some (.const t (.nodePath ""))
  | .option u => some (.op at_ { form := (.row Check.makeNone .nil : Check.Form [] (.option u)) } [])
  | t => (Check.Builtin.emptyOf (Γ := []) t).map fun f => .op at_ { wants := [], gives := t, form := f } []

/-- A constant owns a read-only container graph, even if another name is used
to reach an inner array or dictionary (§3.6.3 point 1). -/
def frozen (at_ : Out.Place) (e : Exp) : Exp :=
  if containsContainer e.type then
    let op : Check.Form [e.type] e.type := Check.Builtin.of1 (Check.Library.value_freeze e.type) (.arg 0)
    .op at_ { form := op } [e]
  else e
where
  containsContainer : Ty → Bool
    | .array _ | .dict .. | .variant | .builtin .bareArray | .builtin .bareDict => true
    | .option t => containsContainer t
    | .result a b => containsContainer a || containsContainer b
    | _ => false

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
