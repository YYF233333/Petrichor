import Front.Check.Form
import Front.Input
import Front.Issue
import Front.Naming

/-
What the parts of the compiler hand to each other on the way from the source files of a
project to an artifact for each of them.

- `Front.Build.Project` reads the files, numbers their declarations and works out their types:
  from a `Snapshot` a `Project`.
- `Front.Build.Body` checks one body and gives what it does: a `Body`. Every overload, conversion
  and order of evaluation is settled there.
- `Front.Build.Emit` writes the program of one file from its `Checked` form, and looks at no source.
- `Front.Build` puts them together.

The first two say with `Out.Diag`s what is wrong with a source. `Issue.internal` among them marks
what the compiler does not support yet. Behind the checker nothing is an error in the source, so
the emitter gives a `Stop`.
-/

namespace Front.Build
open Types

/-! ## The input -/

structure Source where
  /-- The full `res://` path. -/
  path  : String
  bytes : ByteArray

/-- The project as it was at one moment. The `i`-th script is the file `i + 1`, as file 0 is the prelude. -/
structure Snapshot where
  debug   : Bool
  scripts : List Source

/-! ## What a body does -/

/-- A local of a body: a parameter, a variable, or a value that the checker keeps. They are numbered by their
places in `Body.vars`. -/
abbrev VarId := Nat

structure Var where
  name : String
  type : Ty

/-- An operation that was chosen. It can convert an operand itself. Any other conversion is an operation of its own,
so that the operands have the types that it wants. -/
structure Op where
  {wants : List Ty}
  {gives : Ty}
  form : Check.Form wants gives

/-- An expression, whose operands are evaluated from left to right. -/
inductive Exp where
  /-- A literal, at a type that it has without a conversion. -/
  | const (type : Ty) (value : ConstVal)
  | var (x : VarId) (type : Ty)
  /-- Reads the variable `d` of `self`. -/
  | member (at_ : Out.Place) (d : DeclId) (type : Ty)
  /-- `args` have the types `op.wants`. -/
  | op (at_ : Out.Place) (op : Op) (args : List Exp)
  /-- Calls the function `d` of this class on `self`, with an argument for each parameter. -/
  | call (at_ : Out.Place) (d : DeclId) (args : List Exp) (type : Ty)
  /-- `yes if cond else no`. `a and b` is `b if a else false`. -/
  | pick (cond yes no : Exp) (type : Ty)

def Exp.type : Exp → Ty
  | .const t _ | .var _ t | .member _ _ t | .call _ _ _ t | .pick _ _ _ t => t
  | .op _ o _ => o.gives

inductive Stm where
  /-- Evaluates it and drops its value, if it has one. -/
  | run (e : Exp)
  /-- Declares the local `x`, which lives up to the end of the list that this stands in. -/
  | bind (x : VarId) (e : Exp)
  | set (x : VarId) (e : Exp)
  /-- Writes the variable `d` of `self`. -/
  | store (at_ : Out.Place) (d : DeclId) (e : Exp)
  | if_ (cond : Exp) (yes no : List Stm)
  | while_ (cond : Exp) (body : List Stm)
  | break_
  | continue_
  /-- None where the function gives nothing. -/
  | return_ (e : Option Exp)

inductive Code where
  /-- An initial value, at the type of what it is for. -/
  | value (e : Exp)
  /-- A function. Its parameters are the first of `Body.vars`. The end of `body` is reached only if `result` is
  `void`. -/
  | block (result : Ty) (body : List Stm)

structure Body where
  id   : BodyId
  vars : List Var
  code : Code

/-! ## What a class is made of -/

structure Member where
  decl : DeclId
  name : String
  type : Ty
  /-- `@reflect`: the host can read and write it by its name (§6.3.1). -/
  reflect : Bool

structure Func where
  decl   : DeclId
  name   : String
  params : List Ty
  result : Ty
  /-- The host calls it by its name: it overrides a virtual method of the engine or is marked `@reflect`. -/
  hosted : Bool

structure Class where
  decl : DeclId
  /-- By which `Sym.text` names it and all that belongs to it. -/
  name : TypeName
  /-- The engine classes above it, the nearest first, up to `Object`. -/
  bases : List String
  /-- In the order of the source. -/
  members : List Member
  funcs   : List Func

/-! ## Places -/

/-- From 1 on. -/
structure Position where
  line   : UInt32
  column : UInt32

/-- A place as the program names it. -/
def locOf (v : DeclView) (p : Out.Place) : CoreK.Loc :=
  let (decl, role) := v.pieceText p.piece
  .code decl role p.spot

/-! ## What the parts give -/

/-- Why there is no program of a file, as the user reads it. -/
structure Problem where
  /-- The compiler does not support it yet, so it says nothing against the source. -/
  unsupported : Bool
  at_  : Option Position
  text : String

structure File where
  id     : UInt32
  cls    : Class
  bodies : List ((b : BodyId) × b.role.Tree)
  /-- The errors in the declarations, and what in them is not supported yet. The bodies are checked all the same, but
  the file gets no program. -/
  problems : List Problem

/-- A file whose text has an error has that in place of the rest. -/
structure Project where
  view  : DeclView
  /-- One for each script of the snapshot, in its order. -/
  files : List (Except (List Problem) File)
  /-- Of a place in the code, by the file that it is in. -/
  position : Out.Place → Option Position
  /-- Of a file without an error of its own: where the reason leads. -/
  rests : (file : UInt32) → Out.Reason → Problem

/-- What the program of a file is written from. `bodies` has each body of `cls` once. -/
structure Checked where
  debug  : Bool
  cls    : Class
  bodies : List Body
  loc    : Out.Place → CoreK.Loc
  line   : Out.Place → Option UInt32

structure Emitted where
  artifact : ByteArray
  /-- The table of src/exec/lines.h for it. -/
  lines    : ByteArray

/-- Why there is no code of a body. -/
structure Refused where
  diags   : List Out.Diag
  /-- Where nothing in `diags` is an error: what the body rests on has one, in another place. -/
  because : Option Out.Reason := none

/-- Why a checked file gets no program. That says nothing against its source. -/
structure Stop where
  at_  : Option Out.Place
  text : String

end Front.Build
