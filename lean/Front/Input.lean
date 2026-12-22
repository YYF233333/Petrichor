import Front.Ok
import Front.Written

/-
What each call gets besides the view: the trees of the source that it works
from. C++ takes them from the parser's tree by the outline, which gave the
declarations their numbers, so that a tree and the answers about its
declaration speak of the same thing.

An item is worked out from the trees of its own part (`Item.Source`), so an
edit elsewhere in the file leaves the call and its result as they were. A file
is checked and turned into Core-E in one call, from `FileInput`.
-/

namespace Front
open Types Syntax

/-! ## The trees of one item -/

/-- How a part of a declaration comes to its type. -/
inductive Typing where
  | written (t : TypeExpr)
  /-- By what it is initialized with, or the default of the parameter. -/
  | inferred (e : Expr)
  /-- Neither is there: a result without `->`, a parameter with only a name. -/
  | omitted

/-- What stands before the body of a declaration, or is all of it. -/
structure Head where
  typeParams : List Syntax.TypeParam := []
  extends_   : Option Extends := none
  /-- The `implements` of a class, the `extends` of an interface. -/
  interfaces : List TypeExpr := []
  /-- Of a variable, a constant and a field the one part, of a function its
  result and parameters, in the order of `Decl.parts`. -/
  types : List Typing := []

/-- The code of a body. Its form follows from what it is of. -/
def Role.Tree : Role → Type
  | .func | .getter => Block
  -- `set(v)`: the parameter's name is in no declaration.
  | .setter => Params × Block
  | .init | .default _ => Expr
  | .annotation _ => Annotation

def Item.Source : Item → Type
  | .alias .. | .const _ => Expr
  | .base _ => Option Extends
  | .params _ => List Syntax.TypeParam
  | .cls _ | .iface _ => List TypeExpr
  | .type .. => Typing
  -- Where a constraint fails, it is reported at the type argument as written.
  | .legal _ => Head
  | .body b => b.role.Tree
  | .required _ | .loaded _ => Unit

namespace DeclView
variable (v : DeclView)

def writtenBase : Option Extends → Option Written
  | none => none
  | some e => some (match e.base with
    | .path p => .ofPath p
    | .script loc path => .preload loc.id path
    | .missing loc => .hole loc.id)

def writtenBounds (ps : List Syntax.TypeParam) : List (List Written) :=
  ps.map fun p => p.constraints.map fun
    | .path q => .ofPath q
    | .missing loc => .hole loc.id

/-- The calls that need only names: every item whose answer is no matter of
typing an expression. -/
def header? : (i : Item) → i.Source → Option (i.Ans × Errors)
  | .alias k under, e => some (v.solveAlias k under (.ofExpr (v.name "preload") e))
  | .base c, e => some (v.solveBase c (writtenBase e))
  | .params d, ps => some (v.solveParams d (writtenBounds ps))
  | .cls c, ts => some (v.solveCls c (Written.ofTypes ts))
  | .iface i, ts => some (v.solveIface i (Written.ofTypes ts))
  | .type d p, .written t => some (v.solveType d p (.ofType t))
  | _, _ => none

end DeclView

/-! ## The trees of one file -/

/-- The parts of a declaration that have a type of their own. -/
def Decl.parts (e : Decl) : List Part :=
  match e.kind with
  | .func => .result :: (List.range e.params.length).map .param
  | .signal => (List.range e.params.length).map .param
  | .var | .const | .field => [.value]
  | _ => []

/-- The bodies of a declaration, in the order of the source. -/
def Decl.roles (e : Decl) : List Role :=
  (List.range e.annotations.length).map .annotation ++
  (if e.init then [.init] else []) ++
  (List.range e.params.length).filterMap (fun i =>
    if (e.params[i]?).any (·.default) then some (.default i) else none) ++
  (if e.getter = some .inline then [.getter] else []) ++
  (if e.setter = some .inline then [.setter] else []) ++
  (if e.body then [.func] else [])

/-- A directive that stands alone among the members of `owner`, before its
member `before`: an export group, or a region of ignored warnings (01:119-123). -/
structure Directive where
  owner : DeclId
  before : Nat
  annotation : Annotation

structure FileInput where
  file : UInt32
  heads : List (DeclId × Head)
  bodies : List ((b : BodyId) × b.role.Tree)
  directives : List Directive

def Typing.fits (typed init : Bool) : Typing → Bool
  | .written _ => typed
  | .inferred _ => !typed && init
  | .omitted => !typed && !init

/-- The head has the form that the declaration has. -/
def Head.fits (h : Head) (e : Decl) : Bool :=
  h.typeParams.map (·.name.name) == e.typeParams &&
  (h.extends_.isNone || e.kind == .cls) &&
  (h.interfaces.isEmpty || e.kind == .cls || e.kind == .iface) &&
  h.types.length == e.parts.length &&
  (e.parts.zip h.types).all fun
    | (.param i, t) => (e.params[i]?).any fun p => t.fits p.typed p.default
    | (_, t) => t.fits e.typed e.init

def FileInput.declIds (f : FileInput) : List DeclId := f.heads.map (·.1)
def FileInput.bodyIds (f : FileInput) : List BodyId := f.bodies.map (·.1)

/-- C++ guarantees all of it, by the outline that numbers the declarations and
answers `decl` (`src/compiler/outline`). The parser has reported what a tree
lacks; the outline gives no declaration for a member it cannot read. -/
structure InputOk (v : DeclView) (f : FileInput) : Prop where
  /-- Each declaration of the file is there once, and nothing else. -/
  distinct : f.declIds.Nodup
  heads : ∀ d, d ∈ f.declIds ↔ d.file = f.file ∧ (v.decl? d).isSome = true
  fits : ∀ d h, (d, h) ∈ f.heads → ∃ e, v.decl? d = some e ∧ h.fits e = true
  /-- Each body is there once, and is one that its declaration has. -/
  once : f.bodyIds.Nodup
  bodies : ∀ b, b ∈ f.bodyIds ↔
    b.owner.file = f.file ∧ ∃ e, v.decl? b.owner = some e ∧ b.role ∈ e.roles
  directives : ∀ d ∈ f.directives, d.owner ∈ f.declIds ∧
    d.before ≤ (v.fact (.members d.owner)).length

/-- `InputOk` as a program, but for what the view alone knows of the file: that
no declaration of it is missing. -/
def FileInput.check (v : DeclView) (f : FileInput) : Bool :=
  let ds := f.declIds
  let bs := f.bodyIds
  let wanted := ds.flatMap fun d => ((v.decl? d).elim [] Decl.roles).map (BodyId.mk d)
  ds.Nodup && f.heads.all (fun (d, h) => d.file == f.file && (v.decl? d).any h.fits) &&
  bs.Nodup && bs.all (wanted.contains ·) && wanted.all (bs.contains ·) &&
  f.directives.all (fun d => ds.contains d.owner && d.before ≤ (v.fact (.members d.owner)).length)

def InputCheckGoal : Prop :=
  ∀ v f, f.check v = true → (∀ d, d.file = f.file → (v.decl? d).isSome = true → d ∈ f.declIds) →
    InputOk v f

end Front
