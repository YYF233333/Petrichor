module

public import Front.Ok
public import Front.Written

public section

/-
What a call for one item or one file gets besides the view: the trees of the source
that it works from. The project checker (`Front.Check.Program`) reads the scripts
itself. For the other calls C++ takes the trees from the parser's by the outline.

An item is worked out from the trees of its own part (`Item.Source`), so an
edit elsewhere in the file leaves the call and its result as they were.
The file check takes the headers in `FileInput`. Each body is an item of its own.

A call can get several trees of one piece (`Out.Piece`). The ids and tokens in
all of them count from the same node: the declaration's own for its head, the
root of the code for a body. So a place that a call reports means the same to
every call, and to C++.
-/

namespace Front
open Types Syntax

/-! ## The trees of one item -/

/-- How a part of a declaration comes to its type. -/
inductive Typing where
  | written (t : TypeExpr)
  /-- By what it is initialized with, or the default of the parameter. -/
  | inferred (e : Expr)
  /-- Neither is there: a result without `->`, a parameter with only a name. The
  node of a parameter is given, as nothing else tells where it stands. -/
  | omitted (param : Option Loc)

/-- A parameter without its default, which is a body of the function
(`Role.default`). It is no tree, as that would lack a part. -/
structure Head.Param where
  loc     : Loc
  name    : Option Ident
  type    : Option TypeExpr
  default : Bool
  /-- Written `= ...`. -/
  elided  : Bool
  /-- Written `...name`. -/
  rest    : Bool

def Head.Param.of : Syntax.Param → Head.Param
  | .mk loc rest name type _ elided default => { loc, name, type, default := default.isSome, elided, rest }

/-- What of a declaration is no body: what stands before one, or is all of it. -/
structure Head where
  typeParams : List Syntax.TypeParam := []
  extends_   : Option Extends := none
  /-- The `implements` of a class, the `extends` of an interface. -/
  interfaces : List TypeExpr := []
  /-- As written: of a variable, a constant or a field, or the result of a
  function. -/
  type : Option TypeExpr := none
  /-- Of a function. -/
  params : List Head.Param := []
  /-- What a signal gives. -/
  fields : List Syntax.Field := []
  /-- `get = name` and `set = name`, as an accessor written out is a body. -/
  accessors : List Syntax.Accessor := []
  /-- Of a constant without a written type, whose type may stand there, as in
  `const Cells = Pool[int]`. It is the same tree as the body `Role.init`, and its
  places are in that piece. -/
  init : Option Expr := none

/-- The written type of a part. The arguments of `@parent` and `@owner` are bodies
(`Role.annotation`). -/
def Head.typeOf (h : Head) : Part → Option TypeExpr
  | .parent | .owner => none
  | .value | .result => h.type
  | .param i => match h.params[i]? with
    | some p => p.type
    | none => h.fields[i]?.map (·.type)

/-- The code of a body. Its form follows from what it is of. -/
@[expose] def _root_.CoreK.Role.Tree : Role → Type
  | .func | .getter => Block
  -- `set(v)`: the parameter's name is in no declaration.
  | .setter => Params × Block
  | .init | .default _ => Expr
  | .annotation _ => Annotation

/-- The trees that are parts of the declaration's own piece, so without `init`. -/
def Head.raws (h : Head) : List Raw :=
  h.typeParams.map Syntax.TypeParam.raw ++ h.extends_.toList.map Extends.raw ++ h.interfaces.map TypeExpr.raw ++
  h.type.toList.map TypeExpr.raw ++ h.params.filterMap (·.type.map TypeExpr.raw) ++ h.fields.map Field.raw ++
  h.accessors.map Accessor.raw

def _root_.CoreK.Role.raws : (r : Role) → r.Tree → List Raw
  | .func, b | .getter, b => [Stmt.rawPart b]
  | .setter, (ps, b) => [Param.rawPart ps, Stmt.rawPart b]
  | .init, e | .default _, e => [e.raw]
  | .annotation _, a => [a.raw]

@[expose] def Item.Source : Item → Type
  | .alias .. => Expr
  -- None for a case of an enum without a number: it is one more than the last.
  | .const _ => Option Expr
  | .base _ => Option Extends
  | .params _ => List Syntax.TypeParam
  | .cls _ | .iface _ => List TypeExpr
  | .type .. => Typing
  -- Where a constraint fails, it is reported at the type argument as written.
  | .legal _ => Head
  | .body b => b.role.Tree
  | .required _ | .loaded _ => Unit

/-- Where the nodes stand that the call for an item gets: the code tells what an
alias or a constant is, and a type that is not written. -/
def Item.piece : (i : Item) → i.Source → Out.Piece
  | .alias k _, _ | .const k, _ => .body ⟨k, .init⟩
  | .type d (.param i), .inferred _ => .body ⟨d, .default i⟩
  | .type d _, .inferred _ => .body ⟨d, .init⟩
  | .legal d, h => if h.init.isSome then .body ⟨d, .init⟩ else .decl d
  | .base d, _ | .params d, _ | .cls d, _ | .iface d, _ | .type d _, _ | .required d, _ => .decl d
  | .body b, _ => .body b
  | .loaded file, _ => .decl ⟨file, 0⟩

/-- The trees of a piece, as its own call gets them. -/
@[expose] def _root_.Out.Piece.Source : Out.Piece → Type
  | .decl _ => Head
  | .body b => b.role.Tree

/-- What the editor asks about: a node of a piece, by its id there, which can be
that of a parameter of a head. -/
structure ProbeInput where
  piece  : Out.Piece
  source : piece.Source
  node   : UInt32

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
def header? : (i : Item) → i.Source → Option (i.Ans × Report)
  | .alias k under, e => some (v.solveAlias k under (.ofExpr Word.preload e))
  | .base c, e => some (v.solveBase c (writtenBase e))
  | .params d, ps => some (v.solveParams d (writtenBounds ps))
  | .cls c, ts => some (v.solveCls c (Written.ofTypes ts))
  | .iface i, ts => some (v.solveIface i (Written.ofTypes ts))
  | .type d p, .written t => some (v.solveType d p (.ofType t))
  | _, _ => none

end DeclView

/-- What a header call gives rests only on what `mayAsk` allows it. -/
def HeaderOrderGoal : Prop :=
  ∀ (v w : DeclView) (i : Item) (src : i.Source), v.fact = w.fact →
    (∀ j, v.mayAsk i j = true → v.item j = w.item j) → v.header? i src = w.header? i src

/-- A header call without an answer says why. -/
def ToldGoal : Prop :=
  ∀ (v : DeclView) (i : Item) (src : i.Source) (a : i.Ans) (r : DeclView.Report), v.header? i src = some (a, r) →
    i.failed a = true → r.errors ≠ [] ∨ r.because ≠ []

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
member `before`: an export group, or a region of ignored warnings (§1.4.1). Its
ids count from the node of `owner`, so it is of the same piece as the head. -/
structure Directive where
  owner : DeclId
  before : Nat
  annotation : Annotation

structure FileInput where
  file : UInt32
  heads : List (DeclId × Head)
  bodies : List ((b : BodyId) × b.role.Tree)
  directives : List Directive

end Front
