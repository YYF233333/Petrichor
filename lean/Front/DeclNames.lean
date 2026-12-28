module

public import Front.Naming
public import Front.Ok
meta import Front.Naming

public section

/- Assign Core names and source locations to declarations in a project. -/

namespace Front
open Types

/-! ## Names of declarations -/

namespace DeclView
variable (v : DeclView)

def text (n : NameId) : String := v.fact (.text n)

/-- The name of the type `d`; `none` for an enum without a name. -/
def typeName? (d : DeclId) : Option TypeName :=
  let names := (v.around d).map fun a => ((v.decl? a).bind (·.name)).map v.text
  match names.reverse with
  | [] => none
  | file :: inner => do
    let inner ← inner.mapM id
    return { file := match file with | some n => .cls n | none => .path (v.fact (.path d.file)), inner }

/-- Which of the enums without a name in `p` the enum `d` is. -/
def namelessIndex (p d : DeclId) : Nat :=
  ((v.fact (.members p)).filter fun m => (v.decl? m).any fun e => e.kind == .enum_ && e.name.isNone).idxOf d

/-- A type of a script as Core-E names it. The prelude has no path. -/
def typeSym? (d : DeclId) : Option Sym :=
  match v.typeName? d with
  | some { file := .path "", inner := [n] } => some (.library n)
  | some t => some (.of t .self)
  | none => do
    let p ← (v.decl? d).bind (·.parent)
    let t ← v.typeName? p
    return .of t (.anonymous (v.namelessIndex p d))

end DeclView

/-! ## Places

Core names the place of a step by the piece and a node in it (`CoreK.Loc`). The
declaration is written as the way to it from its file: `Pose.tags`, `class` for
the class of the file, `enum._0.A` for a case of its first enum without a
name. -/

inductive PathStep where
  | name (s : String)
  | nameless (i : Nat)
  deriving DecidableEq, Repr, Inhabited

def PathStep.segs : PathStep → List String
  | .name s => [s]
  | .nameless i => ["enum", index i]

def stepsText : List PathStep → String
  | [] => "class"
  | s :: ss => join ((s :: ss).flatMap PathStep.segs)

namespace DeclView
variable (v : DeclView)

def step (d : DeclId) : PathStep :=
  match (v.decl? d).bind (·.name), (v.decl? d).bind (·.parent) with
  | some n, _ => .name (v.text n)
  | none, some p => .nameless (v.namelessIndex p d)
  | none, none => .nameless 0

/-- From the file on, without its class. -/
def steps (d : DeclId) : List PathStep := ((v.around d).dropLast.map v.step).reverse

def pathText (d : DeclId) : String := stepsText (v.steps d)

def _root_.Out.Piece.owner : Out.Piece → DeclId
  | .decl d => d
  | .body b => b.owner

/-- The piece in `CoreK.Loc`. -/
def pieceText : Out.Piece → String × Option CoreK.Role
  | .decl d => (v.pathText d, none)
  | .body b => (v.pathText b.owner, some b.role)

end DeclView

/-! ## Goals -/

/-- The names of a project whose names are in order tell its types apart: a
scope has a name once (§2.2), a `class_name` stands in one file (§2.1.1), a path
belongs to one file, and only an enum can lack a name. The snapshot answers for `one` and
`path`, and for `named` where the parser has reported no error. The other two
are errors that Lean reports. Names are asked for only when a file has no
error. -/
structure NamesApart (v : DeclView) : Prop where
  scope : ∀ d d' e e', v.decl? d = some e → v.decl? d' = some e' → e.parent.isSome = true →
    e.parent = e'.parent → e.name.isSome = true → e.name = e'.name → d = d'
  file : ∀ d d' e e', v.decl? d = some e → v.decl? d' = some e' → e.parent = none → e'.parent = none →
    e.name.isSome = true → e.name = e'.name → d = d'
  one : ∀ d d' e e', v.decl? d = some e → v.decl? d' = some e' → e.parent = none → e'.parent = none →
    d.file = d'.file → d = d'
  path : ∀ d d' e e', v.decl? d = some e → v.decl? d' = some e' →
    v.fact (.path d.file) = v.fact (.path d'.file) → d.file = d'.file
  named : ∀ d e, v.decl? d = some e → e.parent.isSome = true → e.kind ≠ .enum_ → e.name.isSome = true

def SymTextGoal : Prop := ∀ a b : Sym, a.ok = true → b.ok = true → a.text = b.text → a = b

def RowTextGoal : Prop :=
  (∀ a b : Row, a.ok = true → b.ok = true → a.text = b.text → a = b) ∧
  ∀ (a : Row) (b : Sym), a.ok = true → b.ok = true → a.text ≠ b.text

def TypeSymGoal : Prop :=
  ∀ v, FactsOk v → NamesApart v → ∀ d d' e e' s, v.decl? d = some e → v.decl? d' = some e' →
    e.kind.isType = true → e'.kind.isType = true → v.typeSym? d = some s → v.typeSym? d' = some s → d = d'

/-- Its names are such that the text tells them apart. The two types of the
prelude are in `libraryNames`. -/
def TypeSymOkGoal : Prop :=
  ∀ v, FactsOk v → (∀ d e n, v.decl? d = some e → e.name = some n → isIdent (v.text n) = true) →
    ∀ d e s, v.decl? d = some e → v.fact (.path d.file) ≠ "" → v.typeSym? d = some s → s.ok = true

def PieceTextGoal : Prop :=
  ∀ v, FactsOk v → NamesApart v → (∀ d e n, v.decl? d = some e → e.name = some n → isIdent (v.text n) = true) →
    ∀ a b : Out.Piece, a.file = b.file → (∀ p ∈ [a, b], (v.decl? p.owner).isSome = true) →
      v.pieceText a = v.pieceText b → a = b

#guard stepsText [.name "Pose", .name "tags"] == "Pose.tags" && stepsText [] == "class"
#guard stepsText [.nameless 0, .name "A"] == "enum._0.A"
#guard (Sym.of { file := .cls "Counter" } .self).text == "script.Counter"
#guard (Sym.of { file := .path "res://a/b_1.pet", inner := ["Inner"] } .self).text ==
  "script.in.res_3a_2f_2fa_2fb_5f1_2epet.Inner"
#guard (Sym.of { file := .cls "Counter" } (.member "count")).text == "member.script.Counter.count"
#guard (Sym.of { file := .cls "Counter" } (.lambda (.get "x") 1)).text == "script.Counter.var.x.get.in._1"
#guard (Sym.of { file := .cls "Counter" } (.host (.call "_ready"))).text == "script.Counter.extends._ready"
#guard (Sym.of { file := .cls "Enemy" } (.impl { file := .cls "Hurt", inner := ["I"] } (.get "x"))).text ==
  "script.Enemy.as.Hurt.I.self.x.get"
#guard (Sym.of { file := .cls "Counter" } .new).text == "script.Counter.class.new"
#guard (Sym.engine "Node").text == "Node" && (Sym.engine "Ticket").text == "class.Ticket"
#guard (Sym.engineEnum (some "Node") "ProcessMode").text == "native.Node.ProcessMode"
#guard (Row.mk "func" "new" (.of { file := .cls "A" } (.code (.func "f")))).text == "func.new.script.A.func.f"

end Front
