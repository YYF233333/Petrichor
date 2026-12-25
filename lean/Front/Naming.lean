import Front.Ok
import CoreK.Loc

/-
The names that Core-E gives to types, storage and entries. Programs and Σ look
their rows up by name (§8.2.2), so two things with one name would be one.

A name is a list of segments joined by dots. The first tells what kind of
thing it is; after that, a segment of the compiler's own is a hard keyword of
the language (§1.3.1), which no declaration can be called. So nothing a user
writes can be taken for something the compiler made: the method `m` of a class
is `C.func.m`, a class `m` in it `C.m`.

    Node                            a class of the engine
    script.Counter                  a class with a class_name
    script.in.res_3a_2f_2fa_2epet   a class without one, by its file
    script.Counter.Inner            a class, struct, interface or enum in it
    script.Counter.enum._0          its first enum without a name
    member.script.Counter.count     the storage of a field
    script.Counter.signal.hit       a signal of a class
    script.Counter.func.step        the code of a function
    script.Counter.func.step.in._0  the first lambda in it
    script.Counter.self.step        the slot that a call through Counter reads

`Sym.text` is injective (`Front/Proof/Naming.lean`). It depends on characters by their code
points alone and not on a locale, as `std::isalpha` does.
-/

namespace Front
open Types

/-! ## Characters -/

/-- An ASCII letter, or any character beyond ASCII (§1.3.1). -/
def isLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || 0x80 ≤ c.toNat

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The hard keywords, and `None`, which no declaration can be called
(§1.3.1). -/
def keywords : List String :=
  ["and", "as", "assert", "await", "break", "breakpoint", "class", "class_name", "const", "continue",
   "elif", "else", "enum", "extends", "false", "for", "func", "if", "in", "is", "not", "null", "or",
   "pass", "return", "self", "signal", "static", "super", "true", "var", "while", "None"]

/-- What a declaration can be called. -/
def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (isLetter c || c == '_') && cs.all (fun c => isLetter c || c == '_' || isDigit c) &&
      !keywords.contains s

def hexDigit (n : Nat) : Char := if n < 10 then .ofNat (48 + n) else .ofNat (87 + n)

/-- A path as one segment: letters, and digits after the first character, stay.
Any other ASCII character, `_` too, is `_` and two hexadecimal digits. -/
def escape : List Char → List Char
  | [] => []
  | c :: cs => first c ++ cs.flatMap rest
where
  code (c : Char) : List Char := ['_', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  first (c : Char) : List Char := if isLetter c then [c] else code c
  rest (c : Char) : List Char := if isLetter c || isDigit c then [c] else code c

/-! ## What has a name -/

/-- The class of a file: by its `class_name`, which no other file has (§2.1.1),
or else by its path. -/
inductive FileName where
  | cls (name : String)
  | path (res : String)
  deriving DecidableEq, Repr, Inhabited

/-- A class, struct, interface or named enum, by the names on the way from its
file. -/
structure TypeName where
  file  : FileName
  inner : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- Code that is written in one place. A default of a parameter belongs to the
function. -/
inductive CodeName where
  | func (m : String)
  /-- The default of its `i`-th parameter. -/
  | given (m : String) (i : Nat)
  /-- The initializer of a variable or constant, the default of a field. -/
  | init (x : String)
  | get (x : String)
  | set (x : String)
  deriving DecidableEq, Repr, Inhabited

/-- What a call through a class or interface finds for the class that the
receiver has: a method, an accessor, or a signal of an interface. -/
inductive SlotName where
  | call (m : String)
  | get (x : String)
  | set (x : String)
  deriving DecidableEq, Repr, Inhabited

/-- What belongs to a type. -/
inductive Of where
  | self
  /-- Its `i`-th enum without a name. -/
  | anonymous (i : Nat)
  /-- The storage of a field of its instances, and of a static variable or a
  constant. -/
  | member (x : String)
  | static (x : String)
  /-- A signal that a class declares, for the rows that take it from an object. -/
  | signal (x : String)
  | code (c : CodeName)
  /-- The `i`-th lambda written in it, in the order of the source, lambdas in
  lambdas included. -/
  | lambda (c : CodeName) (i : Nat)
  /-- What the function value of its `i`-th `bind` calls. -/
  | bind (c : CodeName) (i : Nat)
  | slot (s : SlotName)
  /-- What the class puts into the slot `s` of the class or interface `t`, where
  its own function takes other parameters than the slot. -/
  | impl (t : TypeName) (s : SlotName)
  /-- The way in for the host, by name (§6.3). -/
  | host (s : SlotName)
  /-- Creates an instance (§5.1). -/
  | new
  /-- Makes an object that is there already an instance, for the host. -/
  | attach
  /-- Runs the initial values of the class's own fields, and those of its
  `@onready` fields. -/
  | fields
  | readyFields
  /-- Runs those of all `@onready` fields that an instance has, for the host. -/
  | ready
  /-- Initializes the class (§5.2.1). -/
  | start
  deriving DecidableEq, Repr, Inhabited

inductive Sym where
  /-- A class of the engine. -/
  | engine (name : String)
  /-- An enum of the engine, in a class or a value type or outside. -/
  | engineEnum (owner : Option String) (name : String)
  /-- A type that the language declares (§2.6.1). -/
  | library (name : String)
  /-- The class of an external script, and one in it. -/
  | external (res : String) (inner : List String)
  | of (t : TypeName) (what : Of)
  /-- The `i`-th type parameter of an entry. A parameter hides a class of the same
  name (§2.3), and two parameters in scope can share a name. -/
  | param (i : Nat) (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- A row of Σ that is made for one symbol, such as `func.new` for a function. -/
structure Row where
  table : String
  verb  : String
  sym   : Sym
  deriving DecidableEq, Repr, Inhabited

/-! ## Segments -/

/-- A number as a segment, which starts with no digit. -/
def index (i : Nat) : String := "_" ++ toString i

def FileName.segs : FileName → List String
  | .cls n => [n]
  | .path p => ["in", .ofList (escape p.toList)]

def TypeName.segs (t : TypeName) : List String := t.file.segs ++ t.inner

def CodeName.segs : CodeName → List String
  | .func m => ["func", m]
  | .given m i => ["func", m, "var", index i]
  | .init x => ["var", x]
  | .get x => ["var", x, "get"]
  | .set x => ["var", x, "set"]

def SlotName.segs : SlotName → List String
  | .call m => [m]
  | .get x => [x, "get"]
  | .set x => [x, "set"]

/-- What stands before the type's name. -/
def Of.lead : Of → List String
  | .member _ => ["member", "script"]
  | .static _ => ["static", "script"]
  | _ => ["script"]

/-- What stands after it. -/
def Of.tail : Of → List String
  | .self => []
  | .anonymous i => ["enum", index i]
  | .member x | .static x => [x]
  | .signal x => ["signal", x]
  | .code c => c.segs
  | .lambda c i => c.segs ++ ["in", index i]
  | .bind c i => c.segs ++ ["as", index i]
  | .slot s => "self" :: s.segs
  | .impl t s => "as" :: t.segs ++ "self" :: s.segs
  | .host s => "extends" :: s.segs
  | .new => ["class", "new"]
  | .attach => ["class", "attach"]
  | .fields => ["class", "var"]
  | .readyFields => ["class", "ready", "var"]
  | .ready => ["class", "ready"]
  | .start => ["class", "static"]

def libraryNames : List String := ["ConversionError", "CancelReason"]

/-- Names that Core-E's types and the language's have (`lean/CoreK/Syntax.lean`,
`TyNode`). An extension could call a class so; it is `class.Task` then. -/
def coreNames : List String :=
  ["Answer", "Args", "Array", "Callable", "Ctx", "Dictionary", "Empty", "Entry", "Fault", "Nat", "PackedScene",
   "Reason", "Result", "Settled", "Signal", "Site", "Task", "Ticket", "Type", "Unowned", "V", "Variant", "func"] ++
  libraryNames ++ languageType.builtins.map (·.1)

def Sym.segs : Sym → List String
  | .engine n => if coreNames.contains n then ["class", n] else [n]
  | .engineEnum none n => ["native", n]
  | .engineEnum (some o) n => ["native", o, n]
  | .library n => [n]
  | .external p inner => "extern" :: .ofList (escape p.toList) :: inner
  | .of t w => w.lead ++ t.segs ++ w.tail
  | .param i n => ["in", n, index i]

/-- The first segments that names with several segments have. Core's library
(`rt.*`, `array.*`, ...) uses none of them. -/
def symRoots : List String := ["class", "native", "extern", "script", "member", "static", "in"]

def join (segs : List String) : String := ".".intercalate segs

def Sym.text (s : Sym) : String := join s.segs

def Row.text (r : Row) : String := join (r.table :: r.verb :: r.sym.segs)

/-! ## Names that can occur -/

/-- The engine's names: any text without a dot. -/
def isPlain (s : String) : Bool := s != "" && !s.toList.contains '.'

def FileName.ok : FileName → Bool
  | .cls n => isIdent n
  | .path p => p != ""

def TypeName.ok (t : TypeName) : Bool := t.file.ok && t.inner.all isIdent

def CodeName.ok : CodeName → Bool
  | .func m | .given m _ => isIdent m
  | .init x | .get x | .set x => isIdent x

def SlotName.ok : SlotName → Bool
  | .call x | .get x | .set x => isIdent x

def Of.ok : Of → Bool
  | .member x | .static x | .signal x => isIdent x
  | .code c | .lambda c _ | .bind c _ => c.ok
  | .slot s | .host s => s.ok
  | .impl t s => t.ok && s.ok
  | _ => true

def Sym.ok : Sym → Bool
  | .engine n => isPlain n
  | .engineEnum o n => o.all isPlain && isPlain n
  | .library n => libraryNames.contains n
  | .external p inner => p != "" && inner.all isPlain
  | .of t w => t.ok && w.ok
  | .param _ n => isIdent n

def Row.ok (r : Row) : Bool := isPlain r.table && isPlain r.verb && !symRoots.contains r.table && r.sym.ok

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
belongs to one file, and only an enum can lack a name. C++ answers for `one` and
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
