import Front.Check.State

/-
What a name in an expression stands for (§2.3), and who may use it (§2.4).

`Front.Resolve` looks up types. Here a name can be a value too, so the answer says
which one, seen from the place that asks: a member of a generic class comes with the
type arguments that the receiver or the class around the place gives it.

Nothing here reads the state but `bare`, which starts with the locals. The answers
rest on facts and on `alias`, `base` and `cls`, so code can ask at any time.
-/

namespace Check
open Out Types
open Front (DeclView Decl DeclKind HostRef HostMember HostFunc Named)

/-! ## Places -/

/-- Where code stands, as far as names go. -/
structure Site where
  /-- The declaration whose code it is, or which it belongs to: a function, a
  variable, a class with an annotation. -/
  decl : DeclId
  /-- There is a `self`: not in static code, in the value of a constant, or in the
  default of a struct's field (§2.3). A lambda has that of the code around it. -/
  self : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## Meanings -/

/-- A class that `new` creates, at its type arguments. -/
structure Created where
  cls  : ClassRef
  args : List View
  /-- The nearest `_init` up the chain of scripts, and whose it is. -/
  init : Option (DeclId × List View)
  deriving DecidableEq, Inhabited

inductive Thing where
  | «local» (x : LocalId)
  /-- Declared by a script of this language. `args` are for the type parameters of
  the declarations around `d`, the outermost first; its own are still open. -/
  | decl (d : DeclId) (args : List View)
  /-- A member that `owner` itself declares, or the engine outside every class. -/
  | host (owner : HostRef) (name : NameId) (m : HostMember)
  /-- A type or a generic declaration, also through an alias. -/
  | type (t : Named)
  | new (c : Created)
  /-- An object that has a global name (§6.6.2), or an engine class that has only
  one (§6.2). -/
  | autoload (name : NameId) (cls : Option ClassRef)
  | singleton (cls : ClassRef)
  /-- An enum, constant or function of the engine outside every class. -/
  | global (name : NameId) (g : Front.Global)
  /-- What the language itself has: `Some`, `len`, `PI`; after a dot a method that
  `Front.Check.Builtin` lists for the type before it. -/
  | language (name : String)
  /-- `_0` or a parameter's name, of an awaited signal's record (§3.4.3). -/
  | part (i : Nat) (type : View)
  /-- `d.hp` for `d["hp"]` (§3.5.2). -/
  | key (name : NameId)
  deriving DecidableEq, Inhabited

/-! ## The rule

A name alone means what the first scope that has it says (§2.3 points 3 and 4). What
the scope has, not whether the place may use it, decides: a member that is private,
or needs a `self` that is not there, is an error and hides what lies further out. -/

inductive Scope where
  /-- Locals, parameters and captured ones. -/
  | body
  /-- The type parameters of the declaration, and, if it is a class or a struct, its
  members with the inherited ones. -/
  | own (d : DeclId)
  /-- Of a class further out: only what is static. -/
  | outer (d : DeclId)
  /-- `class_name`s and autoloads. -/
  | project
  /-- The engine's names, and the language's. -/
  | builtin
  deriving DecidableEq, Repr

/-- The scopes around a declaration, the nearest first. A lambda and a block are
`body`. The first class or struct on the way out is the one the code belongs to. -/
def scopesIn (v : DeclView) : Bool → List DeclId → List Scope
  | _, [] => []
  | inner, d :: ds =>
    let isOwner := (v.decl? d).any fun e => e.kind == .cls || e.kind == .struct_
    (if inner then .own d else .outer d) :: scopesIn v (inner && !isOwner) ds

def scopes (v : DeclView) (p : Site) : List Scope :=
  .body :: scopesIn v true (v.around p.decl) ++ [.project, .builtin]

/-- `d` belongs to instances: no name for it without one. -/
def ofInstance (v : DeclView) (d : DeclId) : Bool :=
  (v.decl? d).any fun e =>
    (e.kind == .var || e.kind == .func || e.kind == .signal || e.kind == .field) && !e.static

/-- The scripts' classes from `c` upwards, each with the arguments that `c` at `args`
gives it. -/
inductive Up (v : DeclView) : ClassRef → List View → ClassRef → List View → Prop where
  | refl (c : ClassRef) (args : List View) : Up v c args c args
  | step {d : DeclId} {args as : List View} {b : ClassApp} {c : ClassRef} :
      v.item (.base d) = some b →
      Up v b.cls (b.args.map fun t => (Ty.named [] t).subst ((v.env d).map (·.id) |>.zip args)) c as →
      Up v (.script d) args c as

/-- `d` is the member `n` that the class or struct `c` has at `args`: that of the
nearest class above that declares one. -/
def Inherits (v : DeclView) (c : ClassRef) (args : List View) (n : NameId) (d : DeclId) (as : List View) : Prop :=
  ∃ b, Up v c args (.script b) as ∧ (v.fact (.named b n)).head? = some d ∧
    ∀ b' as', Up v c args (.script b') as' → Up v (.script b') as' (.script b) as → b' ≠ b →
      v.fact (.named b' n) = []

/-- `p` may use the member `d` (§2.4): it stands in the same file, or its class
derives from the one that declares `d`, or `d` is public. Members of a struct,
interface or enum are as public as the type (§2.4 point 2). -/
inductive MayUse (v : DeclView) (p : Site) : DeclId → Prop where
  | file {d : DeclId} : d.file = p.decl.file → MayUse v p d
  | derived {d m c : DeclId} {e : Decl} {args as : List View} :
      v.decl? d = some e → e.parent = some m →
      (v.around p.decl).find? (fun a => (v.decl? a).any (·.kind == .cls)) = some c →
      Up v (.script c) args (.script m) as → MayUse v p d
  | pub {d : DeclId} {e : Decl} : v.decl? d = some e → e.pub = true → MayUse v p d
  | part {d m : DeclId} {e o : Decl} :
      v.decl? d = some e → e.parent = some m → v.decl? m = some o → o.kind ≠ .cls → MayUse v p m →
      MayUse v p d
  /-- The class of a file is what its path or its `class_name` names. -/
  | top {d : DeclId} {e : Decl} : v.decl? d = some e → e.parent = none → MayUse v p d

/-! ## The lookups

`opaque` until the problem on them is solved. `σ` is any state: what they find does not
depend on it. -/

section
variable {σ : Type} [Info σ]

/-- A name alone that is no local. `called`: it stands before `(...)`, where a function
of the language or the engine goes before every member (§2.3 point 3). It fails with
`undeclared`, `notPub`, `noSelf` or the reason of an item. -/
opaque bare (p : Site) (called : Bool) (at_ : Place) (n : NameId) : Judge σ Thing

/-- `x.n` for a value of type `t`: a member of its class, interface, struct, record,
upper bounds, or of a type of the engine or the language. -/
opaque member (p : Site) (at_ : Place) (t : View) (n : NameId) : Judge σ Thing

/-- `T.n`: a static member, a case, a type in it, or `new`. -/
opaque static (p : Site) (at_ : Place) (t : Named) (n : NameId) : Judge σ Thing

/-- `super.m`, `super(...)`: the nearest `n` above the class around the place
(§2.6.3 point 3). -/
opaque above (p : Site) (at_ : Place) (n : NameId) : Judge σ Thing

end

end Check
