import Front.Check.State
import Front.Check.Builtin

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
  /-- The code in which errors stand. -/
  piece : Out.Piece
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
  /-- In the number of the case `d`: the cases of its enum that stand before it
  (§2.1.4 point 1). -/
  | cases (d : DeclId)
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
  .body :: (if (v.decl? p.decl).any (·.kind == .case) then [.cases p.decl] else []) ++
    scopesIn v true (v.around p.decl) ++ [.project, .builtin]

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

`σ` is any state: what they find does not depend on it. A lookup goes scope by scope
and stops at the first that has the name, so it asks for nothing further out
(§2.3 point 4). -/

section
variable {σ : Type} [Info σ]

abbrev J (σ : Type) [Info σ] := Judge σ

@[inline] def decl? (d : DeclId) : J σ (Option Decl) := .fact (.decl d)

/-- A type without signals of its own, as a view. -/
def plain (t : Ty) : View := Ty.named [] t

def Env.ids (Δ : Env) : List TypeParamId := Δ.map (·.id)

/-- The parameters in scope in `d`, the outermost first. Which there are, the facts
say (`DeclView.ownParams`). -/
def paramsAt (d : DeclId) : J σ (List TypeParamId) := ofFacts (fun v =>
  (v.around d).reverse.flatMap fun e => (List.range (v.arity e)).map (⟨e, ·⟩))
  fun _ _ f => by simp only [Front.around_same f, Front.arity_same f]

/-- What the declaration `d` is, at the arguments `args` for the scope around it: a
constant can be an alias (§2.3 point 7). -/
def thingOf (d : DeclId) (e : Decl) (args : List View) : J σ Thing := do
  if e.kind matches .cls | .struct_ | .iface | .enum_ then return .type (.decl d (args.map TyN.ty))
  if e.kind == .const && !e.typed then
    match ← .item (.alias d none) with
    | .named t => return .type (t.subst ((← paramsAt d).zip (args.map TyN.ty)))
    | .value => return .decl d args
    | .failed => .stop (.item (.alias d none))
  return .decl d args

/-- The member `n` of the class or struct `d` itself. -/
def ownMember (d : DeclId) (n : NameId) : J σ (Option (DeclId × Decl)) := do
  match ← .fact (.named d n) with
  | m :: _ => return (← decl? m).map (m, ·)
  | [] => return none

inductive Member where
  /-- With the arguments for the scope around it. -/
  | script (d : DeclId) (e : Decl) (args : List View)
  | host (owner : ClassRef) (m : HostMember)

/-- The member `n` that the class `c` has at `args`, from the nearest class that
declares it. `k` is more than there are classes. -/
def inherited (n : NameId) : Nat → ClassRef → List View → J σ (Option Member)
  | 0, .script d, _ => .stop (.item (.cls d))
  | k + 1, .script d, args => do
    match ← decl? d with
    | none => hostOf (.script d)
    | some _ =>
      match ← ownMember d n with
      | some (m, e) => return some (.script m e args)
      | none =>
        match ← .item (.base d) with
        | none => .stop (.item (.base d))
        | some b =>
          let σ' := (← paramsAt d).zip args
          inherited n k b.cls (b.args.map fun t => (plain t).subst σ')
  | _, .engine c, _ => hostOf (.engine c)
where
  hostOf (c : ClassRef) : J σ (Option Member) := do
    match ← .fact (.hostMember (.cls c) n) with
    | some (o, m) => return some (.host (o.getD c) m)
    | none => return none

def Member.static : Member → Bool
  | .script _ e _ => e.static || !(e.kind matches .var | .func | .signal | .field)
  | .host _ m => match m with
    | .method f => f.static
    | .prop .. | .signal _ => false
    | .const .. | .enum_ _ | .cls _ => true

/-- The class around the place, whose code it is (§2.4 point 1). -/
def classAt (p : Site) : J σ (Option DeclId) := ofFacts (fun v =>
  (v.around p.decl).find? fun a => (v.decl? a).any (·.kind == .cls))
  fun _ _ f => by simp only [Front.around_same f, Front.decl_same f]

/-- More than there are classes above any. -/
def walkBound : J σ Nat := ofFacts (·.walkBound) fun _ _ f => Front.walkBound_same f

def around (d : DeclId) : J σ (List DeclId) := ofFacts (·.around d) fun _ _ f => Front.around_same f d

/-- `c` or a script class above it is `m`. -/
def derives (m : DeclId) : Nat → DeclId → J σ Bool
  | 0, _ => pure false
  | k + 1, c =>
    if c == m then pure true
    else do
      match ← .item (.base c) with
      | some ⟨.script b, _⟩ => derives m k b
      | some _ => return false
      | none => .stop (.item (.base c))

/-- `MayUse`. It asks for the classes above only where nothing nearer decides. -/
def mayUse (p : Site) (d : DeclId) (e : Decl) : J σ Bool := do
  if d.file == p.decl.file || e.pub then return true
  let some m := e.parent | return true
  let some o ← decl? m | return true
  if o.kind != .cls then
    -- A struct's member, a case, or a field of a case: as public as the type.
    let (t, o) ← outward m o
    if o.pub || o.parent.isNone then return true
    match o.parent with
    | some c => above c t
    | none => return true
  else above m d
where
  /-- The type in a class that `m` is, or belongs to. -/
  outward (m : DeclId) (o : Decl) : J σ (DeclId × Decl) := do
    match o.kind, o.parent with
    | .case, some t => return (t, (← decl? t).getD o)
    | _, _ => return (m, o)
  above (m : DeclId) (_ : DeclId) : J σ Bool := do
    match ← classAt p with
    | some c => derives m (← walkBound) c
    | none => return false

/-- Lets `p` use what it has found, or says why not. -/
def Member.use (p : Site) (at_ : UInt32) (n : NameId) : Member → J σ Thing
  | .host o m => return match m with
    | .cls c => .type (.type (.cls c []))
    | .enum_ bitfield => .type (DeclView.enumNamed (match o with | .engine c => some c | _ => none) n bitfield)
    | m => .host (.cls o) n m
  | .script d e args => do
    if ← mayUse p d e then thingOf d e args
    else   .refuse (.notPub n) ⟨p.piece, .name at_⟩ [.code ⟨.decl d, if e.name.isSome then .name 0 else .node 0⟩]

/-- What a declaration around the place has under `n`: its own type parameters, and a
class or struct its members. `inner`: it is the one that the code belongs to; of the
others only what is static counts (§2.3 point 3). The second answer: there is one that
belongs to instances. -/
def levelOf (n : NameId) (inner : Bool) (d : DeclId) (e : Decl) : J σ (Option (Member ⊕ TypeParamId) × Bool) := do
  let m ← (match e.kind with
    | .cls => do inherited n (← walkBound) (.script d) (← argsAt d)
    | .struct_ => do
      let args ← argsAt d
      return (← ownMember d n).map fun (m, x) => .script m x args
    | _ => pure none : J σ (Option Member))
  match m with
  | some m => if inner || m.static then return (some (.inl m), false) else return (param e, true)
  | none => return (param e, false)
where
  argsAt (d : DeclId) : J σ (List View) := do return (← paramsAt d).map .param
  param (e : Decl) : Option (Member ⊕ TypeParamId) := (e.typeParams.idxOf? n).map fun i => .inr ⟨d, i⟩

/-- Why a name that was found nowhere can be there all the same: the parser has skipped
something in a class around the place or above it, or could not read a `class_name`
(`DeclView.nowhere`). -/
def hidden (ds : List DeclId) : J σ (Option Reason) := do
  for d in ds do
    if let some r ← up (← walkBound) d then return some r
  return (← .fact .headless).map .syntax
where
  up : Nat → DeclId → J σ (Option Reason)
    | 0, _ => pure none
    | k + 1, d => do
      let some e ← decl? d | return none
      if e.skipped then return some (.syntax d.file)
      if e.kind != .cls then return none
      match ← .item (.base d) with
      | some ⟨.script b, _⟩ => up k b
      | _ => return none

/-- Outside every class (§2.3 point 3). -/
def global (n : NameId) : J σ (Option Thing) := do
  match ← .fact (.global n) with
  | [] =>
    let text ← .fact (.text n)
    if Builtin.words.contains text then return some (.language text)
    return (Front.languageType text).map .type
  | .decl d :: _ => return some (.type (.decl d []))
  | .autoload c :: _ => return some (.autoload n c)
  | .host c :: _ =>
    match ← .fact (.hostClass c) with
    | some { singleton := true, .. } => return some (.singleton c)
    | _ => return some (.type (← ofFacts (·.classNamed c) fun _ _ f => Front.classNamed_same f c))
  | .enum_ bitfield :: _ => return some (.type (DeclView.enumNamed none n bitfield))
  | g :: _ => return some (.global n g)

/-- The case `n` of the enum that the case `d` belongs to, for the number of `d`: `ok`
for one that stands before it (§2.1.4 point 1), `error` for itself or a later one. -/
def caseBefore (d : DeclId) (n : NameId) : J σ (Option (Except DeclId DeclId)) := do
  let some { kind := .case, parent := some t, .. } ← decl? d | return none
  let mut before := true
  for m in ← .fact (.members t) do
    if m == d then before := false
    if (← decl? m).any (·.name == some n) then return some (if before then .ok m else .error m)
  return none

/-- A name alone that is no local. `called`: it stands before `(...)`, where a function
of the language or the engine goes before every member (§2.3 point 3). -/
def bare (p : Site) (called : Bool) (at_ : UInt32) (n : NameId) : J σ Thing := do
  if called then
    let text ← .fact (.text n)
    if Builtin.functions.contains text then return .language text
    if let .utility f :: _ ← .fact (.global n) then return .global n (.utility f)
  match ← caseBefore p.decl n with
  | some (.ok m) => return .decl m ((← paramsAt m).map .param)
  | some (.error m) => .refuse (.undeclared n) ⟨p.piece, .name at_⟩ [.code ⟨.decl m, .name 0⟩]
  | none => pure ()
  go true false (← around p.decl)
where
  go (inner instance_ : Bool) : List DeclId → J σ Thing
    | d :: ds => do
      match ← decl? d with
      | none => go inner instance_ ds
      | some e =>
        let (m, other) ← levelOf n inner d e
        match m with
        | some (.inr x) => return .type (.type (.param x))
        | some (.inl m) =>
          -- The innermost class: its instance members need `self`.
          if !m.static && !p.self then .refuse .noSelf ⟨p.piece, .node at_⟩
          else m.use p at_ n
        | none => go (inner && !(e.kind matches .cls | .struct_)) (instance_ || other) ds
    | [] => do
      match ← global n with
      | some t => return t
      | none =>
        if let some r ← hidden (← around p.decl) then .stop r
        else if instance_ then .refuse .noSelf ⟨p.piece, .node at_⟩
        else .refuse (.undeclared n) ⟨p.piece, .name at_⟩

/-! ### Members -/

/-- Of several members that upper bounds or parent interfaces give under one name, the
one that serves for all of them (§2.1.3 point 2, §2.7.3 point 1); `none` if there is no
such one. It rests on `Fulfils`, and is decided with the relations. -/
opaque mostSpecific (ms : List Member) : J σ (Option Member)

def Member.isSame : Member → Member → Bool
  | .script d _ as, .script e _ bs => d == e && as == bs
  | .host c m, .host d k => c == d && m == k
  | _, _ => false

def pick (ms : List Member) : J σ (Option (Option Member)) :=
  match ms with
  | [] => pure none
  | m :: rest => if rest.all m.isSame then pure (some (some m)) else do return some (← mostSpecific ms)

/-- The members `n` that an interface asks for itself, or else its parents
(§2.1.3 point 2). `k` is above its depth. -/
def ofIface (n : NameId) : Nat → DeclId → List View → J σ (List Member)
  | 0, _, _ => pure []
  | k + 1, i, args => do
    match ← ownMember i n with
    | some (m, e) => return [.script m e args]
    | none =>
      let h ← .item (.iface i)
      if h.fault then .stop (.item (.iface i))
      let σ' := (← paramsAt i).zip args
      let mut found := []
      for j in h.says.parents do
        found := found ++ (← ofIface n k j.iface (j.args.map fun t => (plain t).subst σ'))
      return found

/-- What the type `t` has under `n`: `none` if nothing, `some none` if it has several
and none serves for all. -/
def membersOf (n : NameId) (t : View) : J σ (Option (Option Member)) := do
  match t with
  | .cls c args => return (← inherited n (← walkBound) c args).map some
  | .iface i args =>
    match ← ofIface n (← .item (.iface i)).says.depth.succ i args with
    -- Every interface is below `Object` (§2.6.2 point 2).
    | [] => return (← inherited n 0 (.engine (← .fact (.name "Object"))) []).map some
    | ms => pick ms
  | .packedScene _ => return (← inherited n 0 (.engine (← .fact (.name "PackedScene"))) []).map some
  | .struct_ d args => return (← ownMember d n).map fun (m, e) => some (.script m e args)
  | .builtin b =>
    match ← .fact (.hostMember (.builtin b) n) with
    | some (_, m) => return some (some (.host (.engine 0) m))
    | none => return none
  | _ => return none

/-- `x.n` for a value of type `t`: a member of its class, interface, struct, record,
upper bounds, or of a type of the engine or the language. -/
def member (p : Site) (at_ : UInt32) (t : View) (n : NameId) : J σ Thing := do
  match t with
  | .record names types =>
    match names.idxOf? n with
    | some i => return .part i (types.getD i .void)
    | none => lacks
  | .param x =>
    let some b := (← .item (.params x.owner)).says[x.idx]? | lacks
    let mut found := []
    for u in b.uppers do
      match ← membersOf n (plain u.ty) with
      | some (some m) => found := found ++ [m]
      | some none => .refuse (.ambiguousMember n) ⟨p.piece, .name at_⟩
      | none => pure ()
    match ← pick found with
    | some (some m) => m.use p at_ n
    | some none => .refuse (.ambiguousMember n) ⟨p.piece, .name at_⟩
    | none => language
  | .builtin _ =>
    -- The language's table goes before the engine's (§3.5.2 point 2).
    let text ← .fact (.text n)
    if Builtin.hasMethod t text then return .language text
    match ← membersOf n t with
    | some (some (.host _ m)) => return .host (match t with | .builtin b => .builtin b | _ => default) n m
    | _ => language
  | t =>
    match ← membersOf n t with
    | some (some m) => m.use p at_ n
    | some none => .refuse (.ambiguousMember n) ⟨p.piece, .name at_⟩
    | none => language
where
  lacks {α : Type} : J σ α := .refuse (.noMember n (some t.ty)) ⟨p.piece, .name at_⟩
  language : J σ Thing := do
    let text ← .fact (.text n)
    if Builtin.hasMethod t text then return .language text
    if t matches .dict .. | .builtin .bareDict then return .key n
    if let .cls (.script d) _ := t then
      if let some r ← hidden [d] then .stop r
    lacks

end

end Check
