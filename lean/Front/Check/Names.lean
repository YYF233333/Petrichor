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
  /-- In the number of the case `d`: the cases of its enum that stand before it
  (§2.1.4 point 1). -/
  | cases (d : DeclId)
  /-- The type parameters of the declaration, and, if it is a class or a struct, its
  members with the inherited ones. -/
  | own (d : DeclId)
  /-- Of a class further out: only what is static. -/
  | outer (d : DeclId)
  deriving DecidableEq, Repr

/-- The scopes around a declaration, the nearest first. The locals of the code come
before them, and behind them what stands outside every class (`global`). The first
class or struct on the way out is the one the code belongs to. -/
def scopesIn (v : DeclView) : Bool → List DeclId → List Scope
  | _, [] => []
  | inner, d :: ds =>
    let isOwner := (v.decl? d).any fun e => e.kind == .cls || e.kind == .struct_
    (if inner then .own d else .outer d) :: scopesIn v (inner && !isOwner) ds

def scopes (v : DeclView) (p : Site) : List Scope :=
  (if (v.decl? p.decl).any (·.kind == .case) then [.cases p.decl] else []) ++
    scopesIn v true (v.around p.decl)

/-- A type without signals of its own, as a view. -/
def plain (t : Ty) : View := Ty.named [] t

/-- The arguments `as` that a declaration writes for one above it, where its own
parameters `ps` stand for `args`. -/
def through (ps : List TypeParamId) (args : List View) (as : List Ty) : List View :=
  as.map fun t => (plain t).subst (ps.zip args)

/-- The type parameters in scope in `d`, the outermost first. The facts say which
there are; only their constraints are items. -/
def _root_.Front.DeclView.scopeIds (v : DeclView) (d : DeclId) : List TypeParamId :=
  (v.around d).reverse.flatMap fun e => (List.range (v.arity e)).map (⟨e, ·⟩)

inductive Member where
  /-- With the arguments for the scope around it. -/
  | script (d : DeclId) (e : Decl) (args : List View)
  | host (owner : ClassRef) (m : HostMember)

/-- It is there without an instance. -/
def Member.static : Member → Bool
  | .script _ e _ => e.static || !(e.kind matches .var | .func | .signal | .field)
  | .host _ m => match m with
    | .method f => f.static
    | .prop .. | .signal _ => false
    | .const .. | .enum_ _ | .cls _ => true

/-- `x` is the member `n` of the class `c` at `args`: its own, or else what its base
has (§2.2 point 2: a class below cannot declare the name again, but for a method). -/
inductive Inherits (v : DeclView) (n : NameId) : ClassRef → List View → Member → Prop where
  | own {d m : DeclId} {o e : Decl} {args : List View} :
      v.decl? d = some o → (v.fact (.named d n)).head? = some m → v.decl? m = some e →
      Inherits v n (.script d) args (.script m e args)
  | up {d : DeclId} {o : Decl} {args : List View} {b : ClassApp} {x : Member} :
      v.decl? d = some o → v.fact (.named d n) = [] → v.item (.base d) = some b →
      Inherits v n b.cls (through (v.scopeIds d) args b.args) x → Inherits v n (.script d) args x
  | host {c : ClassRef} {args : List View} {o : Option ClassRef} {m : HostMember} :
      (∀ d, c = .script d → v.decl? d = none) → v.fact (.hostMember (.cls c) n) = some (o, m) →
      Inherits v n c args (.host (o.getD c) m)

/-- The class or struct `d` has the member `m` under `n`. A struct inherits none. -/
def MemberOf (v : DeclView) (n : NameId) (d : DeclId) (e : Decl) (m : Member) : Prop :=
  let args := (v.scopeIds d).map .param
  match e.kind with
  | .cls => Inherits v n (.script d) args m
  | .struct_ => ∃ x o, (v.fact (.named d n)).head? = some x ∧ v.decl? x = some o ∧ m = .script x o args
  | _ => False

def isNamed (v : DeclView) (n : NameId) (d : DeclId) : Bool := (v.decl? d).any (·.name == some n)

/-- What a scope has under a name. -/
inductive Found where
  | member (m : Member)
  | param (x : TypeParamId)

/-- The scope `l` has `f` under `n`. What only instances have, a class further out does
not offer (§2.3 point 3). Of a type parameter and a member of one name, a value is the
member (§2.3 point 6). -/
inductive Has (v : DeclView) (n : NameId) : Scope → Found → Prop where
  | case {d m : DeclId} {e : Decl} :
      (v.casesBefore d).find? (isNamed v n) = some m → v.decl? m = some e →
      Has v n (.cases d) (.member (.script m e ((v.scopeIds m).map .param)))
  | own {d : DeclId} {e : Decl} {m : Member} :
      v.decl? d = some e → MemberOf v n d e m → Has v n (.own d) (.member m)
  | outer {d : DeclId} {e : Decl} {m : Member} :
      v.decl? d = some e → MemberOf v n d e m → m.static = true → Has v n (.outer d) (.member m)
  | ownParam {d : DeclId} {e : Decl} {i : Nat} :
      v.decl? d = some e → (∀ m, ¬ MemberOf v n d e m) → e.typeParams.idxOf? n = some i →
      Has v n (.own d) (.param ⟨d, i⟩)
  | outerParam {d : DeclId} {e : Decl} {i : Nat} :
      v.decl? d = some e → (∀ m, MemberOf v n d e m → m.static = false) → e.typeParams.idxOf? n = some i →
      Has v n (.outer d) (.param ⟨d, i⟩)

/-- The scripts' class `c` is `m` or derives from it. -/
inductive Derives (v : DeclView) (m : DeclId) : DeclId → Prop where
  | refl : Derives v m m
  | up {c b : DeclId} {args : List Ty} :
      v.item (.base c) = some ⟨.script b, args⟩ → Derives v m b → Derives v m c

/-- The class around the place, whose code it is (§2.4 point 1). -/
def classOf (v : DeclView) (p : Site) : Option DeclId :=
  (v.around p.decl).find? fun a => (v.decl? a).any (·.kind == .cls)

/-- The class `c` has itself a method `n` that is marked `pub`. -/
def publicHere (v : DeclView) (n : NameId) (c : DeclId) : Bool :=
  (v.fact (.named c n)).any fun m => (v.decl? m).any fun e => e.kind == .func && e.pub

/-- `p` may use the member `d` (§2.4): it stands in the same file, or its class derives
from the one that declares `d`, or `d` is public. A method that overrides a public one is
public without saying so (§2.4 point 4); `_init` overrides nothing. What belongs to a struct, an interface
or an enum is as public as that type (§2.4 point 2), and the class of a file is there
for all. -/
inductive MayUse (v : DeclView) (p : Site) : DeclId → Prop where
  | file {d : DeclId} : d.file = p.decl.file → MayUse v p d
  | pub {d : DeclId} {e : Decl} : v.decl? d = some e → e.pub = true → MayUse v p d
  | top {d : DeclId} {e : Decl} : v.decl? d = some e → e.parent = none → MayUse v p d
  | derived {d m c : DeclId} {e o : Decl} :
      v.decl? d = some e → e.parent = some m → v.decl? m = some o → o.kind = .cls →
      classOf v p = some c → Derives v m c → MayUse v p d
  | overrides {d m b : DeclId} {e o : Decl} {n : NameId} :
      v.decl? d = some e → e.kind = .func → e.name = some n → n ≠ v.name "_init" →
      e.parent = some m → v.decl? m = some o → o.kind = .cls →
      Derives v b m → publicHere v n b = true → MayUse v p d
  | part {d m : DeclId} {e o : Decl} :
      v.decl? d = some e → e.parent = some m → v.decl? m = some o → o.kind ≠ .cls → MayUse v p m →
      MayUse v p d

/-! ## The lookups

`σ` is any state: what they find does not depend on it. A lookup goes scope by scope
and stops at the first that has the name, so it asks for nothing further out
(§2.3 point 4). -/

section
variable {σ : Type} [Info σ]

abbrev J (σ : Type) [Info σ] := Judge σ

@[inline] def decl? (d : DeclId) : J σ (Option Decl) := .fact (.decl d)

def Env.ids (Δ : Env) : List TypeParamId := Δ.map (·.id)

def paramsAt (d : DeclId) : J σ (List TypeParamId) := ofFacts (·.scopeIds d)
  fun _ _ f => by simp only [DeclView.scopeIds, Front.around_same f, Front.arity_same f]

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
        | some b => inherited n k b.cls (through (← paramsAt d) args b.args)
  | _, .engine c, _ => hostOf (.engine c)
where
  hostOf (c : ClassRef) : J σ (Option Member) := do
    match ← .fact (.hostMember (.cls c) n) with
    | some (o, m) => return some (.host (o.getD c) m)
    | none => return none

def classAt (p : Site) : J σ (Option DeclId) := ofFacts (classOf · p)
  fun _ _ f => by simp only [classOf, Front.around_same f, Front.decl_same f]

/-- More than there are classes above any. -/
def walkBound : J σ Nat := ofFacts (·.walkBound) fun _ _ f => Front.walkBound_same f

def around (d : DeclId) : J σ (List DeclId) := ofFacts (·.around d) fun _ _ f => Front.around_same f d

/-- `test` holds of `c` or of a script class above it. -/
def climb (test : DeclId → J σ Bool) : Nat → DeclId → J σ Bool
  | 0, _ => pure false
  | k + 1, c => do
    if ← test c then return true
    match ← .item (.base c) with
    | some ⟨.script b, _⟩ => climb test k b
    | some _ => return false
    | none => .stop (.item (.base c))

/-- `MayUse`. It asks for the classes above only where nothing nearer decides. -/
def mayUse (p : Site) (d : DeclId) : J σ Bool := do
  if d.file == p.decl.file then return true
  go (← around d)
where
  /-- `ds` are a declaration and those around it. -/
  go : List DeclId → J σ Bool
    | [] => pure true
    | d :: ds => do
      let e ← decl? d
      if e.any (·.pub) then return true
      match ds with
      | [] => return true
      | m :: _ =>
        if (← decl? m).any (·.kind == .cls) then
          if ← derives m then return true
          overrides e m
        else go ds
  /-- The class around the place is `m` or derives from it. -/
  derives (m : DeclId) : J σ Bool := do
    match ← classAt p with
    | some c => climb (fun x => pure (x == m)) (← walkBound) c
    | none => return false
  /-- `e` is a method of the class `m`, and public because of what it overrides. -/
  overrides (e : Option Decl) (m : DeclId) : J σ Bool := do
    match e with
    | some { kind := .func, name := some n, .. } =>
      if n == (← .fact (.name "_init")) then return false
      climb (fun c => ofFacts (publicHere · n c) fun _ _ f => by simp only [publicHere, DeclView.decl?, f]) (← walkBound) m
    | _ => return false

/-- Lets `p` use what it has found, or says why not. -/
def Member.use (p : Site) (at_ : UInt32) (n : NameId) : Member → J σ Thing
  | .host o m => return match m with
    | .cls c => .type (.type (.cls c []))
    | .enum_ bitfield => .type (DeclView.enumNamed (match o with | .engine c => some c | _ => none) n bitfield)
    | m => .host (.cls o) n m
  | .script d e args => do
    if ← mayUse p d then thingOf d e args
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
    -- As a value, a function of the language is a name like any other (§2.3 point 3).
    if Builtin.words.contains text || Builtin.functions.contains text then return some (.language text)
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
def caseBefore (d : DeclId) (n : NameId) : J σ (Option (Except DeclId DeclId)) := ofFacts (fun v =>
    match v.decl? d with
    | some { kind := .case, parent := some t, .. } =>
      match (v.casesBefore d).find? (isNamed v n) with
      | some m => some (.ok m)
      | none => ((v.fact (.members t)).find? (isNamed v n)).map .error
    | _ => none)
  fun v w f => by
    have named : isNamed v n = isNamed w n := funext fun m => by simp only [isNamed, DeclView.decl?, f]
    simp only [DeclView.casesBefore, named, DeclView.decl?, f]

/-- `n(...)`: a function of the language or the engine goes before everything that is
nearer, **locals too** (§2.3 point 3). So whoever checks a direct call asks this first,
and only on `none` looks for a local and then asks `bare`. -/
def calledByName (n : NameId) : J σ (Option Thing) := do
  let text ← .fact (.text n)
  if Builtin.functions.contains text then return some (.language text)
  -- An autoload of that name does not hide it either.
  return (← .fact (.global n)).findSome? fun
    | .utility f => some (.global n (.utility f))
    | _ => none

/-- A name alone, once it is known to be no local and, before `(...)`, no function that
`calledByName` finds. It fails with `undeclared`, `laterCase`, `notPub`, `noSelf` or the
reason of an item. -/
def bare (p : Site) (at_ : UInt32) (n : NameId) : J σ Thing := do
  match ← caseBefore p.decl n with
  | some (.ok m) => return .decl m ((← paramsAt m).map .param)
  | some (.error m) => .refuse (.laterCase n) ⟨p.piece, .name at_⟩ [.code ⟨.decl m, .name 0⟩]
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
      let ps ← paramsAt i
      let mut found := []
      for j in h.says.parents do
        found := found ++ (← ofIface n k j.iface (through ps args j.args))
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

/-! ### Of a type -/

/-- The nearest `_init` of the scripts' classes from `c` up, with its owner's
arguments (§2.4 point 1), and where the scripts end. -/
def nearestInit (init : NameId) : Nat → ClassRef → List View → J σ (Option (DeclId × List View))
  | 0, .script d, _ => .stop (.item (.cls d))
  | k + 1, .script d, args => do
    let some _ ← decl? d | return none
    match ← ownMember d init with
    | some (m, _) => return some (m, args)
    | none =>
      match ← .item (.base d) with
      | none => .stop (.item (.base d))
      | some b => nearestInit init k b.cls (through (← paramsAt d) args b.args)
  | _, .engine _, _ => pure none

/-- `T.n`: a static member, a case, a type in it, or `new`. A generic declaration whose
arguments are left out gets its own parameters for them, which the call then finds
(§3.5.4). -/
def static (p : Site) (at_ : UInt32) (t : Named) (n : NameId) : J σ Thing := do
  let own (d : DeclId) (outer : List Ty) : J σ (List View) := do
    return outer.map plain ++ (← ofFacts (fun v => (List.range (v.arity d)).map fun i => (TyN.param ⟨d, i⟩ : View))
      fun _ _ f => by simp only [Front.arity_same f])
  match t with
  | .decl d outer => do
    let some e ← decl? d | lacks none
    let args ← own d outer
    match e.kind with
    | .cls => cls (.script d) args
    | .enum_ | .struct_ => ofDecl d args (tyOf e.kind d args)
    | _ => lacks none
  | .type (.cls c args) => cls c (args.map plain)
  | .type (.struct_ d args) => ofDecl d (args.map plain) (some (.struct_ d args))
  | .type (.enum_ (.script d) args) => ofDecl d (args.map plain) (some (.enum_ (.script d) args))
  | .type (.enum_ (.engine o e) as) =>
    match ← .fact (.hostEnum o e) with
    | some h =>
      match h.cases.lookup n with
      | some k => return .global n (.const (.enum_ (.engine o e) []) (some k))
      | none => lacks (some (.enum_ (.engine o e) as))
    | none => lacks none
  | .type (.builtin b) =>
    match ← .fact (.hostMember (.builtin b) n) with
    | some (_, .enum_ bitfield) =>
      return .type (← ofFacts (fun v => DeclView.enumNamed (some (v.builtinName b)) n bitfield)
        fun _ _ f => by simp only [Front.builtinName_same f])
    | some (_, m) => host (.builtin b) m
    | none => word
  | .packedScene => cls (.engine (← .fact (.name "PackedScene"))) []
  | _ => word
where
  tyOf (k : DeclKind) (d : DeclId) (args : List View) : Option Ty := DeclView.tyOf k d (args.map TyN.ty)
  lacks {α : Type} (t : Option Ty) : J σ α := .refuse (.noMember n t) ⟨p.piece, .name at_⟩
  /-- `Task.all`, `Callable`'s and the other types' own words. -/
  word : J σ Thing := do
    let text ← .fact (.text n)
    if Builtin.hasStatic t text then return .language text
    lacks (match t with | .type t => some t | _ => none)
  host (h : HostRef) (m : HostMember) : J σ Thing := do
    if (Member.host default m).static then return .host h n m
    else .refuse .noSelf ⟨p.piece, .node at_⟩
  ofDecl (d : DeclId) (args : List View) (t : Option Ty) : J σ Thing := do
    -- In the number of a case, its own enum has only the cases before it (§2.1.4 point 1).
    if (← decl? p.decl).any fun e => e.kind == .case && e.parent == some d then
      if let some (.error m) ← caseBefore p.decl n then
        .refuse (.laterCase n) ⟨p.piece, .name at_⟩ [.code ⟨.decl m, .name 0⟩]
    match ← ownMember d n with
    | some (m, e) =>
      if (Member.script m e args).static then (Member.script m e args).use p at_ n
      else .refuse .noSelf ⟨p.piece, .node at_⟩
    | none => lacks t
  cls (c : ClassRef) (args : List View) : J σ Thing := do
    if n == (← .fact (.name "new")) then create c args
    else
      match ← inherited n (← walkBound) c args with
      | some m => if m.static then m.use p at_ n else .refuse .noSelf ⟨p.piece, .node at_⟩
      | none =>
        if let .script d := c then
          if let some r ← hidden [d] then .stop r
        lacks (some (.cls c (args.map TyN.ty)))
  /-- `C.new` is as public as the nearest `_init`, and public without one (§2.4
  point 1). What an engine class or an external script takes, the host says. -/
  create (c : ClassRef) (args : List View) : J σ Thing := do
    match c with
    | .engine _ => create' c args
    | .script d =>
      if (← decl? d).isNone then create' c args
      else
        match ← nearestInit (← .fact (.name "_init")) (← walkBound) c args with
        | none => return .new { cls := c, args, init := none }
        | some (m, as) =>
          if ← mayUse p m then return .new { cls := c, args, init := some (m, as) }
          else .refuse (.notPub n) ⟨p.piece, .name at_⟩ [.code ⟨.decl m, .name 0⟩]
  create' (c : ClassRef) (args : List View) : J σ Thing := do
    match ← .fact (.hostClass c) with
    | some { create := some _, .. } => return .new { cls := c, args, init := none }
    | _ => lacks (some (.cls c (args.map TyN.ty)))

/-! ### `super` -/

/-- `super.m`: the nearest `n` above the class around the place (§2.6.3 point 3).
Whether it is a method, and has a body, the call tells. -/
def above (p : Site) (at_ : UInt32) (n : NameId) : J σ Thing := do
  let some c ← classAt p | .refuse .noSelf ⟨p.piece, .node at_⟩
  if !p.self then .refuse .noSelf ⟨p.piece, .node at_⟩
  match ← .item (.base c) with
  | none => .stop (.item (.base c))
  | some b =>
    match ← inherited n (← walkBound) b.cls (b.args.map plain) with
    | some m => m.use p at_ n
    | none =>
      if let some r ← hidden [c] then .stop r
      else .refuse (.noMember n (some b.ty)) ⟨p.piece, .name at_⟩

end

end Check
