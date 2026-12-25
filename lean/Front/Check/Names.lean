import Front.Check.State
import Front.Proof.FactReads
import Front.Check.Builtin
import Front.Check.Serves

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
def plain (t : Ty) : View := t.unnamed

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

/-- It is there without an instance. What nobody knows is left to `Member.use`. -/
def Member.static : Member → Bool
  | .script _ e _ => e.static || !(e.kind matches .var | .func | .signal | .field)
  | .host _ m => match m with
    | .method f => f.static
    | .prop .. | .signal _ => false
    | .const .. | .enum_ _ | .cls _ | .unknown => true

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
      v.decl? d = some e → e.kind = .func → e.name = some n → n ≠ Front.Word._init →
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
variable {σ : Type}

abbrev J (σ : Type) := Judge σ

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

/-! ### Up the bases

Whatever looks for something above a class goes up with `ascend`, which ends at a circle.
A walk that ended there only by a bound on the number of classes would go round as often
as the project has classes, and that for every name. -/

/-- At a class a search ends with an answer, or goes on to the base. -/
inductive Ascent (α β : Type) where
  | done (b : β)
  | on (a : α)

/-- From the class `c` to its base and on, the nearest first. `a` is what the search
carries along. `look` says what happens at a class of this language, `next` what becomes
of `a` on the way to its base, given the type arguments in `extends`, and `top` what
happens at the first class that is none of this language.

It stops at a base that is not known and at a class that comes again, one in `seen`: each
has an error of its own. `k` is more than there are classes, so it never runs out. -/
@[specialize] def ascend {α β : Type} (look : α → DeclId → Decl → J σ (Ascent α β)) (next : α → DeclId → List Ty → J σ α)
    (top : α → ClassRef → J σ β) : Nat → α → ClassRef → (seen : List DeclId) → J σ β
  | _, a, .engine c, _ => top a (.engine c)
  | 0, _, .script d, _ => .stop (.item (.cls d))
  | k + 1, a, .script d, seen => do
    if seen.contains d then .stop (.item (.cls d))
    match ← decl? d with
    | none => top a (.script d)
    | some e =>
      match ← look a d e with
      | .done b => return b
      | .on a =>
        match ← .item (.base d) with
        | none => .stop (.item (.base d))
        | some b => ascend look next top k (← next a d b.args) b.cls (d :: seen)

/-- `next` for a search that carries the type arguments of the class. -/
def baseArgs (args : List View) (d : DeclId) (as : List Ty) : J σ (List View) := do
  return through (← paramsAt d) args as

/-- The member `n` that the class `c` has at `args`, from the nearest class that
declares it. -/
def inherited (n : NameId) (k : Nat) (c : ClassRef) (args : List View) (seen : List DeclId := []) :
    J σ (Option Member) :=
  ascend look baseArgs (fun _ => hostOf) k args c seen
where
  look (args : List View) (d : DeclId) (_ : Decl) : J σ (Ascent (List View) (Option Member)) := do
    match ← ownMember d n with
    | some (m, e) => return .done (some (.script m e args))
    | none => return .on args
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
def climb (test : DeclId → J σ Bool) (k : Nat) (c : DeclId) : J σ Bool :=
  ascend (fun _ d _ => do return if ← test d then .done true else .on ()) (fun _ _ _ => pure ()) (fun _ _ => pure false)
    k () (.script c) []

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
      if n == Front.Word._init then return false
      climb (fun c => ofFacts (publicHere · n c) fun _ _ f => by simp only [publicHere, DeclView.decl?, f]) (← walkBound) m
    | _ => return false

/-- §2.4.1: the place `p` has the right to what it names at the node `at_`, the declaration `d`, or
one of `others` has it. Every step of a path comes here, in an expression by `Member.use` and in a
written type by `rights_2_4_1`. -/
def mayName_2_4_1 (p : Site) (at_ : UInt32) (n : NameId) (d : DeclId) (e : Decl) (others : List DeclId := []) : J σ Unit := do
  if ← mayUse p d then return
  for o in others do
    if ← mayUse { p with decl := o } d then return
  .refuse (.notPub n) ⟨p.piece, .name at_⟩ [.code ⟨.decl d, if e.name.isSome then .name 0 else .node 0⟩]

/-- Lets `p` use what it has found, or says why not. -/
def Member.use (p : Site) (at_ : UInt32) (n : NameId) : Member → J σ Thing
  | .host o m => match m with
    | .cls c => return .type (.type (.cls c []))
    | .enum_ bitfield => return .type (DeclView.enumNamed (match o with | .engine c => some c | _ => none) n bitfield)
    | .unknown => .refuse (.unknownMember n o) ⟨p.piece, .name at_⟩
    | m => return .host (.cls o) n m
  | .script d e args => do
    mayName_2_4_1 p at_ n d e
    thingOf d e args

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
  look (_ : Unit) (d : DeclId) (e : Decl) : J σ (Ascent Unit (Option Reason)) := pure <|
    if e.skipped then .done (some (.syntax d.file)) else if e.kind != .cls then .done none else .on ()
  up (k : Nat) (d : DeclId) : J σ (Option Reason) :=
    ascend look (fun _ _ _ => pure ()) (fun _ _ => pure none) k () (.script d) []

/-- Outside every class (§2.3 point 3). `at_`: where the name stands. -/
def global (at_ : Place) (n : NameId) : J σ (Option Thing) := do
  let meanings ← .fact (.global n)
  if let some d := Front.disputed meanings then .stop (.item (.legal d))
  match meanings with
  | [] =>
    -- As a value, a function of the language is a name like any other (§2.3 point 3).
    if n < Front.hiddenWords then return some (.language n)
    -- The other names that the language knows have fixed numbers too.
    return (Front.words[n.toNat]?).bind Front.languageType |>.map .type
  | .decl d :: _ => return some (.type (.decl d []))
  | .autoload c :: _ => return some (.autoload n c)
  | .host c :: _ =>
    match ← .fact (.hostClass c) with
    | some { singleton := true, .. } => return some (.singleton c)
    | _ => return some (.type (← ofFacts (·.classNamed c) fun _ _ f => Front.classNamed_same f c))
  | .enum_ bitfield :: _ => return some (.type (DeclView.enumNamed none n bitfield))
  -- It hides what is behind it, and what it is itself nobody has said.
  | .unsupplied what :: _ => .refuse (.internal what.text) at_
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
  if Builtin.isFunction n then return some (.language n)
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
      match ← global ⟨p.piece, .node at_⟩ n with
      | some t => return t
      | none =>
        if let some r ← hidden (← around p.decl) then .stop r
        else if instance_ then .refuse .noSelf ⟨p.piece, .node at_⟩
        else .refuse (.undeclared n) ⟨p.piece, .name at_⟩

/-! ### Members -/

def Member.isSame : Member → Member → Bool
  | .script d _ as, .script e _ bs => d == e && as == bs
  | .host c m, .host d k => c == d && m == k
  | _, _ => false

/-- What it says of its name, at its type arguments. -/
def Member.says : Member → J σ MemberKind
  | .script m e args => do
    let some c := e.parent | return .other
    return (← saidBy c m e).subst ((← paramsAt c).zip (args.map TyN.ty))
  | .host _ m => return (DeclView.hostMember m).kind

/-- §2.1.3 point 2, §2.7.3 point 1: of the members that several upper bounds or parent interfaces
have under one name, the one that serves for all, for the code of `d`. -/
def Member.forAll (d : DeclId) (ms : List Member) : J σ (Option Member) := do
  match ms with
  | [] => return none
  | m :: rest =>
    if rest.all m.isSame then return some m
    oneServing (← scopeEnv d) (← ms.mapM fun m => return (m, ← m.says))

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

/-- What the type `t` has under `n`. Of an interface these are all that it asks for, which one of
them serves (`Member.forAll`). -/
def membersOf (n : NameId) (t : View) : J σ (List Member) := do
  match t with
  | .cls c args =>
    match ← inherited n (← walkBound) c args with
    | some m =>
      -- `new` belongs to the class of an external script, and not to its objects.
      if n == Front.Word.new && m matches .host (.script _) _ then return []
      return [m]
    | none => return []
  | .iface i args =>
    match ← ofIface n (← .item (.iface i)).says.depth.succ i args with
    -- Every interface is below `Object` (§2.6.2 point 2).
    | [] => return (← inherited n 0 (.engine Front.Word.Object) []).toList
    | ms => return ms
  | .packedScene _ => return (← inherited n 0 (.engine Front.Word.PackedScene) []).toList
  | .struct_ d args => return ((← ownMember d n).map fun (m, e) => .script m e args).toList
  | .builtin b => return ((← .fact (.hostMember (.builtin b) n)).map fun (_, m) => .host (.engine 0) m).toList
  | _ => return []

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
    for u in b.uppers do found := found ++ (← membersOf n (plain u.ty))
    if found.isEmpty then return ← language
    let some m ← Member.forAll p.decl found | .refuse (.ambiguousMember n) ⟨p.piece, .name at_⟩ (there found)
    sameNames found
    m.use p at_ n
  | .builtin _ =>
    -- The language's table goes before the engine's (§3.5.2 point 2).
    if Builtin.hasMethod t.ty n then return .language n
    match ← membersOf n t with
    | [.host _ m] => return .host (match t with | .builtin b => .builtin b | _ => default) n m
    | _ => language
  | .array _ | .dict .. =>
    if Builtin.hasMethod t.ty n then return .language n
    -- What the language does not say of them, the engine does of the bare one.
    let bare : HostRef := .builtin (if t matches .array _ then .bareArray else .bareDict)
    match ← .fact (.hostMember bare n) with
    | some (_, .method f) => return .host bare n (.method f)
    | _ => language
  | .func async .. =>
    if Builtin.hasMethod t.ty n then return .language n
    -- The others are those of the `Callable` that a synchronous one is handed over as (§3.3 point 1).
    if async then lacks
    match ← .fact (.hostMember (.builtin .bareCallable) n) with
    | some (_, .method f) => return .host (.builtin .bareCallable) n (.method f)
    | _ => lacks
  | .signal .. =>
    if Builtin.hasMethod t.ty n then return .language n
    match ← .fact (.hostMember (.builtin .bareSignal) n) with
    | some (_, .method f) => return .host (.builtin .bareSignal) n (.method f)
    | _ => lacks
  | t =>
    -- `scene.instantiate()` knows the root that the engine's method does not.
    if t matches .packedScene _ then if Builtin.hasMethod t.ty n then return .language n
    let found ← membersOf n t
    -- If none serves for all, the interface has the error (`parentsClash`).
    match (← Member.forAll p.decl found) <|> found.head? with
    | some m =>
      sameNames found
      m.use p at_ n
    | none => language
where
  there (ms : List Member) : List Stand := ms.filterMap fun
    | .script d .. => some (.code ⟨.decl d, .name 0⟩)
    | .host .. => none
  /-- What several signals of one type give, has only the names that all have (§3.4.3). -/
  sameNames (ms : List Member) : J σ Unit := do
    let names := ms.filterMap fun
      | .script _ e _ => if e.kind == .signal then some (e.params.map (·.name)) else none
      | .host .. => none
    if names.any (some · != names.head?) then .refuse (.internal "names: not written yet") ⟨p.piece, .name at_⟩
  lacks {α : Type} : J σ α := .refuse (.noMember n (some t.ty)) ⟨p.piece, .name at_⟩
  language : J σ Thing := do
    if Builtin.hasMethod t.ty n then return .language n
    if t matches .dict .. | .builtin .bareDict then return .key n
    if let .cls (.script d) _ := t then
      if let some r ← hidden [d] then .stop r
    lacks

/-! ### Of a type -/

/-- The nearest `_init` of the scripts' classes from `c` up, with its owner's
arguments (§2.4 point 1), and where the scripts end. -/
def nearestInit (k : Nat) (c : ClassRef) (args : List View) : J σ (Option (DeclId × List View)) :=
  ascend (fun args d _ => do
      match ← ownMember d Front.Word._init with
      | some (m, e) => return if e.isInit then .done (some (m, args)) else .on args
      | none => return .on args)
    baseArgs (fun _ _ => pure none) k args c []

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
      return .type (DeclView.enumNamed (some (Front.builtinName b)) n bitfield)
    | some (_, m) => host (.builtin b) m
    | none => word
  | .packedScene => cls (.engine Front.Word.PackedScene) []
  | _ => word
where
  tyOf (k : DeclKind) (d : DeclId) (args : List View) : Option Ty := DeclView.tyOf k d (args.map TyN.ty)
  lacks {α : Type} (t : Option Ty) : J σ α := .refuse (.noMember n t) ⟨p.piece, .name at_⟩
  /-- `Task.all`, `Callable`'s and the other types' own words. -/
  word : J σ Thing := do
    if Builtin.hasStatic t n then return .language n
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
    | none => if n == Front.Word.try_from then return .language n else lacks t
  cls (c : ClassRef) (args : List View) : J σ Thing := do
    if n == Front.Word.new then create c args
    else
      match ← inherited n (← walkBound) c args with
      | some m => if m.static then m.use p at_ n else .refuse .noSelf ⟨p.piece, .node at_⟩
      | none =>
        if let .script d := c then
          if let some r ← hidden [d] then .stop r
        if n == Front.Word.try_from then return .language n
        if let some m ← tryForm c then return m
        lacks (some (.cls c (args.map TyN.ty)))
  /-- `FileAccess.try_open`: a static method of the engine that also says why it gives nothing
  (§6.2 point 3). The engine has no method of this name, so it comes with the one that is
  behind it. -/
  tryForm (c : ClassRef) : J σ (Option Thing) := do
    let some of := (← .fact (.text n)).dropPrefix? "try_" | return none
    match ← .fact (.hostMember (.cls c) (← .fact (.name of.toString))) with
    | some (o, .method f) => return if f.error.isSome then some (.host (.cls (o.getD c)) n (.method f)) else none
    | _ => return none
  /-- `C.new` is as public as the nearest `_init`, and public without one (§2.4
  point 1). What an engine class or an external script takes, the host says: there
  `new` is a static method of the script. -/
  create (c : ClassRef) (args : List View) : J σ Thing := do
    match c with
    | .engine _ =>
      match ← .fact (.hostClass c) with
      | some { create := some _, .. } => return .new { cls := c, args, init := none }
      | _ => lacks (some (.cls c (args.map TyN.ty)))
    | .script d =>
      if (← decl? d).isNone then
        match ← .fact (.hostMember (.cls c) n) with
        | some (o, m) => (Member.host (o.getD c) m).use p at_ n
        | none => lacks (some (.cls c (args.map TyN.ty)))
      else
        let init ← nearestInit (← walkBound) c args
        if let some (m, _) := init then
          if let some e ← decl? m then mayName_2_4_1 p at_ n m e
        return .new { cls := c, args, init }

/-! ### `super` -/

/-- `super.m`: the nearest `n` above the class around the place (§2.6.3 point 3), a static one where there is
no object. Whether it is a method, and has a body, the call tells. -/
def above (p : Site) (at_ : UInt32) (n : NameId) : J σ Thing := do
  let some c ← classAt p | .refuse .noSelf ⟨p.piece, .node at_⟩
  match ← .item (.base c) with
  | none => .stop (.item (.base c))
  | some b =>
    match ← inherited n (← walkBound) b.cls (b.args.map plain) with
    | some m => if !m.static && !p.self then .refuse .noSelf ⟨p.piece, .node at_⟩ else m.use p at_ n
    | none =>
      if let some r ← hidden [c] then .stop r
      else .refuse (.noMember n (some b.ty)) ⟨p.piece, .name at_⟩

end

end Check
