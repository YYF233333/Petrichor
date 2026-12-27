module

public import Types.Spec.Assign

public section

/-
When a type meets the constraints of a parameter, when a method may stand for
another (§2.6.3), and when two object types can hold of one object
(§3.1.3, first point).
-/

namespace Types

/-! ## Constraints and methods -/

/-- By its constraints, only a type of which a value can be built stands for the
parameter `p` (03:315): an object, one that crosses to the host, or one that
`Default` accepts, which asks for this. `Satisfies.builds` proves it. `Ord` is
none of these: `struct Loop: var next: Loop` compares by its field, and has no
value (`SpecAudit.ord_builds_nothing`). -/
def Env.builds (Δ : Env) (p : TypeParamId) : Prop :=
  ∃ b, Δ.bound? p = some b ∧
    (b.uppers ≠ [] ∨ .default ∈ b.caps ∨ .native ∈ b.caps ∨ .nativeKey ∈ b.caps)

/-- `args` meet every constraint of `ps` (02:285). A generic body may make the
default value of an `X: Default`, so a value of the argument has to be one
that can be built (03:315). -/
def Satisfies (H : Hier) (Δ : Env) (ps : List TypeParam) (args : List Ty) : Prop :=
  args.length = ps.length ∧
  ∀ p a, (p, a) ∈ ps.zip args →
    (∀ u ∈ p.bound.uppers, Sub H Δ a (u.ty.subst (.of ps args))) ∧
    (∀ c ∈ p.bound.caps, Has H Δ c.facet a) ∧
    (.default ∈ p.bound.caps → Finite H Δ.builds a)

def TypeParam.ty (p : TypeParam) : Ty := .param p.id

/-- `m`'s signature with its own type parameters called `qs`. -/
def MethodSig.at (m : MethodSig) (qs : List TypeParam) : FuncSig :=
  m.sig.subst (.of m.typeParams (qs.map TypeParam.ty))

/-- The `i`-th own type parameter of a method, once the declaration around it
has its type arguments. No source declares it. -/
def ownParam (i : Nat) : TypeParamId := ⟨⟨0xFFFFFFFF, 0xFFFFFFFF⟩, i⟩

/-- The method of a declaration with type arguments. Its own type parameters
get names of their own in the same step, since an argument may mention the
parameter that the method declares (02:310): in `func f[T](x: A, y: Cell[T])`
of `class Cell[A]`, `y.f` takes the caller's `T` for `A`, and any type for its
own `T`. -/
def MethodSig.subst (σ : Subst Unit) (m : MethodSig) : MethodSig :=
  let σ := m.typeParams.zipIdx.map (fun p => (p.1.id, .param (ownParam p.2))) ++ σ
  { typeParams := m.typeParams.zipIdx.map fun p =>
      ⟨ownParam p.2, { p.1.bound with uppers := p.1.bound.uppers.map (·.subst σ) }⟩
    sig := m.sig.subst σ }

/-- A method may be given an `s` where it takes a `t` (02 §2.6.3 item 2). Its entry
and its exit can make an assignment that the host does not notice. A function
value and a task have no such place, so `⊑` does not include this. -/
def Enters (H : Hier) (Δ : Env) (s t : Ty) : Prop := Keeps H Δ s t ∨ Stays H Δ s t

/-- The signature `F` of a method stands for the signature `G` of the one that is
overridden or asked for: as `⊑` between functions, but for `Enters`. -/
def Stands (H : Hier) (Δ : Env) (F G : FuncSig) : Prop :=
  F.async = G.async ∧ (∀ n, G.Accepts n → F.Accepts n) ∧
  (∀ i p' p, G.at i = some p' → F.at i = some p → Enters H Δ p' p) ∧ Enters H Δ F.ret G.ret

/-- Method `F` may override or implement `G` (02:203-207): both have the same
number of type parameters, what `G` declares of them proves what `F` asks for,
and `F`'s signature stands for `G`'s. -/
def Replaces (H : Hier) (Δ : Env) (F G : MethodSig) : Prop :=
  Satisfies H (G.typeParams ++ Δ) F.typeParams (G.typeParams.map TypeParam.ty) ∧
  Stands H (G.typeParams ++ Δ) (F.at G.typeParams) G.sig

/-- A member of kind `m` does what a requirement `r` asks for (02:203-207,
02:217-220). Whether it is public is a condition of its own. -/
def Fulfils (H : Hier) (Δ : Env) : MemberKind → MemberKind → Prop
  | .method F _, .method G _ => Replaces H Δ F G
  | .prop u _, .prop t none => Keeps H Δ u t
  | .prop u w, .prop t (some t') => Keeps H Δ u t ∧ ∃ v, w = some v ∧ Keeps H Δ t' v
  | .signal ps, .signal qs => ps = qs
  | .unknown, _ | _, .unknown => True
  | _, _ => False

/-! ## Common bounds (03:45-46)

Whether some type lies above, or below, every type of a list. The text asks
this of positions of members that one implementation has to serve. For a lower
bound of objects only the bases count. -/

/-- A reference to an object that is not nullable. -/
def IsObject (Δ : Env) : Ty → Prop
  | .cls _ _ | .iface _ _ | .packedScene _ => True
  | .param p => ∃ b, Δ.bound? p = some b ∧ b.uppers ≠ []
  | _ => False

/-- Two classes lie on one chain of `extends`. -/
def OnOneChain (H : Hier) (Δ : Env) (s t : Ty) : Prop := Sub H Δ s t ∨ Sub H Δ t s

/-- The bases of `s` and `t` can be those of one object (03:42): the engine
classes above them lie on one chain, and so do the script classes. An
interface has no base but `Object`. -/
def BasesMeet (H : Hier) (Δ : Env) (s t : Ty) : Prop :=
  (∀ m as n bs, Sub H Δ s (.cls (.engine m) as) → Sub H Δ t (.cls (.engine n) bs) →
    OnOneChain H Δ (.cls (.engine m) as) (.cls (.engine n) bs)) ∧
  (∀ c as d bs, Sub H Δ s (.cls (.script c) as) → Sub H Δ t (.cls (.script d) bs) →
    OnOneChain H Δ (.cls (.script c) as) (.cls (.script d) bs))

/-- The same for the roots of two scenes as well (03:42). -/
def BasesAndRootsMeet (H : Hier) (Δ : Env) (s t : Ty) : Prop :=
  BasesMeet H Δ s t ∧
  ∀ r q, s = .packedScene r → t = .packedScene q → BasesMeet H Δ r q

/-- The function type of a signature as written. -/
def FuncSig.raw (s : FuncSig) : Ty := .func s.async s.req s.opt s.rest s.ret

mutual
inductive HasUpper (H : Hier) (Δ : Env) : List Ty → Prop where
  | same {ts : List Ty} (t : Ty) : (∀ u ∈ ts, u = t) → HasUpper H Δ ts
  | objects {ts : List Ty} : (∀ t ∈ ts, IsObject Δ t) → HasUpper H Δ ts
  | option {ts : List Ty} : HasUpper H Δ ts → HasUpper H Δ (ts.map .option)
  | task {ts : List Ty} : HasUpper H Δ ts → HasUpper H Δ (ts.map .task)
  | settled {ts : List Ty} : HasUpper H Δ ts → HasUpper H Δ (ts.map .settled)
  | result {ts : List (Ty × Ty)} :
      HasUpper H Δ (ts.map (·.1)) → HasUpper H Δ (ts.map (·.2)) →
      HasUpper H Δ (ts.map fun t => .result t.1 t.2)
  /-- Some number of arguments suits every function, and at each position up to
  it the parameter types have a lower bound. The text checks the smallest such
  number, which asks for least. -/
  | func {fs : List FuncSig} (a : Bool) (n : Nat) :
      (∀ f ∈ fs, f.async = a ∧ f.Accepts n) → HasUpper H Δ (fs.map (·.ret)) →
      (∀ i, i < n → HasLower H Δ (fs.filterMap (·.at i))) →
      HasUpper H Δ (fs.map FuncSig.raw)

inductive HasLower (H : Hier) (Δ : Env) : List Ty → Prop where
  | same {ts : List Ty} (t : Ty) : (∀ u ∈ ts, u = t) → HasLower H Δ ts
  | objects {ts : List Ty} :
      (∀ t ∈ ts, IsObject Δ t) → (∀ s ∈ ts, ∀ t ∈ ts, BasesAndRootsMeet H Δ s t) →
      HasLower H Δ ts
  | option {ts : List Ty} : HasLower H Δ ts → HasLower H Δ (ts.map .option)
  | task {ts : List Ty} : HasLower H Δ ts → HasLower H Δ (ts.map .task)
  | settled {ts : List Ty} : HasLower H Δ ts → HasLower H Δ (ts.map .settled)
  | result {ts : List (Ty × Ty)} :
      HasLower H Δ (ts.map (·.1)) → HasLower H Δ (ts.map (·.2)) →
      HasLower H Δ (ts.map fun t => .result t.1 t.2)
  /-- One function that takes every call of each: at every position, the
  parameter types of the functions that have it have an upper bound. -/
  | func {fs : List FuncSig} (a : Bool) :
      (∀ f ∈ fs, f.async = a) → HasLower H Δ (fs.map (·.ret)) →
      (∀ i, HasUpper H Δ (fs.filterMap (·.at i))) →
      HasLower H Δ (fs.map FuncSig.raw)
end

/-! ## Two object types on one object (03:40-46) -/

def MemberKind.subst (σ : Subst Unit) : MemberKind → MemberKind
  | .method m f => .method (m.subst σ) f
  | .prop r w => .prop (r.subst σ) (w.map (Ty.subst σ))
  | .signal ps => .signal (ps.map (Ty.subst σ))
  | .other => .other
  | .unknown => .unknown

/-- The declaration `u` applies, with its type arguments put in: what it says
itself about the name `n`. -/
inductive Declares (H : Hier) (n : NameId) : Ty → Member → Prop where
  | cls {c : ClassRef} {e : ClassEntry} {args : List Ty} {m : Member} :
      H.cls? c = some e → n ∈ H.memberNames (.cls c) → H.member? (.cls c) n = some m →
      Declares H n (.cls c args) { m with kind := m.kind.subst (.of e.typeParams args) }
  | iface {i : DeclId} {e : IfaceEntry} {args : List Ty} {m : Member} :
      H.iface? i = some e → n ∈ H.memberNames (.iface i) → H.member? (.iface i) n = some m →
      Declares H n (.iface i args) { m with kind := m.kind.subst (.of e.typeParams args) }

/-- What the declaration `u`, at or above `s`, says about names counts between
`s` and another type (03:43): `u` is an interface, or a script class at or
above `s` has it. An engine class by itself asks for nothing, since a script
can sit on an object of a more derived class than the one it extends, and its
members do not stand for those of that class. -/
def Asks (H : Hier) (Δ : Env) (s u : Ty) : Prop :=
  Sub H Δ s u ∧ ((∃ i as, u = .iface i as) ∨
    ∃ c as, Sub H Δ s (.cls (.script c) as) ∧ Sub H Δ (.cls (.script c) as) u)

/-- `s` asks for the member `m` under the name `n`, in the declaration `u`. -/
def Demands (H : Hier) (Δ : Env) (n : NameId) (s u : Ty) (m : Member) : Prop :=
  Asks H Δ s u ∧ Declares H n u m

/-- No class below can give another member for this one: every member of a
class except an instance method that may be overridden (02:210, 02:66), which
one with an error may be. What an interface says is a requirement. -/
def IsFixed (u : Ty) (m : Member) : Prop :=
  (∃ c as, u = .cls c as) ∧ m.kind ≠ .unknown ∧ ∀ sig, m.kind ≠ .method sig false

/-- `Γ` has one type parameter for the `i`-th ones of all methods `ms`, which
have `n` each (02:207), with what may be known of it: the classes and
interfaces that every method declares it to be below, in these words or by one
further down, and that it is an object as soon as one method says so. An
implementation that serves all of `ms` knows no more, and a base that all
declare can exclude a type beside it (03:42). -/
def Shares (H : Hier) (Δ : Env) (ms : List MethodSig) (n : Nat) (Γ : List TypeParam) : Prop :=
  Γ.map (·.id) = (List.range n).map ownParam ∧
  ∀ (i : Nat) (q : TypeParam), Γ[i]? = some q → q.bound.caps = [] ∧
    ∀ u : Upper, u ∈ q.bound.uppers ↔
      (u.ty = H.object ∧ ∃ m ∈ ms, ∃ p : TypeParam, m.typeParams[i]? = some p ∧
        p.bound.uppers ≠ []) ∨
      ∀ m ∈ ms, ∃ (p : TypeParam) (v : Upper), m.typeParams[i]? = some p ∧ v ∈ p.bound.uppers ∧
        Sub H (Γ ++ Δ) (v.ty.subst (.of m.typeParams (Γ.map TypeParam.ty))) u.ty

/-- `t` without its outermost layer of `Option`. No more than one crosses. -/
def TyN.inside {N : Type} : TyN N → TyN N
  | .option t => t
  | t => t

/-- What crosses to `t` has its kind, and `t` asks for no more. -/
def TyN.onlyKind {N : Type} : TyN N → Bool
  | .variant | .builtin _ => true
  | _ => false

/-- One parameter can take what each of `ts` takes: it has a type above them, or
is a `Variant`. -/
def OneParam (H : Hier) (Δ : Env) (ts : List Ty) : Prop :=
  HasUpper H Δ (ts.map (·.inside)) ∨ ∀ t ∈ ts, Has H Δ .native t

/-- One result can be given for each of `ts`: it has a type below them, or it has
their kind at the host and a type below those that ask for more than the kind. -/
def OneResult (H : Hier) (Δ : Env) (ts : List Ty) : Prop :=
  HasLower H Δ (ts.map (·.inside)) ∨
  (∃ k, k ≠ .nothing ∧ ∀ t ∈ ts, Δ.hostKind t = .any ∨ Δ.hostKind t = k) ∧
  HasLower H Δ ((ts.map (·.inside)).filter (!·.onlyKind))

/-- One method can stand for each of `fs` (03 §3.1.3 point 1): never refused where
one could (`OneEntry.of`). Where none can and it is not refused, the test is
allowed and never true. -/
def OneEntry (H : Hier) (Δ : Env) (fs : List FuncSig) : Prop :=
  (∃ a, ∀ f ∈ fs, f.async = a) ∧ OneResult H Δ (fs.map (·.ret)) ∧ ∀ i, OneParam H Δ (fs.filterMap (·.at i))

def MemberKind.method? : MemberKind → Option MethodSig
  | .method m _ => some m
  | _ => none

/-- One new member can do everything `ks` ask for (03:43-44). -/
inductive OneFor (H : Hier) (Δ : Env) (ks : List MemberKind) : Prop where
  /-- One of them has an error, and could be anything. -/
  | unknown : .unknown ∈ ks → OneFor H Δ ks
  | signal (ps : List Ty) : (∀ k ∈ ks, k = .signal ps) → OneFor H Δ ks
  /-- Some property is writable, so the new one has its type. -/
  | writable (t : Ty) :
      (∃ r v, .prop r (some v) ∈ ks) →
      (∀ k ∈ ks, ∃ r w, k = .prop r w ∧ Keeps H Δ t r ∧ ∀ v, w = some v → r = t ∧ v = t) →
      OneFor H Δ ks
  | readonly (rs : List Ty) :
      ks = rs.map (.prop · none) → HasLower H Δ rs → OneFor H Δ ks
  | method (ms : List MethodSig) (n : Nat) (Γ : List TypeParam) :
      ks.map MemberKind.method? = ms.map some → (∀ m ∈ ms, m.typeParams.length = n) →
      Shares H Δ ms n Γ → OneEntry H (Γ ++ Δ) (ms.map (·.at Γ)) →
      OneFor H Δ ks

/-- One object can have what `s` and what `t` ask for (03:42-44). It says
nothing about whether the project has a class that does. Members matter only
where one side asks through an interface: two script classes that both hold of
an object lie on one chain, and the lower one overrides legally. -/
structure Compatible (H : Hier) (Δ : Env) (s t : Ty) : Prop where
  bases : BasesAndRootsMeet H Δ s t
  /-- A fixed member has to do what an interface on the other side asks of its
  name. -/
  fixed : ∀ n u m i as k,
    (Demands H Δ n s u m ∧ Demands H Δ n t (.iface i as) k ∨
      Demands H Δ n t u m ∧ Demands H Δ n s (.iface i as) k) →
    IsFixed u m → m.pub = true ∧ Fulfils H Δ m.kind k.kind
  /-- If both sides ask for a name, one of them through an interface, and no
  member is fixed, one member can do everything that is asked. -/
  open_ : ∀ n u m v k, Demands H Δ n s u m → Demands H Δ n t v k →
    ((∃ i as, u = .iface i as) ∨ ∃ i as, v = .iface i as) →
    (∀ w j, Demands H Δ n s w j ∨ Demands H Δ n t w j → ¬ IsFixed w j) →
    ∃ ks, OneFor H Δ ks ∧ ∀ q, q ∈ ks ↔ ∃ w j, (Demands H Δ n s w j ∨ Demands H Δ n t w j) ∧ q = j.kind

/-- `s` and `t` do not exclude each other (03:40-46). When one is below the
other every object of the lower type is one of both, and no member matters. -/
def CanMeet (H : Hier) (Δ : Env) (s t : Ty) : Prop :=
  Sub H Δ s t ∨ Sub H Δ t s ∨ Compatible H Δ s t

end Types
