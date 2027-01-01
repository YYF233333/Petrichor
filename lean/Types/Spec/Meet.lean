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

def MemberKind.subst (σ : Subst Unit) : MemberKind → MemberKind
  | .method m f => .method (m.subst σ) f
  | .prop r w => .prop (r.subst σ) (w.map (Ty.subst σ))
  | .signal ps => .signal (ps.map (Ty.subst σ))
  | .other => .other
  | .unknown => .unknown

/-- `t` without its outermost layer of `Option`. No more than one crosses. -/
def TyN.inside {N : Type} : TyN N → TyN N
  | .option t => t
  | t => t

def CanMeet (H : Hier) (Δ : Env) (s t : Ty) : Prop :=
  Sub H Δ s t ∨ Sub H Δ t s ∨ BasesAndRootsMeet H Δ s t

end Types
