/-
The types of the language, the declarations they name, and substitution
(docs/spec chapter 2, §2.6 and §2.7). `Types` imports no other module of this
package. Citations are chapter:line of docs/spec at 4381f117.

What the front end uses to recover from an error (an error type, the type of
a `null` literal, a type it does not support yet) is not a type of the
language and is not here.
-/
module

public section

namespace Types

/-! ## Names and references -/

/-- An interned name. The producer of the declarations assigns the numbers. -/
abbrev NameId := UInt32

/-- The identity of a declaration in the sources: a script class, struct,
enum, interface or function. -/
structure DeclId where
  file : UInt32
  path : UInt32
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A type parameter: the declaration that binds it and its place in that
declaration's list (02:310). A parameter of an inner declaration with the
same name is another one. -/
structure TypeParamId where
  owner : DeclId
  idx   : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A class of a script (`.pet`, or an external script seen through its
public declarations, 07:70) or of the engine. -/
inductive ClassRef where
  | script (decl : DeclId)
  | engine (name : NameId)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- An enum of a script or of the engine. The declaration says whether its
cases carry payloads (`EnumEntry`). A bitfield of the engine is an `int`
(02:55), not an enum. -/
inductive EnumRef where
  | script (decl : DeclId)
  | engine (owner : Option NameId) (name : NameId)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- The engine's value types that are not classes (02:169, 02:179-180). The
bare `Array`, `Dictionary`, `Callable` and `Signal` are types of their own
(02:287); the bare `PackedScene` is a class. -/
inductive Builtin where
  | bool | int | float | string | stringName | nodePath | rid
  | vector2 | vector2i | vector3 | vector3i | vector4 | vector4i
  | rect2 | rect2i | transform2D | transform3D | plane | quaternion | aabb
  | basis | projection | color
  | bareArray | bareDict | bareCallable | bareSignal
  | packedByteArray | packedInt32Array | packedInt64Array
  | packedFloat32Array | packedFloat64Array | packedStringArray
  | packedVector2Array | packedVector3Array | packedVector4Array
  | packedColorArray
  deriving DecidableEq, Hashable, Repr, Inhabited

/-! ## Types -/

/-- The types of §2.6.1. `N` is what a signal type keeps of its parameter
names, which are no part of the type's identity (02:188) and yet decide the
field names of an awaited signal (03:207):

- `Ty = TyN Unit` is a type. Two types are the same exactly when they are
  equal, provided both are in normal form (`Ty.func`).
- `View = TyN SigNames` is what a declaration, a variable or an element
  position fixes: a type with the parameter names of every signal in it.
  `v.ty` is the type of a view `v`.

Every relation of this layer takes `Ty`, so none can depend on names. -/
inductive TyN (N : Type) where
  | void
  | variant
  | builtin (b : Builtin)
  /-- With all type arguments, those of enclosing declarations first
  (02:319). -/
  | cls (c : ClassRef) (args : List (TyN N))
  | iface (i : DeclId) (args : List (TyN N))
  | struct_ (s : DeclId) (args : List (TyN N))
  | enum_ (e : EnumRef) (args : List (TyN N))
  /-- `PackedScene[root]`. -/
  | packedScene (root : TyN N)
  /-- `T?`. -/
  | option (t : TyN N)
  | result (ok err : TyN N)
  | task (r : TyN N)
  | settled (r : TyN N)
  | array (elem : TyN N)
  | dict (key val : TyN N)
  /-- A function: the types of the required parameters, of the parameters a
  call may leave out, and of one element of the variadic tail. -/
  | func (async : Bool) (req opt : List (TyN N)) (rest : Option (TyN N)) (ret : TyN N)
  | signal (names : N) (params : List (TyN N))
  /-- The read-only record an awaited signal of two or more parameters gives:
  the field names and their types, in order (02:189, 03:206). -/
  | record (names : List NameId) (types : List (TyN N))
  | param (p : TypeParamId)
  deriving Inhabited

/-- The parameter names of a signal type. `none` stands for the positional
names `_0, _1, ...`, which it has unless every source of the type gives the
same complete list of distinct names usable after a dot (03:207). -/
abbrev SigNames := Option (List NameId)

abbrev Ty := TyN Unit
abbrev View := TyN SigNames

mutual
def TyN.beq {N : Type} [DecidableEq N] : TyN N → TyN N → Bool
  | .void, .void | .variant, .variant => true
  | .builtin b, .builtin b' => b == b'
  | .cls c as, .cls c' as' => c == c' && TyN.beqList as as'
  | .iface i as, .iface i' as' | .struct_ i as, .struct_ i' as' => i == i' && TyN.beqList as as'
  | .enum_ e as, .enum_ e' as' => e == e' && TyN.beqList as as'
  | .packedScene t, .packedScene t' | .option t, .option t' | .task t, .task t'
  | .settled t, .settled t' | .array t, .array t' => TyN.beq t t'
  | .result s t, .result s' t' | .dict s t, .dict s' t' => TyN.beq s s' && TyN.beq t t'
  | .func a ps qs r t, .func a' ps' qs' r' t' =>
    a == a' && TyN.beqList ps ps' && TyN.beqList qs qs' && TyN.beqOpt r r' && TyN.beq t t'
  | .signal n ps, .signal n' ps' => decide (n = n') && TyN.beqList ps ps'
  | .record ns ts, .record ns' ts' => ns == ns' && TyN.beqList ts ts'
  | .param p, .param p' => p == p'
  | _, _ => false

def TyN.beqList {N : Type} [DecidableEq N] : List (TyN N) → List (TyN N) → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => TyN.beq t t' && TyN.beqList ts ts'
  | _, _ => false

def TyN.beqOpt {N : Type} [DecidableEq N] : Option (TyN N) → Option (TyN N) → Bool
  | none, none => true
  | some t, some t' => TyN.beq t t'
  | _, _ => false
end

theorem TyN.beq_iff {N : Type} [inst : DecidableEq N] (s t : TyN N) :
    TyN.beq s t = true ↔ s = t := by
  constructor
  · induction s, t using TyN.beq.induct
      (motive_2 := fun s t => @TyN.beqOpt N inst s t = true → s = t)
      (motive_3 := fun ss ts => @TyN.beqList N inst ss ts = true → ss = ts) with
    | _ => intros; simp_all [TyN.beq, TyN.beqList, TyN.beqOpt]
  · rintro rfl
    induction s using TyN.rec
      (motive_2 := fun ts => @TyN.beqList N inst ts ts = true)
      (motive_3 := fun t => @TyN.beqOpt N inst t t = true) with
    | _ => simp_all [TyN.beq, TyN.beqList, TyN.beqOpt]

instance {N : Type} [DecidableEq N] : DecidableEq (TyN N) := fun s t =>
  decidable_of_iff _ (TyN.beq_iff s t)

/-! ## Normal form of a function type

Two function types are the same when they agree on async, on the argument
counts they accept, on the type at every position and on the result (02:187).
A parameter that may be left out and has the type of the variadic tail adds
neither a count nor a type, so `func(int = ..., ...Array[int])` and
`func(...Array[int])` are one type. The normal form drops such parameters
from the end of the list. -/

/-- `ts` without its longest suffix of `r`s. -/
def dropTail (r : Ty) : List Ty → List Ty
  | [] => []
  | t :: ts =>
    match dropTail r ts with
    | [] => if t = r then [] else [t]
    | u :: us => t :: u :: us

/-- The function type of a signature, in normal form. Everything that makes a
function type uses this and not the constructor. -/
def Ty.mkFunc (async : Bool) (req opt : List Ty) (rest : Option Ty) (ret : Ty) : Ty :=
  match rest with
  | none => .func async req opt none ret
  | some r => .func async req (dropTail r opt) (some r) ret

mutual
/-- The type of a view: names forgotten, functions in normal form. -/
@[expose] def TyN.ty {N : Type} : TyN N → Ty
  | .void => .void
  | .variant => .variant
  | .builtin b => .builtin b
  | .cls c as => .cls c (TyN.tys as)
  | .iface i as => .iface i (TyN.tys as)
  | .struct_ s as => .struct_ s (TyN.tys as)
  | .enum_ e as => .enum_ e (TyN.tys as)
  | .packedScene t => .packedScene (TyN.ty t)
  | .option t => .option (TyN.ty t)
  | .result s t => .result (TyN.ty s) (TyN.ty t)
  | .task t => .task (TyN.ty t)
  | .settled t => .settled (TyN.ty t)
  | .array t => .array (TyN.ty t)
  | .dict s t => .dict (TyN.ty s) (TyN.ty t)
  | .func a ps qs r t => Ty.mkFunc a (TyN.tys ps) (TyN.tys qs) (TyN.ty? r) (TyN.ty t)
  | .signal _ ps => .signal () (TyN.tys ps)
  | .record ns ts => .record ns (TyN.tys ts)
  | .param p => .param p

@[expose] def TyN.tys {N : Type} : List (TyN N) → List Ty
  | [] => []
  | t :: ts => TyN.ty t :: TyN.tys ts

@[expose] def TyN.ty? {N : Type} : Option (TyN N) → Option Ty
  | none => none
  | some t => some (TyN.ty t)
end

/-! ## Normal form of a function's view

A parameter that the normal form drops is one position with the variadic tail:
written or not, the type is the same. So these positions share the names of
their signals, and keep them where all of them agree (03:207). -/

mutual
/-- Two views of one type as one. A signal keeps its names if both have them. -/
def View.agree : View → View → View
  | .signal n ps, .signal m qs => .signal (if n = m then n else none) (View.agrees ps qs)
  | .cls c as, .cls _ bs => .cls c (View.agrees as bs)
  | .iface i as, .iface _ bs => .iface i (View.agrees as bs)
  | .struct_ s as, .struct_ _ bs => .struct_ s (View.agrees as bs)
  | .enum_ e as, .enum_ _ bs => .enum_ e (View.agrees as bs)
  | .packedScene t, .packedScene u => .packedScene (View.agree t u)
  | .option t, .option u => .option (View.agree t u)
  | .result s t, .result u v => .result (View.agree s u) (View.agree t v)
  | .task t, .task u => .task (View.agree t u)
  | .settled t, .settled u => .settled (View.agree t u)
  | .array t, .array u => .array (View.agree t u)
  | .dict s t, .dict u v => .dict (View.agree s u) (View.agree t v)
  | .func a ps qs r t, .func _ ps' qs' r' t' =>
    .func a (View.agrees ps ps') (View.agrees qs qs') (View.agree? r r') (View.agree t t')
  | .record ns ts, .record _ us => .record ns (View.agrees ts us)
  | v, _ => v

def View.agrees : List View → List View → List View
  | v :: vs, w :: ws => View.agree v w :: View.agrees vs ws
  | vs, _ => vs

def View.agree? : Option View → Option View → Option View
  | some v, some w => some (View.agree v w)
  | v, _ => v
end

/-- `ts` without its longest suffix of views of `r`'s type, and `r` with what
these agree on. -/
def dropNamed (r : View) : List View → List View × View
  | [] => ([], r)
  | t :: ts =>
    match dropNamed r ts with
    | ([], r') => if t.ty = r.ty then ([], View.agree r' t) else ([t], r')
    | (u :: us, r') => (t :: u :: us, r')

/-- The view of a function with a signature, in normal form. Everything that
makes the view of a function uses this and not the constructor. -/
def View.mkFunc (async : Bool) (req opt : List View) (rest : Option View) (ret : View) : View :=
  match rest with
  | none => .func async req opt none ret
  | some r => .func async req (dropNamed r opt).1 (some (dropNamed r opt).2) ret

/-- The types a type is made of, in order: for a function its result, its
parameters and its variadic tail. -/
def TyN.children {N : Type} : TyN N → List (TyN N)
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => ts
  | .packedScene t | .option t | .task t | .settled t | .array t => [t]
  | .result s t | .dict s t => [s, t]
  | .func _ ps qs r t => t :: (ps ++ qs ++ r.toList)
  | .void | .variant | .builtin _ | .param _ => []

/-! ## Substitution (02:318) -/

/-- Type arguments by parameter. -/
abbrev Subst (N : Type) := List (TypeParamId × TyN N)

def Subst.get {N : Type} (σ : Subst N) (p : TypeParamId) : TyN N :=
  match σ.lookup p with
  | some t => t
  | none => .param p

mutual
/-- Replaces every parameter of `σ` at once and rebuilds functions with
`mk`. -/
def TyN.replace {N : Type} (mk : Bool → List (TyN N) → List (TyN N) → Option (TyN N) → TyN N → TyN N)
    (σ : Subst N) : TyN N → TyN N
  | .void => .void
  | .variant => .variant
  | .builtin b => .builtin b
  | .cls c as => .cls c (TyN.replaces mk σ as)
  | .iface i as => .iface i (TyN.replaces mk σ as)
  | .struct_ s as => .struct_ s (TyN.replaces mk σ as)
  | .enum_ e as => .enum_ e (TyN.replaces mk σ as)
  | .packedScene t => .packedScene (TyN.replace mk σ t)
  | .option t => .option (TyN.replace mk σ t)
  | .result s t => .result (TyN.replace mk σ s) (TyN.replace mk σ t)
  | .task t => .task (TyN.replace mk σ t)
  | .settled t => .settled (TyN.replace mk σ t)
  | .array t => .array (TyN.replace mk σ t)
  | .dict s t => .dict (TyN.replace mk σ s) (TyN.replace mk σ t)
  | .func a ps qs r t =>
    mk a (TyN.replaces mk σ ps) (TyN.replaces mk σ qs) (TyN.replace? mk σ r) (TyN.replace mk σ t)
  | .signal n ps => .signal n (TyN.replaces mk σ ps)
  | .record ns ts => .record ns (TyN.replaces mk σ ts)
  | .param p => σ.get p

def TyN.replaces {N : Type} (mk : Bool → List (TyN N) → List (TyN N) → Option (TyN N) → TyN N → TyN N)
    (σ : Subst N) : List (TyN N) → List (TyN N)
  | [] => []
  | t :: ts => TyN.replace mk σ t :: TyN.replaces mk σ ts

def TyN.replace? {N : Type} (mk : Bool → List (TyN N) → List (TyN N) → Option (TyN N) → TyN N → TyN N)
    (σ : Subst N) : Option (TyN N) → Option (TyN N)
  | none => none
  | some t => some (TyN.replace mk σ t)
end

/-- Substitution in a type. The result is in normal form again. -/
def Ty.subst (σ : Subst Unit) (t : Ty) : Ty := TyN.replace Ty.mkFunc σ t

/-- Substitution in a view: the arguments bring the names of their signals. The
result is in normal form again. -/
def View.subst (σ : Subst SigNames) (v : View) : View := TyN.replace View.mkFunc σ v

theorem TyN.tys_eq_map {N : Type} (ts : List (TyN N)) : TyN.tys ts = ts.map TyN.ty := by
  induction ts <;> simp_all [TyN.tys]

theorem TyN.replaces_eq_map {N : Type} mk (σ : Subst N) (ts : List (TyN N)) :
    TyN.replaces mk σ ts = ts.map (TyN.replace mk σ) := by
  induction ts <;> simp_all [TyN.replaces]

/-! ## Signatures -/

/-- The signature of a function type, as `.func` holds it. -/
structure FuncSig where
  async : Bool
  req   : List Ty
  opt   : List Ty
  rest  : Option Ty
  ret   : Ty
  deriving DecidableEq, Inhabited

def FuncSig.ty (s : FuncSig) : Ty := Ty.mkFunc s.async s.req s.opt s.rest s.ret

def FuncSig.subst (σ : Subst Unit) (s : FuncSig) : FuncSig where
  async := s.async
  req := s.req.map (Ty.subst σ)
  opt := s.opt.map (Ty.subst σ)
  rest := s.rest.map (Ty.subst σ)
  ret := s.ret.subst σ

/-- Whether a call may pass `n` arguments (02:203). -/
def FuncSig.Accepts (s : FuncSig) (n : Nat) : Prop :=
  s.req.length ≤ n ∧ (s.rest.isSome = true ∨ n ≤ s.req.length + s.opt.length)

/-- The type of the argument at position `i`, `P(i)` in 02:203. -/
def FuncSig.at (s : FuncSig) (i : Nat) : Option Ty :=
  match (s.req ++ s.opt)[i]? with
  | some t => some t
  | none => s.rest

/-! ## Type parameters and their constraints (§2.7.1) -/

/-- The capabilities a constraint can name (02:262-268). -/
inductive Cap where
  | default | ord | native | toVariant | nativeKey
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A class with all its type arguments, as `extends` and a constraint write
it. -/
structure ClassApp where
  cls  : ClassRef
  args : List Ty := []
  deriving DecidableEq, Inhabited

structure IfaceApp where
  iface : DeclId
  args  : List Ty := []
  deriving DecidableEq, Inhabited

def ClassApp.ty (a : ClassApp) : Ty := .cls a.cls a.args
def IfaceApp.ty (a : IfaceApp) : Ty := .iface a.iface a.args

/-- What a parameter can be declared to be below: a class or an interface,
and no other type (02:259, 02:270). -/
inductive Upper where
  | cls (a : ClassApp)
  | iface (a : IfaceApp)
  deriving DecidableEq, Inhabited

def Upper.ty : Upper → Ty
  | .cls a => a.ty
  | .iface a => a.ty

def Upper.subst (σ : Subst Unit) : Upper → Upper
  | .cls a => .cls { a with args := a.args.map (Ty.subst σ) }
  | .iface a => .iface { a with args := a.args.map (Ty.subst σ) }

/-- The constraints of a type parameter (02:258-260). -/
structure Bound where
  uppers : List Upper := []
  caps   : List Cap := []
  deriving DecidableEq, Inhabited

structure TypeParam where
  id    : TypeParamId
  bound : Bound := {}
  deriving DecidableEq, Inhabited

/-- The type parameters in scope. -/
abbrev Env := List TypeParam

def Env.bound? (Δ : Env) (p : TypeParamId) : Option Bound :=
  (Δ.find? (·.id == p)).map (·.bound)

/-- The arguments `args` for the parameters `ps`. -/
def Subst.of {N : Type} (ps : List TypeParam) (args : List (TyN N)) : Subst N :=
  (ps.map (·.id)).zip args

/-- A method's signature with the method's own type parameters. -/
structure MethodSig where
  typeParams : List TypeParam := []
  sig        : FuncSig
  deriving DecidableEq, Inhabited

/-! ## Declarations

`typeParams` lists the parameters of the enclosing declarations first, then
the declaration's own (02:319). -/

/-- What a class or an interface says about one name. -/
inductive MemberKind where
  /-- An instance method. `fixed`: no class below may override it, as for the
  engine's methods that are not virtual (02:210). -/
  | method (sig : MethodSig) (fixed : Bool)
  /-- A variable or property: the type a read gives, and the type a write
  takes when writing is allowed. The engine's getter and setter can differ
  (06:53). In an interface, `write := none` is `@readonly`. -/
  | prop (read : Ty) (write : Option Ty)
  | signal (params : List Ty)
  /-- A static member, a constant or a nested type, which can serve no
  requirement on instances. -/
  | other
  /-- A member whose own types or constraints have an error, so that nothing is
  known but its name and whether it is public. It meets every requirement and
  asks for none, so its error brings no second one: without it, two methods of
  its name can exclude each other that do not with it. A project without errors
  has none. -/
  | unknown
  deriving DecidableEq, Inhabited

structure Member where
  pub  : Bool
  kind : MemberKind
  deriving DecidableEq, Inhabited

/-- Whose members a lookup asks for. -/
inductive OwnerRef where
  | cls (c : ClassRef)
  | iface (i : DeclId)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- `depth` is the length of the longest path upwards through `extends` and
`implements`. The declarations' producer computes it once it has found no
cycle (02:21); walks upwards recurse on it. -/
structure ClassEntry where
  typeParams : List TypeParam := []
  base       : Option ClassApp
  implements : List IfaceApp := []
  depth      : Nat
  deriving DecidableEq, Inhabited

structure IfaceEntry where
  typeParams : List TypeParam := []
  parents    : List IfaceApp := []
  depth      : Nat
  deriving DecidableEq, Inhabited

/-- A field of a struct. Its type may be inferred from the default expression
(02:34), so it is a lookup of its own (`Hier.fieldTy?`): whether the struct
has a default value depends on `hasDefault` alone (03:302). -/
structure Field where
  name       : NameId
  hasDefault : Bool
  deriving DecidableEq, Repr, Inhabited

structure StructEntry where
  typeParams : List TypeParam := []
  fields     : List Field
  deriving DecidableEq, Inhabited

/-- The two kinds of enum (02:51). A number may be computed from other cases
of the same enum, so numbers are lookups of their own
(`Hier.caseNumber?`). The fields of a payload always have a written type
(01:144) and no default (02:57), so they come with the case. -/
inductive EnumCases where
  | plain (cases : List NameId)
  | payload (cases : List (NameId × List (NameId × Ty)))
  deriving DecidableEq, Inhabited

structure EnumEntry where
  typeParams : List TypeParam := []
  cases      : EnumCases
  deriving DecidableEq, Inhabited

/-- An enum of the engine is open (02:55). `hasZero`: its range contains 0
(02:76). -/
structure EngineEnumEntry where
  hasZero : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The declarations of a project and its engine, as lookups: a name with no
answer is not declared. Whatever may still have to be inferred is a lookup
apart, so that asking for one thing never waits for another. The functions
that decide the relations look up nothing their answer does not need. -/
structure Hier where
  /-- The engine's `Object`, `RefCounted`, `Resource`, `PackedScene` and
  `Node`. -/
  objectId      : NameId
  refCountedId  : NameId
  resourceId    : NameId
  packedSceneId : NameId
  nodeId        : NameId
  /-- The language's own `ConversionError` and `CancelReason` (02:176),
  declared like a script's struct and enum. -/
  conversionErrorId : DeclId
  cancelReasonId    : DeclId
  /-- The name `_i`, a field of an awaited signal without usable names
  (03:207). -/
  positional  : Nat → NameId
  cls?        : ClassRef → Option ClassEntry
  iface?      : DeclId → Option IfaceEntry
  struct?     : DeclId → Option StructEntry
  enum?       : DeclId → Option EnumEntry
  engineEnum? : Option NameId → NameId → Option EngineEnumEntry
  fieldTy?    : DeclId → NameId → Option Ty
  caseNumber? : DeclId → NameId → Option Int64
  /-- The members a class or an interface declares itself, inherited ones not
  among them. A test between two object types reads `member?` only for names
  that both sides have (03:43). -/
  memberNames : OwnerRef → List NameId
  member?     : OwnerRef → NameId → Option Member
  /-- A number of declared structs and enums that is not too small. It bounds
  the search through declarations that name each other (§3.6). -/
  declCount : Unit → Nat

def Hier.object (H : Hier) : Ty := .cls (.engine H.objectId) []
def Hier.node (H : Hier) : Ty := .cls (.engine H.nodeId) []
def Hier.scene (H : Hier) : Ty := .cls (.engine H.packedSceneId) []

end Types
