module

public import Types.Spec.Conv
public import Types.Spec.Wf

public section

/-
Building a value for a target (§3.2.1), and the common type of a group of
sources without a target (§3.2.3).
-/

namespace Types

/-- One source: an expression that has a type, or one that is built for the
type it gets. A lambda, a call and a constructor with fields have a type by
the time they get here. A conditional contributes each of its arms as a
source, inside `Some`, `Ok` and `Err` too, since all sources of a group are
collected at once (03:95): `Some(a if c else b)` is `Some(a) if c else Some(b)`
(03:78). -/
inductive Src where
  | val (o : Origin) (t : Ty)
  /-- `None` or `null`. -/
  | none
  | some (s : Src)
  | array (es : List Src)
  | dict (ks vs : List Src)
  | ok (s : Src)
  | err (s : Src)
  deriving Inhabited

/-- Layers of `Option` that a source needs, and what lies inside them, if it
says anything about it (03:97). -/
def Src.peel : Src → Nat × Option Src
  | .val o t => (t.peel.1, Option.some (.val o t.peel.2))
  | .none => (1, Option.none)
  | .some s => (s.peel.1 + 1, s.peel.2)
  | s => (0, Option.some s)

/-- What is known of the value inside `Some`s. -/
def Src.origin : Src → Origin
  | .val o _ => o
  | .some s => s.origin
  | _ => {}

/-- A literal or `Ok` / `Err`, which looks for its shape inside the target's
layers of `Option` (03:79-80). -/
def Src.isNew : Src → Bool
  | .array _ | .dict _ _ | .ok _ | .err _ => true
  | _ => false

/-- The types in a source have a legal shape, or are `void`, which no target
takes. The premise of the theorems about sources. -/
inductive ShapedSrc (H : Hier) (Δ : Env) : Src → Prop where
  | val {o : Origin} {t : Ty} : (t ≠ .void → ShapedTy H Δ t) → ShapedSrc H Δ (.val o t)
  | none : ShapedSrc H Δ .none
  | some {g : Src} : ShapedSrc H Δ g → ShapedSrc H Δ (.some g)
  | array {es : List Src} : (∀ e ∈ es, ShapedSrc H Δ e) → ShapedSrc H Δ (.array es)
  | dict {ks vs : List Src} :
      (∀ e ∈ ks, ShapedSrc H Δ e) → (∀ e ∈ vs, ShapedSrc H Δ e) → ShapedSrc H Δ (.dict ks vs)
  | ok {g : Src} : ShapedSrc H Δ g → ShapedSrc H Δ (.ok g)
  | err {g : Src} : ShapedSrc H Δ g → ShapedSrc H Δ (.err g)

def Src.ty? : Src → Option Ty
  | .val _ t => Option.some t
  | _ => Option.none

/-- `gs` all have a type, and these are the types. -/
def Src.types (gs : List Src) (ts : List Ty) : Prop := gs.map Src.ty? = ts.map Option.some

/-- All sources have the same type (03:98, first half). -/
def SameType (ts : List Ty) : Prop := ∃ t, ∀ u ∈ ts, u = t

/-- The integer kind of vector or rectangle and its float kind (03:101). -/
def vectorPairs : List (Builtin × Builtin) :=
  [(.vector2i, .vector2), (.vector3i, .vector3), (.vector4i, .vector4), (.rect2i, .rect2)]

def Ty.isTextOrPath : Ty → Bool
  | .builtin .string | .builtin .stringName | .builtin .nodePath => true
  | _ => false

/-- A class, or a scene whose root is one. -/
def TyN.isClass {N : Type} : TyN N → Bool
  | .cls _ _ => true
  | .packedScene t => t.isClass
  | _ => false

def Upper.isClass : Upper → Bool
  | .cls _ => true
  | .iface _ => false

/-- What counts as a class among sources: also a type parameter with a class
among its constraints, and a scene whose root counts as one (03:103). -/
def Ty.classLike (Δ : Env) : Ty → Bool
  | .cls _ _ => true
  | .packedScene t => Ty.classLike Δ t
  | .param p => (Δ.bound? p).any (·.uppers.any Upper.isClass)
  | _ => false

def Ty.isFunc : Ty → Bool
  | .func .. => true
  | _ => false

/-- The types an array or dictionary literal takes from a container next to
it (03:98). -/
def Ty.isArrayLike : Ty → Bool
  | .array _ | .builtin .bareArray => true
  | .builtin b => b.elem?.isSome
  | _ => false

def Ty.isDictLike : Ty → Bool
  | .dict _ _ | .builtin .bareDict => true
  | _ => false

mutual
/-- `g` can be built or converted for the target `t` (03:74-83). -/
inductive Fits (H : Hier) (Δ : Env) : Src → Ty → Prop where
  | val {o : Origin} {s t : Ty} {k : ConvKind} : Conv H Δ o s t k → Fits H Δ (.val o s) t
  | noneOption (t : Ty) : Fits H Δ .none (.option t)
  | noneVariant : Fits H Δ .none .variant
  | some {g : Src} {t : Ty} : Fits H Δ g t → Fits H Δ (.some g) (.option t)
  /-- The target is not nullable, so `Some(e)` first gets a type without it
  (03:78). -/
  | someAlone {g : Src} {s t : Ty} {k : ConvKind} :
      (∀ u, t ≠ .option u) → Common H Δ [.some g] s → Conv H Δ g.origin s t k →
      Fits H Δ (.some g) t
  | inside {g : Src} {t : Ty} : g.isNew = true → Fits H Δ g t → Fits H Δ g (.option t)
  | array {es : List Src} {t : Ty} : (∀ e ∈ es, Fits H Δ e t) → Fits H Δ (.array es) (.array t)
  | packed {es : List Src} {b c : Builtin} :
      b.elem? = Option.some c → (∀ e ∈ es, Fits H Δ e (.builtin c)) → Fits H Δ (.array es) (.builtin b)
  | bareArray {es : List Src} {t : Ty} :
      t = .variant ∨ t = .builtin .bareArray → (∀ e ∈ es, Fits H Δ e .variant) →
      Fits H Δ (.array es) t
  | dict {ks vs : List Src} {k v : Ty} :
      (∀ e ∈ ks, Fits H Δ e k) → (∀ e ∈ vs, Fits H Δ e v) → Fits H Δ (.dict ks vs) (.dict k v)
  | bareDict {ks vs : List Src} {t : Ty} :
      t = .variant ∨ t = .builtin .bareDict →
      (∀ e ∈ ks, Fits H Δ e .variant) → (∀ e ∈ vs, Fits H Δ e .variant) →
      Fits H Δ (.dict ks vs) t
  | ok {g : Src} {s t : Ty} : Fits H Δ g s → Fits H Δ (.ok g) (.result s t)
  | err {g : Src} {s t : Ty} : Fits H Δ g t → Fits H Δ (.err g) (.result s t)

/-- `common(gs)` is `t` (03:94-105): the type `u` of what lies inside, under as
many layers of `Option` as the deepest source has, provided every source then
fits the whole. -/
inductive Common (H : Hier) (Δ : Env) : List Src → Ty → Prop where
  | mk {gs : List Src} {u : Ty} {n : Nat} :
      (∀ g ∈ gs, g.peel.1 ≤ n) → (∃ g ∈ gs, g.peel.1 = n) →
      Inside H Δ (gs.filterMap (·.peel.2)) u →
      (∀ g ∈ gs, Fits H Δ g (Ty.options n u)) → Common H Δ gs (Ty.options n u)

/-- Steps 2 to 6 (03:98-105), on sources without outer layers of `Option`.
None of them applies to a group without sources: `[None]` has no type. -/
inductive Inside (H : Hier) (Δ : Env) : List Src → Ty → Prop where
  /-- Step 2, and before every other step. -/
  | same {gs : List Src} {t : Ty} :
      gs ≠ [] → (∀ g ∈ gs, g.ty? = Option.some t) → Inside H Δ gs t
  /-- Only new array literals: their elements are one group. -/
  | arrays {ess : List (List Src)} {t : Ty} :
      ess ≠ [] → Common H Δ ess.flatten t → Inside H Δ (ess.map .array) (.array t)
  /-- Array literals next to containers of one type. -/
  | arrayLike {gs : List Src} {t : Ty} :
      t.isArrayLike = true → (∃ o, .val o t ∈ gs) → (∃ es, .array es ∈ gs) →
      (∀ g ∈ gs, (∃ o, g = .val o t) ∨ ∃ es, g = .array es) → Inside H Δ gs t
  | dicts {es : List (List Src × List Src)} {k v : Ty} :
      es ≠ [] → Common H Δ (es.map (·.1)).flatten k → Common H Δ (es.map (·.2)).flatten v →
      Inside H Δ (es.map fun e => .dict e.1 e.2) (.dict k v)
  | dictLike {gs : List Src} {t : Ty} :
      t.isDictLike = true → (∃ o, .val o t ∈ gs) → (∃ ks vs, .dict ks vs ∈ gs) →
      (∀ g ∈ gs, (∃ o, g = .val o t) ∨ ∃ ks vs, g = .dict ks vs) → Inside H Δ gs t
  /-- `Result`s, `Ok`s and `Err`s: each arm is a group of its own. -/
  | results {gs oks errs : List Src} {s t : Ty} :
      (¬ ∃ ts, Src.types gs ts ∧ SameType ts) →
      (∀ g ∈ gs, (∃ o a e, g = .val o (.result a e)) ∨ (∃ x, g = .ok x) ∨ ∃ x, g = .err x) →
      oks = gs.filterMap (fun
        | .val _ (.result a _) => Option.some (.val {} a) | .ok x => Option.some x
        | _ => Option.none) →
      errs = gs.filterMap (fun
        | .val _ (.result _ e) => Option.some (.val {} e) | .err x => Option.some x
        | _ => Option.none) →
      Common H Δ oks s → Common H Δ errs t → Inside H Δ gs (.result s t)
  /-- Step 3 (03:100): enums and numbers. -/
  | numbers {gs : List Src} {ts : List Ty} :
      Src.types gs ts → ¬ SameType ts → (∀ t ∈ ts, H.isNumeric t = true) →
      Inside H Δ gs (if .builtin .float ∈ ts then .builtin .float else .builtin .int)
  | vectors {gs : List Src} {ts : List Ty} {i f : Builtin} :
      Src.types gs ts → ¬ SameType ts → (i, f) ∈ vectorPairs →
      (∀ t ∈ ts, t = .builtin i ∨ t = .builtin f) → Inside H Δ gs (.builtin f)
  | texts {gs : List Src} {ts : List Ty} :
      Src.types gs ts → ¬ SameType ts → (∀ t ∈ ts, t.isTextOrPath = true) →
      Inside H Δ gs (.builtin .string)
  /-- Step 4, only classes: the nearest class above all. An interface that all
  of them implement does not count. -/
  | classes {gs : List Src} {ts : List Ty} {t : Ty} :
      Src.types gs ts → ¬ SameType ts → (∀ s ∈ ts, s.classLike Δ = true) →
      IsLeast (Sub H Δ) (fun u => u.isClass = true ∧ ∀ s ∈ ts, Sub H Δ s u) t →
      Inside H Δ gs t
  /-- Step 4, with an interface among them, or a type parameter that is only
  known to be below interfaces: the one type above all that is below every
  other such type. -/
  | nominal {gs : List Src} {ts : List Ty} {t : Ty} :
      Src.types gs ts → ¬ SameType ts → (∀ s ∈ ts, IsObject Δ s) → (∃ s ∈ ts, s.classLike Δ = false) →
      IsLeast (Sub H Δ) (fun u => ∀ s ∈ ts, Sub H Δ s u) t → Inside H Δ gs t
  /-- Step 5: every task has to go up to the result without a change. -/
  | tasks {gs : List Src} {rs : List Ty} {t : Ty} :
      Src.types gs (rs.map .task) → ¬ SameType rs → Common H Δ (rs.map (.val {})) t →
      (∀ r ∈ rs, Keeps H Δ r t) → Inside H Δ gs (.task t)
  | settled {gs : List Src} {rs : List Ty} {t : Ty} :
      Src.types gs (rs.map .settled) → ¬ SameType rs → Common H Δ (rs.map (.val {})) t →
      (∀ r ∈ rs, Keeps H Δ r t) → Inside H Δ gs (.settled t)
  /-- One of the signatures takes the others in. None is made up. -/
  | funcs {gs : List Src} {ts : List Ty} {t : Ty} :
      Src.types gs ts → ¬ SameType ts → (∀ s ∈ ts, s.isFunc = true) → t ∈ ts →
      (∀ s ∈ ts, Keeps H Δ s t) → Inside H Δ gs t
  /-- Step 6: only where a `Variant` already is. -/
  | variant {gs : List Src} :
      (∃ o, .val o .variant ∈ gs) → (∃ g ∈ gs, ∀ o, g ≠ .val o .variant) → Inside H Δ gs .variant
end

end Types
