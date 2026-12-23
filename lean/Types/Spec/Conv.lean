import Types.Spec.Meet

/-
What a value of one type can do where another is wanted: implicit conversion
(§3.1.1), `==` and `<` (§3.5.1), `is` and `as` (§3.1.3).
-/

namespace Types

/-! ## Implicit conversion `s ⇒ t` -/

/-- Which signal an expression is known to give. -/
inductive SignalOrigin where
  /-- Nothing is known, as for a variable. -/
  | unknown
  /-- One of the engine, or a script's that is marked `@reflect` (06:20). -/
  | host
  /-- A script's signal without the mark. -/
  | hidden
  deriving DecidableEq, Repr, Inhabited

/-- What is known of the expression whose value converts, beyond its type. It
holds of the signal inside the layers of `Option` that the expression itself
puts around it: `Some(ping)` is known as well as `ping`. -/
structure Origin where
  signal : SignalOrigin := .unknown
  deriving DecidableEq, Repr, Inhabited

/-- Which rule of 03:12-23 converts. Migration reads it from the front end:
`toVariant` and `toBare` hand the value over untyped. -/
inductive ConvKind where
  /-- The types are the same. -/
  | same
  /-- `s ⊑ t`, and they differ. -/
  | upcast
  /-- A number, vector, transform, enum or text converts (03 §3.1.1 item 2). -/
  | widen
  /-- Layers of `Option` stay or are added, the value inside may convert
  (03:17-21). -/
  | option
  | result
  | settled
  | toVariant
  /-- To a bare `Array`, `Dictionary`, `Callable` or `Signal`. -/
  | toBare
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- 03 §3.1.1 item 2. `StringName` and `NodePath` do not convert to each other. -/
inductive Widens (H : Hier) : Ty → Ty → Prop where
  | int : Widens H (.builtin .int) (.builtin .float)
  | vector2 : Widens H (.builtin .vector2i) (.builtin .vector2)
  | vector3 : Widens H (.builtin .vector3i) (.builtin .vector3)
  | vector4 : Widens H (.builtin .vector4i) (.builtin .vector4)
  | rect2 : Widens H (.builtin .rect2i) (.builtin .rect2)
  | enumInt {e : EnumRef} {as : List Ty} :
      H.isPlainEnum e = true → Widens H (.enum_ e as) (.builtin .int)
  | enumFloat {e : EnumRef} {as : List Ty} :
      H.isPlainEnum e = true → Widens H (.enum_ e as) (.builtin .float)
  | toName : Widens H (.builtin .string) (.builtin .stringName)
  | ofName : Widens H (.builtin .stringName) (.builtin .string)
  | toPath : Widens H (.builtin .string) (.builtin .nodePath)
  | ofPath : Widens H (.builtin .nodePath) (.builtin .string)
  | boolInt : Widens H (.builtin .bool) (.builtin .int)
  | boolFloat : Widens H (.builtin .bool) (.builtin .float)
  | basis : Widens H (.builtin .basis) (.builtin .transform3D)
  | plane : Widens H (.builtin .transform2D) (.builtin .transform3D)
  | space : Widens H (.builtin .transform3D) (.builtin .projection)

/-- `t` under `n` more layers of `Option`. -/
def Ty.options : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .option (Ty.options n t)

/-- The outer layers of `Option`, and the type inside them. -/
def TyN.peel {N : Type} : TyN N → Nat × TyN N
  | .option t => (t.peel.1 + 1, t.peel.2)
  | t => (0, t)

/-- A value of type `t` crosses to the host as it is (§6.1.1). A signal does
only when its source is known to be open to the host (06:20). -/
inductive ToHost (H : Hier) (Δ : Env) (o : Origin) : Ty → Prop where
  | native {t : Ty} : Has H Δ .native t → ToHost H Δ o t
  | signal {ps : List Ty} :
      o.signal = .host → (∀ p ∈ ps, Has H Δ .native p) → ToHost H Δ o (.signal () ps)
  /-- A signal never crosses as `NIL`, so one layer of `Option` crosses too
  (06:17). -/
  | nullable {ps : List Ty} :
      o.signal = .host → (∀ p ∈ ps, Has H Δ .native p) → ToHost H Δ o (.option (.signal () ps))

/-- `Variant(e)`, `Array(e)` and `Dictionary(e)` encode a value of type `t`
(06:115-121). A signal that is known to be hidden from the host is refused,
also inside `Some`; of one that comes through a variable the run time
decides. -/
def Encodes (H : Hier) (Δ : Env) (o : Origin) (t : Ty) : Prop :=
  Has H Δ .data t ∧ ∀ ps, t.peel.2 = .signal () ps → o.signal ≠ .hidden

/-- `s ⇒ t`, with the rule that applies (03:9-23). A `void` value converts to
nothing (03:10). -/
inductive Conv (H : Hier) (Δ : Env) : Origin → Ty → Ty → ConvKind → Prop where
  | same {o : Origin} {t : Ty} : t ≠ .void → Conv H Δ o t t .same
  | upcast {o : Origin} {s t : Ty} : s ≠ .void → s ≠ t → Keeps H Δ s t → Conv H Δ o s t .upcast
  | widen {o : Origin} {s t : Ty} : Widens H s t → Conv H Δ o s t .widen
  /-- `s` has `n` layers and `t` has `m ≥ n`: the `n` layers stay, the value
  inside converts, and `m - n` new layers go around it (03:18).

  A parameter `X` that is only known to be `Native` may stand for a type with a
  layer of its own, and `X ⇒ Variant?` then keeps that layer (03:21). So with
  layers around `X` already, where the new ones go would depend on the type
  that `X` stands for, and `X? ⇒ Variant??` is an error; `X? ⇒ Variant?` would
  even press an `int??` into `Variant?`, which 03:19 forbids. A type that is
  known always meets this premise (`notNil_known`). -/
  | option {o : Origin} {s t : Ty} {n m : Nat} {k : ConvKind} :
      (∀ u, s ≠ .option u) → (∀ u, t ≠ .option u) → 1 ≤ m → n ≤ m →
      (t = .variant → s ≠ .variant → Has H Δ .notNil s ∨ n = 0) →
      ¬ Keeps H Δ (Ty.options n s) (Ty.options m t) →
      Conv H Δ o s t k →
      Conv H Δ o (Ty.options n s) (Ty.options m t) .option
  /-- 03:22. -/
  | result {o : Origin} {a b e f : Ty} {k l : ConvKind} :
      ¬ Keeps H Δ (.result a e) (.result b f) → Conv H Δ {} a b k → Conv H Δ {} e f l →
      Conv H Δ o (.result a e) (.result b f) .result
  /-- 03 §3.1.1 item 4. A cancellation has nothing that could convert. -/
  | settled {o : Origin} {a b : Ty} {k : ConvKind} :
      ¬ Keeps H Δ (.settled a) (.settled b) → Conv H Δ {} a b k →
      Conv H Δ o (.settled a) (.settled b) .settled
  /-- 03:23. -/
  | toVariant {o : Origin} {s : Ty} :
      s ≠ .variant → ToHost H Δ o s → Conv H Δ o s .variant .toVariant
  | toArray {o : Origin} {t : Ty} :
      Has H Δ .native (.array t) → Conv H Δ o (.array t) (.builtin .bareArray) .toBare
  | toDict {o : Origin} {k v : Ty} :
      Has H Δ .native (.dict k v) → Conv H Δ o (.dict k v) (.builtin .bareDict) .toBare
  | toCallable {o : Origin} {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
      Has H Δ .native (.func a ps qs r t) →
      Conv H Δ o (.func a ps qs r t) (.builtin .bareCallable) .toBare
  | toSignal {o : Origin} {ps : List Ty} :
      ToHost H Δ o (.signal () ps) → Conv H Δ o (.signal () ps) (.builtin .bareSignal) .toBare

/-! ## Equality and order -/

def Ty.isNumber : Ty → Bool
  | .builtin .int | .builtin .float => true
  | _ => false

/-- A number, or an enum that compares by its number (03:222). -/
def Hier.isNumeric (H : Hier) : Ty → Bool
  | .enum_ e _ => H.isPlainEnum e
  | t => t.isNumber

def Ty.isText : Ty → Bool
  | .builtin .string | .builtin .stringName => true
  | _ => false

/-- `x == null` for `x` of type `t` (03:245, ①). -/
def EqNone (t : Ty) : Prop := t = .variant ∨ ∃ u, t = .option u

/-- The typed container `s` goes to the bare container `t` (03:23). -/
inductive GoesBare (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | array {t : Ty} : Has H Δ .native (.array t) → GoesBare H Δ (.array t) (.builtin .bareArray)
  | dict {k v : Ty} :
      Has H Δ .native (.dict k v) → GoesBare H Δ (.dict k v) (.builtin .bareDict)

/-- What `==` compares once both sides have equally many layers of `Option`
(03:245, ②). -/
inductive EqInner (H : Hier) (Δ : Env) (o o' : Origin) : Ty → Ty → Prop where
  /-- Any two values of one type (02:272). -/
  | same {t : Ty} : t ≠ .void → EqInner H Δ o o' t t
  /-- Two enums compare only when they are the same (03:222). -/
  | numbers {s t : Ty} :
      H.isNumeric s = true → H.isNumeric t = true → s.isNumber = true ∨ t.isNumber = true →
      EqInner H Δ o o' s t
  | texts {s t : Ty} : s.isText = true → t.isText = true → EqInner H Δ o o' s t
  /-- By identity, whatever their classes. -/
  | objects {s t : Ty} : IsObject Δ s → IsObject Δ t → EqInner H Δ o o' s t
  | variantLeft {t : Ty} : ToHost H Δ o' t → EqInner H Δ o o' .variant t
  | variantRight {s : Ty} : ToHost H Δ o s → EqInner H Δ o o' s .variant
  /-- As a comparison of two bare containers. -/
  | bareLeft {s t : Ty} : GoesBare H Δ t s → EqInner H Δ o o' s t
  | bareRight {s t : Ty} : GoesBare H Δ s t → EqInner H Δ o o' s t

/-- `==` and `!=` between values of types `s` and `t`, neither side a `null`
literal (03:245, ②). -/
def Eqable (H : Hier) (Δ : Env) (o o' : Origin) (s t : Ty) : Prop :=
  EqInner H Δ o o' s.peel.2 t.peel.2

/-- `<`, `<=`, `>` and `>=` between values of types `s` and `t` (03:246). -/
inductive Orderable (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | same {t : Ty} : Has H Δ .ord t → Orderable H Δ t t
  | numbers {s t : Ty} :
      H.isNumeric s = true → H.isNumeric t = true → s.isNumber = true ∨ t.isNumber = true →
      Orderable H Δ s t
  | texts {s t : Ty} : s.isText = true → t.isText = true → Orderable H Δ s t

/-! ## `is` and `as` (§3.1.3) -/

/-- The label the host keeps on a container proves that its elements are of
type `t` whenever they are not empty (03:54-56, 06:31): the label names a kind,
an engine class or a script. It names no interface, no closed enum, no
signature, no scene root and no type argument. -/
inductive Labels (H : Hier) : Ty → Prop where
  | variant : Labels H .variant
  | builtin (b : Builtin) : Labels H (.builtin b)
  | cls (c : ClassRef) : Labels H (.cls c [])
  | nullable (c : ClassRef) : Labels H (.option (.cls c []))
  /-- Every number in its range is a value of the engine's open enum. -/
  | engineEnum {o : Option NameId} {n : NameId} :
      H.isPlainEnum (.engine o n) = true → Labels H (.enum_ (.engine o n) [])

/-- A value of static type `s`, not nullable, may turn out to be a `t`
(03:37, 03:41-58). -/
inductive Testable (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | keeps {s t : Ty} : Keeps H Δ s t → Testable H Δ s t
  | objects {s t : Ty} : IsObject Δ s → IsObject Δ t → CanMeet H Δ s t → Testable H Δ s t
  /-- A `Variant` shows its kind, and an object its class and its script.
  A number does not show that it is a case of a script's enum (03:40). -/
  | builtin (b : Builtin) : Testable H Δ .variant (.builtin b)
  | object {t : Ty} : IsObject Δ t → Testable H Δ .variant t
  | engineEnum {o : Option NameId} {n : NameId} :
      H.isPlainEnum (.engine o n) = true → Testable H Δ .variant (.enum_ (.engine o n) [])
  | array {s t : Ty} :
      s = .variant ∨ s = .builtin .bareArray → Labels H t → Testable H Δ s (.array t)
  | dict {s k v : Ty} :
      s = .variant ∨ s = .builtin .bareDict → Labels H k → Labels H v →
      Has H Δ .native (.dict k v) → Testable H Δ s (.dict k v)
  /-- Of the signature a function was handed over with, the run time finds out
  whether it can stand for this one (03:58), which need not cross itself. -/
  | func {s t : Ty} {ps qs : List Ty} {r : Option Ty} :
      s = .variant ∨ s = .builtin .bareCallable → Testable H Δ s (.func false ps qs r t)
  | signal {s : Ty} {ps : List Ty} :
      s = .variant ∨ s = .builtin .bareSignal → (∀ p ∈ ps, Has H Δ .native p) →
      Testable H Δ s (.signal () ps)

/-- `t` may be written after `is` and `as`: not nullable and not `void`. A type
parameter may only with a class or an interface among its constraints, since
it could stand for a nullable type otherwise (03:31). -/
def IsTarget (Δ : Env) : Ty → Prop
  | .void | .option _ => False
  | .param p => IsObject Δ (.param p)
  | _ => True

/-- `e as t` is legal for `e` of type `s` and has type `r` (03:33-37). `e is t`
is legal for the same `s` and `t`, and always true when `r = t`. -/
inductive CastsTo (H : Hier) (Δ : Env) : Ty → Ty → Ty → Prop where
  | sure {s t : Ty} :
      IsTarget Δ t → (∀ u, s ≠ .option u) → Keeps H Δ s t → CastsTo H Δ s t t
  | tested {s t : Ty} :
      IsTarget Δ t → ((∃ u, s = .option u) ∨ ¬ Keeps H Δ s t) → Testable H Δ s.peel.2 t →
      CastsTo H Δ s t (.option t)

end Types
