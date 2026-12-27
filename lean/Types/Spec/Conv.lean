module

public import Types.Spec.Meet

public section

/-
What a value can do beside being assigned (`Conv`): encoding (§6.4), `==` and `<`
(§3.5.1), `is` and `as` (§3.1.3).
-/

namespace Types

/-! ## Encoding -/

/-- `Variant(e)`, `Array(e)` and `Dictionary(e)` encode a value of type `t`
(06:115-121). A signal that is known to be hidden from the host is refused,
also inside `Some`; of one that comes through a variable the run time
decides. -/
def Encodes (H : Hier) (Δ : Env) (o : Origin) (t : Ty) : Prop :=
  Has H Δ .data t ∧ ∀ ps, t.peel.2 = .signal () ps → o.signal ≠ .hidden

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

/-- The container, function or signal `s` goes to the bare type `t` by itself (03:23). -/
inductive GoesBare (H : Hier) (Δ : Env) (o : Origin) : Ty → Ty → Prop where
  | array {t : Ty} : Has H Δ .native (.array t) → GoesBare H Δ o (.array t) (.builtin .bareArray)
  | dict {k v : Ty} :
      Has H Δ .native (.dict k v) → GoesBare H Δ o (.dict k v) (.builtin .bareDict)
  | func {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
      Has H Δ .native (.func a ps qs r t) → GoesBare H Δ o (.func a ps qs r t) (.builtin .bareCallable)
  | signal {ps : List Ty} :
      ToHost H Δ o (.signal () ps) → GoesBare H Δ o (.signal () ps) (.builtin .bareSignal)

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
  /-- As a comparison of two bare ones. -/
  | bareLeft {s t : Ty} : GoesBare H Δ o' t s → EqInner H Δ o o' s t
  | bareRight {s t : Ty} : GoesBare H Δ o s t → EqInner H Δ o o' s t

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
