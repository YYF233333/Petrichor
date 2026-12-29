module

public import Types.Spec.Sub
public import Types.Spec.Cap

public section

/-
Implicit conversion (§3.1.1), and which of it leaves the host with the same
value (§6.1.1).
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
  /-- It stands on a side of a value that is made already, where item 2 of 03 §3.1.1 does not reach (principle A4.1). -/
  held : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What a `Result` or a `Settled` holds. -/
abbrev Origin.side : Origin := { held := true }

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

/-- 03 §3.1.1 item 2. `StringName` and `NodePath` do not convert to each other, nor `bool` and a number. -/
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
  | basis : Widens H (.builtin .basis) (.builtin .transform3D)
  | plane : Widens H (.builtin .transform2D) (.builtin .transform3D)
  | space : Widens H (.builtin .transform3D) (.builtin .projection)

/-- `t` under `n` more layers of `Option`. -/
def Ty.options : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .option (Ty.options n t)

/-- The outer layers of `Option`, and the type inside them. -/
@[expose] def TyN.peel {N : Type} : TyN N → Nat × TyN N
  | .option t => (t.peel.1 + 1, t.peel.2)
  | t => (0, t)

@[expose] def TyN.ownLayer {N : Type} : TyN N → Nat
  | .variant => 1
  | _ => 0

/-- Nullable layers, including the one represented by the host value itself (§3.1.1 point 3). -/
@[expose] def TyN.layerCount {N : Type} (t : TyN N) : Nat := t.peel.1 + t.peel.2.ownLayer

@[expose] def Ty.atDepth (n : Nat) (inner : Ty) : Ty := Ty.options (n - inner.ownLayer) inner

def Conv.Room (H : Hier) (Δ : Env) (n m : Nat) (s t : Ty) : Prop :=
  n ≤ m ∨ n = m + 1 ∧ t = .variant ∧ Has H Δ .notNil s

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

/-- `s ⇒ t`, with the rule that applies (03:9-23). A `void` value converts to
nothing (03:10). -/
inductive Conv (H : Hier) (Δ : Env) : Origin → Ty → Ty → ConvKind → Prop where
  | same {o : Origin} {t : Ty} : t ≠ .void → Conv H Δ o t t .same
  | upcast {o : Origin} {s t : Ty} : s ≠ .void → s ≠ t → Keeps H Δ s t → Conv H Δ o s t .upcast
  | widen {o : Origin} {s t : Ty} : o.held = false → Widens H s t → Conv H Δ o s t .widen
  /-- `n` and `m` count written question marks. A Variant can take the innermost
  one when the payload itself never occupies NIL (§3.1.1 point 3). -/
  | option {o : Origin} {s t : Ty} {n m : Nat} {k : ConvKind} :
      (∀ u, s ≠ .option u) → (∀ u, t ≠ .option u) → 1 ≤ m → Conv.Room H Δ n m s t →
      ¬ Keeps H Δ (Ty.options n s) (Ty.options m t) →
      Conv H Δ o s t k →
      Conv H Δ o (Ty.options n s) (Ty.options m t) .option
  /-- 03 §3.1.1 item 4. -/
  | result {o : Origin} {a b e f : Ty} {k l : ConvKind} :
      ¬ Keeps H Δ (.result a e) (.result b f) → Conv H Δ .side a b k → Conv H Δ .side e f l →
      Conv H Δ o (.result a e) (.result b f) .result
  /-- 03 §3.1.1 item 4. A cancellation has nothing that could convert. -/
  | settled {o : Origin} {a b : Ty} {k : ConvKind} :
      ¬ Keeps H Δ (.settled a) (.settled b) → Conv H Δ .side a b k →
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

/-! ## The same value for the host -/

/-- What the host sees of a value that crosses (06 §6.1.1): its kind. -/
inductive HostKind where
  | kind (b : Builtin)
  | object
  /-- Only the value says which, as in a `Variant`. -/
  | any
  | param (p : TypeParamId)
  /-- It does not cross. -/
  | nothing
  deriving DecidableEq

/-- An enum crosses as its number, `Some(x)` as `x`, and a container, a function
or a signal under the kind that says nothing of its type arguments. For a type
that can cross. -/
def Env.hostKind (Δ : Env) : Ty → HostKind
  | .variant => .any
  | .builtin b => .kind b
  | .enum_ _ _ => .kind .int
  | .cls _ _ | .iface _ _ | .packedScene _ => .object
  | .param p => if (Δ.bound? p).any (!·.uppers.isEmpty) then .object else .param p
  | .option t => Δ.hostKind t
  | .array _ => .kind .bareArray
  | .dict _ _ => .kind .bareDict
  | .func _ _ _ _ _ => .kind .bareCallable
  | .signal _ _ => .kind .bareSignal
  | .void | .struct_ _ _ | .result _ _ | .task _ | .settled _ | .record _ _ => .nothing

/-- `s ⇒ t`, after which the host has the same value (02 §2.6.3 item 2): both
types cross, and as one kind. A conversion between two kinds makes another value.
Every other one hands the value over as it is (03 §3.1.1 items 3 and 5). -/
def Stays (H : Hier) (Δ : Env) (s t : Ty) : Prop :=
  (∃ k, Conv H Δ {} s t k) ∧ Has H Δ .native s ∧ Has H Δ .native t ∧
  (Δ.hostKind t = .any ∨ Δ.hostKind s = Δ.hostKind t)

/-! ## Accessors by name (02 §2.2 item 4)

`x = v` is the call `s(v)`, and to read `x` is the call `g()`. So the value goes over
as an argument and as a result do, whatever the host sees of it. -/

/-- `set = s` for a property of type `t`. What `s` returns is not used. -/
def SetterFits (H : Hier) (Δ : Env) (t : Ty) (s : FuncSig) : Prop :=
  s.async = false ∧ s.opt = [] ∧ s.rest = none ∧ ∃ p k, s.req = [p] ∧ Conv H Δ {} t p k

/-- `get = g` for a property of type `t`. -/
def GetterFits (H : Hier) (Δ : Env) (t : Ty) (g : FuncSig) : Prop :=
  g.async = false ∧ g.req = [] ∧ g.opt = [] ∧ g.rest = none ∧ ∃ k, Conv H Δ {} g.ret t k

end Types
