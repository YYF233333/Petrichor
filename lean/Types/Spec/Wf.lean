module

public import Types.Spec.Meet

public section

/-
What the theorems of this layer take as premises, and what the declaration
checks establish.

`Shaped` and `ShapedTy` are the premises: names are declared, the numbers of
type arguments are right, and walks upwards end. They say nothing about
constraints, whose checks use the relations themselves (02:191, 03:91). The
type of a struct's field may depend on `D ≤ Base` while it is still open
whether an interface that `D` implements accepts its type arguments. So a
project always meets the premises, once a declaration without a legal shape is
answered as not declared or by a substitute.

`WfHier` and `WfTy` are the result: the shape together with the constraints.
-/

namespace Types

/-! ## Shape -/

/-- Everything `t` names is declared and has as many type arguments as its
declaration has parameters. `void` stands only as a result (02:167), functions
are in normal form (`Types/Normal.lean`), and parameters are in scope. -/
inductive ShapedTy (H : Hier) (Δ : Env) : Ty → Prop where
  | variant : ShapedTy H Δ .variant
  | builtin (b : Builtin) : ShapedTy H Δ (.builtin b)
  | cls {c : ClassRef} {e : ClassEntry} {args : List Ty} :
      H.cls? c = some e → args.length = e.typeParams.length → (∀ a ∈ args, ShapedTy H Δ a) →
      ShapedTy H Δ (.cls c args)
  | iface {i : DeclId} {e : IfaceEntry} {args : List Ty} :
      H.iface? i = some e → args.length = e.typeParams.length → (∀ a ∈ args, ShapedTy H Δ a) →
      ShapedTy H Δ (.iface i args)
  | struct_ {s : DeclId} {e : StructEntry} {args : List Ty} :
      H.struct? s = some e → args.length = e.typeParams.length → (∀ a ∈ args, ShapedTy H Δ a) →
      ShapedTy H Δ (.struct_ s args)
  | enum_ {d : DeclId} {e : EnumEntry} {args : List Ty} :
      H.enum? d = some e → args.length = e.typeParams.length → (∀ a ∈ args, ShapedTy H Δ a) →
      ShapedTy H Δ (.enum_ (.script d) args)
  | engineEnum {o : Option NameId} {n : NameId} {e : EngineEnumEntry} :
      H.engineEnum? o n = some e → ShapedTy H Δ (.enum_ (.engine o n) [])
  | packedScene {t : Ty} : ShapedTy H Δ t → ShapedTy H Δ (.packedScene t)
  | option {t : Ty} : ShapedTy H Δ t → ShapedTy H Δ (.option t)
  | array {t : Ty} : ShapedTy H Δ t → ShapedTy H Δ (.array t)
  | dict {k v : Ty} : ShapedTy H Δ k → ShapedTy H Δ v → ShapedTy H Δ (.dict k v)
  | result {s t : Ty} : ShapedTy H Δ s → ShapedTy H Δ t → ShapedTy H Δ (.result s t)
  | task {t : Ty} : (t ≠ .void → ShapedTy H Δ t) → ShapedTy H Δ (.task t)
  | settled {t : Ty} : (t ≠ .void → ShapedTy H Δ t) → ShapedTy H Δ (.settled t)
  | func {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
      (∀ p ∈ ps, ShapedTy H Δ p) → (∀ q ∈ qs, ShapedTy H Δ q) →
      (∀ u, r = some u → ShapedTy H Δ u) → (t ≠ .void → ShapedTy H Δ t) →
      -- The normal form: the last optional parameter is not of the tail's type.
      (r.isSome = true → qs.getLast? ≠ r) →
      ShapedTy H Δ (.func a ps qs r t)
  | signal {n : Unit} {ps : List Ty} : (∀ p ∈ ps, ShapedTy H Δ p) → ShapedTy H Δ (.signal n ps)
  | record {ns : List NameId} {ts : List Ty} :
      ns.length = ts.length → 2 ≤ ts.length → ns.Nodup → (∀ t ∈ ts, ShapedTy H Δ t) →
      ShapedTy H Δ (.record ns ts)
  | param {p : TypeParamId} : (Δ.bound? p).isSome = true → ShapedTy H Δ (.param p)

/-- The constraints may use every parameter of the list (02:108). -/
structure ShapedEnv (H : Hier) (Δ : Env) : Prop where
  ids    : (Δ.map (·.id)).Nodup
  uppers : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, ShapedTy H Δ u.ty

structure ShapedClass (H : Hier) (c : ClassRef) (e : ClassEntry) : Prop where
  params : ShapedEnv H e.typeParams
  /-- Only `Object` has no base (02:21). -/
  root   : e.base = none ↔ c = .engine H.objectId
  base   : ∀ b, e.base = some b → ShapedTy H e.typeParams b.ty ∧
             ∃ d, H.cls? b.cls = some d ∧ d.depth < e.depth
  ifaces : ∀ i ∈ e.implements, ShapedTy H e.typeParams i.ty ∧
             ∃ d, H.iface? i.iface = some d ∧ d.depth < e.depth
  /-- The engine's classes extend one another and take no type arguments. -/
  engine : ∀ n, c = .engine n →
             e.typeParams = [] ∧ e.implements = [] ∧ ∀ b, e.base = some b → ∃ m, b.cls = .engine m

structure ShapedIface (H : Hier) (e : IfaceEntry) : Prop where
  params  : ShapedEnv H e.typeParams
  parents : ∀ i ∈ e.parents, ShapedTy H e.typeParams i.ty ∧
              ∃ d, H.iface? i.iface = some d ∧ d.depth < e.depth

structure ShapedStruct (H : Hier) (s : DeclId) (e : StructEntry) : Prop where
  params : ShapedEnv H e.typeParams
  fields : ∀ f ∈ e.fields, ∃ t, H.fieldTy? s f.name = some t ∧ ShapedTy H e.typeParams t

structure ShapedEnum (H : Hier) (e : EnumEntry) : Prop where
  params : ShapedEnv H e.typeParams
  fields : ∀ cs, e.cases = .payload cs → ∀ c ∈ cs, ∀ f ∈ c.2, ShapedTy H e.typeParams f.2

/-- Every declaration has a legal shape, and the ones the language itself needs
exist. Each condition concerns one entry, so whoever brings an entry in can
check it there. -/
structure Shaped (H : Hier) : Prop where
  classes : ∀ c e, H.cls? c = some e → ShapedClass H c e
  ifaces  : ∀ i e, H.iface? i = some e → ShapedIface H e
  structs : ∀ s e, H.struct? s = some e → ShapedStruct H s e
  enums   : ∀ d e, H.enum? d = some e → ShapedEnum H e
  object     : (H.cls? (.engine H.objectId)).isSome = true
  refCounted : Sub H [] (.cls (.engine H.refCountedId) []) H.object
  resource   : Sub H [] (.cls (.engine H.resourceId) []) (.cls (.engine H.refCountedId) [])
  scene      : Sub H [] H.scene (.cls (.engine H.resourceId) [])
  node       : Sub H [] H.node H.object
  conversionError : ∃ n, H.struct? H.conversionErrorId = some ⟨[], [⟨n, false⟩]⟩ ∧
      H.fieldTy? H.conversionErrorId n = some (.builtin .string)
  cancelReason : ∃ a b c, H.enum? H.cancelReasonId = some ⟨[], .plain [a, b, c]⟩ ∧
      H.caseNumber? H.cancelReasonId a = some 0 ∧ H.caseNumber? H.cancelReasonId b = some 1 ∧
      H.caseNumber? H.cancelReasonId c = some 2
  /-- `declCount` counts every struct and enum. -/
  count : ∃ ds : List DeclId, ds.length ≤ H.declCount () ∧
      ∀ d, (H.struct? d).isSome = true ∨ (H.enum? d).isSome = true → d ∈ ds

/-! ## Shape and constraints -/

/-- `u` is `t` or a part of it. -/
inductive Occurs (u : Ty) : Ty → Prop where
  | self : Occurs u u
  | child {t c : Ty} : c ∈ t.children → Occurs u c → Occurs u t

/-- A scene has `Node` or a type below it as its root (02:170). -/
def RootOk (H : Hier) (Δ : Env) : Ty → Prop
  | .packedScene t => Sub H Δ t H.node
  | _ => True

/-- The outermost declaration of `t` accepts its type arguments (02:285), and
the root of a scene is `Node` or below (02:170). -/
def ArgsMeet (H : Hier) (Δ : Env) : Ty → Prop
  | .cls c args => ∀ e, H.cls? c = some e → Satisfies H Δ e.typeParams args
  | .iface i args => ∀ e, H.iface? i = some e → Satisfies H Δ e.typeParams args
  | .struct_ s args => ∀ e, H.struct? s = some e → Satisfies H Δ e.typeParams args
  | .enum_ (.script d) args => ∀ e, H.enum? d = some e → Satisfies H Δ e.typeParams args
  | t => RootOk H Δ t

/-- `t` may stand where a value has a type (§2.6.1, 02:281-287). -/
structure WfTy (H : Hier) (Δ : Env) (t : Ty) : Prop where
  shaped : ShapedTy H Δ t
  args   : ∀ u, Occurs u t → ArgsMeet H Δ u

/-- A list of type parameters is legal (02:258-270). -/
structure WfEnv (H : Hier) (Δ : Env) : Prop where
  shaped : ShapedEnv H Δ
  uppers : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, WfTy H Δ u.ty
  /-- No two constraints of a parameter exclude each other (02:311). -/
  meet   : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, ∀ v ∈ p.bound.uppers, CanMeet H Δ u.ty v.ty

/-- Every declaration is legal as far as types go: its own parameters, the
types it writes, and at least one case in each enum (02:51), each with its
number. -/
structure WfHier (H : Hier) : Prop where
  shaped  : Shaped H
  classes : ∀ c e, H.cls? c = some e → WfEnv H e.typeParams ∧
              (∀ b, e.base = some b → WfTy H e.typeParams b.ty) ∧
              ∀ i ∈ e.implements, WfTy H e.typeParams i.ty
  ifaces  : ∀ i e, H.iface? i = some e → WfEnv H e.typeParams ∧
              ∀ j ∈ e.parents, WfTy H e.typeParams j.ty
  structs : ∀ s e, H.struct? s = some e → WfEnv H e.typeParams ∧
              ∀ f ∈ e.fields, WfTy H e.typeParams (H.fieldTy s f.name)
  plain   : ∀ d ps cs, H.enum? d = some ⟨ps, .plain cs⟩ → WfEnv H ps ∧ cs ≠ [] ∧
              ∀ c ∈ cs, (H.caseNumber? d c).isSome = true
  payload : ∀ d ps cs, H.enum? d = some ⟨ps, .payload cs⟩ → WfEnv H ps ∧ cs ≠ [] ∧
              ∀ c ∈ cs, ∀ f ∈ c.2, WfTy H ps f.2

end Types
