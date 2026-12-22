import Types.Spec.Meet

/-
Well-formed types, constraints and declarations: what the theorems of this
layer take as premises.
-/

namespace Types

/-- `t` may stand where a value has a type (§2.6.1, 02:281-287): everything it
names is declared, type arguments are complete and meet their constraints,
and `void` appears only as a result (02:167).

It includes the normal form of function types, on which the identity of types
rests (`Types/Normal.lean`). -/
inductive WfTy (H : Hier) (Δ : Env) : Ty → Prop where
  | variant : WfTy H Δ .variant
  | builtin (b : Builtin) : WfTy H Δ (.builtin b)
  | cls {c : ClassRef} {e : ClassEntry} {args : List Ty} :
      H.cls? c = some e → Satisfies H Δ e.typeParams args → (∀ a ∈ args, WfTy H Δ a) →
      WfTy H Δ (.cls c args)
  | iface {i : DeclId} {e : IfaceEntry} {args : List Ty} :
      H.iface? i = some e → Satisfies H Δ e.typeParams args → (∀ a ∈ args, WfTy H Δ a) →
      WfTy H Δ (.iface i args)
  | struct_ {s : DeclId} {e : StructEntry} {args : List Ty} :
      H.struct? s = some e → Satisfies H Δ e.typeParams args → (∀ a ∈ args, WfTy H Δ a) →
      WfTy H Δ (.struct_ s args)
  | enum_ {d : DeclId} {e : EnumEntry} {args : List Ty} :
      H.enum? d = some e → Satisfies H Δ e.typeParams args → (∀ a ∈ args, WfTy H Δ a) →
      WfTy H Δ (.enum_ (.script d) args)
  | engineEnum {o : Option NameId} {n : NameId} {e : EngineEnumEntry} :
      H.engineEnum? o n = some e → WfTy H Δ (.enum_ (.engine o n) [])
  /-- The root is `Node` or below, and not nullable (02:170). -/
  | packedScene {t : Ty} : WfTy H Δ t → Sub H Δ t H.node → WfTy H Δ (.packedScene t)
  | option {t : Ty} : WfTy H Δ t → WfTy H Δ (.option t)
  | array {t : Ty} : WfTy H Δ t → WfTy H Δ (.array t)
  | dict {k v : Ty} : WfTy H Δ k → WfTy H Δ v → WfTy H Δ (.dict k v)
  | result {s t : Ty} : WfTy H Δ s → WfTy H Δ t → WfTy H Δ (.result s t)
  | task {t : Ty} : (t ≠ .void → WfTy H Δ t) → WfTy H Δ (.task t)
  | settled {t : Ty} : (t ≠ .void → WfTy H Δ t) → WfTy H Δ (.settled t)
  | func {a : Bool} {ps qs : List Ty} {r : Option Ty} {t : Ty} :
      (∀ p ∈ ps, WfTy H Δ p) → (∀ q ∈ qs, WfTy H Δ q) → (∀ u, r = some u → WfTy H Δ u) →
      (t ≠ .void → WfTy H Δ t) →
      -- The normal form: the last optional parameter is not of the tail's type.
      (r.isSome = true → qs.getLast? ≠ r) →
      WfTy H Δ (.func a ps qs r t)
  | signal {ps : List Ty} : (∀ p ∈ ps, WfTy H Δ p) → WfTy H Δ (.signal () ps)
  | record {ns : List NameId} {ts : List Ty} :
      ns.length = ts.length → 2 ≤ ts.length → ns.Nodup → (∀ t ∈ ts, WfTy H Δ t) →
      WfTy H Δ (.record ns ts)
  | param {p : TypeParamId} : (Δ.bound? p).isSome = true → WfTy H Δ (.param p)

/-- A list of type parameters is legal (02:258-270, 02:311). The constraints
may use every parameter of the list (02:108). -/
structure WfEnv (H : Hier) (Δ : Env) : Prop where
  ids    : (Δ.map (·.id)).Nodup
  uppers : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, WfTy H Δ u.ty
  /-- No two constraints of a parameter exclude each other (02:311). -/
  meet   : ∀ p ∈ Δ, ∀ u ∈ p.bound.uppers, ∀ v ∈ p.bound.uppers, CanMeet H Δ u.ty v.ty

/-- The class entry `e` of `c` is legal by itself, given the entries it
mentions. -/
structure WfClass (H : Hier) (c : ClassRef) (e : ClassEntry) : Prop where
  params  : WfEnv H e.typeParams
  /-- Only `Object` has no base (02:21). -/
  root    : e.base = none ↔ c = .engine H.objectId
  base    : ∀ b, e.base = some b → WfTy H e.typeParams b.ty ∧
              ∃ d, H.cls? b.cls = some d ∧ d.depth < e.depth
  ifaces  : ∀ i ∈ e.implements, WfTy H e.typeParams i.ty ∧
              ∃ d, H.iface? i.iface = some d ∧ d.depth < e.depth
  /-- The engine's classes extend one another and take no type arguments. -/
  engine  : ∀ n, c = .engine n →
              e.typeParams = [] ∧ e.implements = [] ∧ ∀ b, e.base = some b → ∃ m, b.cls = .engine m

structure WfIface (H : Hier) (e : IfaceEntry) : Prop where
  params  : WfEnv H e.typeParams
  parents : ∀ i ∈ e.parents, WfTy H e.typeParams i.ty ∧
              ∃ d, H.iface? i.iface = some d ∧ d.depth < e.depth

structure WfStruct (H : Hier) (s : DeclId) (e : StructEntry) : Prop where
  params : WfEnv H e.typeParams
  fields : ∀ f ∈ e.fields, ∃ t, H.fieldTy? s f.name = some t ∧ WfTy H e.typeParams t

structure WfEnum (H : Hier) (d : DeclId) (e : EnumEntry) : Prop where
  params  : WfEnv H e.typeParams
  numbers : ∀ cs, e.cases = .plain cs → cs ≠ [] ∧ ∀ c ∈ cs, (H.caseNumber? d c).isSome = true
  fields  : ∀ cs, e.cases = .payload cs → cs ≠ [] ∧ ∀ c ∈ cs, ∀ f ∈ c.2, WfTy H e.typeParams f.2

/-- Every declaration is legal, and the ones the language itself needs exist.
Each condition concerns one entry, so whoever brings an entry in can check it
there. -/
structure WfHier (H : Hier) : Prop where
  classes : ∀ c e, H.cls? c = some e → WfClass H c e
  ifaces  : ∀ i e, H.iface? i = some e → WfIface H e
  structs : ∀ s e, H.struct? s = some e → WfStruct H s e
  enums   : ∀ d e, H.enum? d = some e → WfEnum H d e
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
  count : ∃ ds : List DeclId, ds.length ≤ H.declCount ∧
      ∀ d, (H.struct? d).isSome = true ∨ (H.enum? d).isSome = true → d ∈ ds

end Types
