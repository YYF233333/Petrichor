module

public import Types.Ty

public section

/-
The nominal order `≤` and the value-preserving upcast `⊑` (§2.6.2, §2.6.3).
Citations are chapter:line of docs/spec.
-/

namespace Types

/-- `s ≤ t` (02:190-194): the reflexive transitive closure of what the
declarations say. Type arguments never vary (02:194): a step from `cls c args`
puts `args` into the clause as written.

A parameter's constraint gives one step to the constraint itself (02:312).
The walk goes on from there, but never into the constraint's type
arguments. -/
inductive Sub (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | refl (t : Ty) : Sub H Δ t t
  | trans {s t u : Ty} : Sub H Δ s t → Sub H Δ t u → Sub H Δ s u
  /-- `extends`, with the default base filled in. -/
  | base {c : ClassRef} {e : ClassEntry} {args : List Ty} {b : ClassApp} :
      H.cls? c = some e → args.length = e.typeParams.length → e.base = some b →
      Sub H Δ (.cls c args) (b.ty.subst (.of e.typeParams args))
  | implements {c : ClassRef} {e : ClassEntry} {args : List Ty} {i : IfaceApp} :
      H.cls? c = some e → args.length = e.typeParams.length → i ∈ e.implements →
      Sub H Δ (.cls c args) (i.ty.subst (.of e.typeParams args))
  | parent {i : DeclId} {e : IfaceEntry} {args : List Ty} {j : IfaceApp} :
      H.iface? i = some e → args.length = e.typeParams.length → j ∈ e.parents →
      Sub H Δ (.iface i args) (j.ty.subst (.of e.typeParams args))
  /-- Every interface is below `Object` (02:192). -/
  | object {i : DeclId} {e : IfaceEntry} {args : List Ty} :
      H.iface? i = some e → args.length = e.typeParams.length → Sub H Δ (.iface i args) H.object
  /-- 02:193. -/
  | scene {s t : Ty} : Sub H Δ s t → Sub H Δ (.packedScene s) (.packedScene t)
  | bareScene (t : Ty) : Sub H Δ (.packedScene t) H.scene
  | param {p : TypeParamId} {b : Bound} {u : Upper} :
      Δ.bound? p = some b → u ∈ b.uppers → Sub H Δ (.param p) u.ty

/-- `s ⊑ t` (02:195-208). Containers, structs, enums, signals and records keep
their parts exactly; `void` is only above itself. -/
inductive Keeps (H : Hier) (Δ : Env) : Ty → Ty → Prop where
  | sub {s t : Ty} : Sub H Δ s t → Keeps H Δ s t
  | option {s t : Ty} : Keeps H Δ s t → Keeps H Δ (.option s) (.option t)
  | result {a b e f : Ty} :
      Keeps H Δ a b → Keeps H Δ e f → Keeps H Δ (.result a e) (.result b f)
  | task {s t : Ty} : Keeps H Δ s t → Keeps H Δ (.task s) (.task t)
  | settled {s t : Ty} : Keeps H Δ s t → Keeps H Δ (.settled s) (.settled t)
  /-- `F` may stand for `G` (02:203-206): both async or both sync, `F` accepts
  every argument count of `G`, takes at each position what `G` takes there,
  and gives what `G` gives. -/
  | func {a : Bool} {ps qs ps' qs' : List Ty} {r r' : Option Ty} {t t' : Ty} :
      (∀ n, (FuncSig.mk a ps' qs' r' t').Accepts n → (FuncSig.mk a ps qs r t).Accepts n) →
      (∀ i p p', (FuncSig.mk a ps' qs' r' t').at i = some p' →
        (FuncSig.mk a ps qs r t).at i = some p → Keeps H Δ p' p) →
      Keeps H Δ t t' →
      Keeps H Δ (.func a ps qs r t) (.func a ps' qs' r' t')

/-- `t` is below every type of `P`, itself one of them. -/
def IsLeast (le : Ty → Ty → Prop) (P : Ty → Prop) (t : Ty) : Prop :=
  P t ∧ ∀ u, P u → le t u

end Types
