import Types.Proof.Steps

/-
Deciding `≤` and `⊑`.

Not written yet: problem P40 (lean/Problems/P40.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Every type one step up (`Up`). -/
def upsOf (H : Hier) (Δ : Env) : Ty → List Ty
  | .cls c as => match H.cls? c with
    | some e => if as.length = e.typeParams.length then
        (e.base.toList.map (·.ty) ++ e.implements.map (·.ty)).map (Ty.subst (.of e.typeParams as)) else []
    | none => []
  | .iface i as => match H.iface? i with
    | some e => if as.length = e.typeParams.length then
        H.object :: e.parents.map fun j => j.ty.subst (.of e.typeParams as) else []
    | none => []
  | .packedScene _ => [H.scene]
  | .param p => match Δ.bound? p with | some b => b.uppers.map (·.ty) | none => []
  | _ => []

/-- Decides `Sub`. -/
opaque sub (H : Hier) (Δ : Env) (s t : Ty) : Bool

/-- Decides `Keeps`. -/
opaque keeps (H : Hier) (Δ : Env) (s t : Ty) : Bool

end Types
