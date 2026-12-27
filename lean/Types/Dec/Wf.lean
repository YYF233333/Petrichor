module

public import Types.Dec.Shape
public import Types.Dec.Meet
import all Types.Ty

public section

/-! Deciding whether constraints hold in a type and among type parameters. -/

namespace Types

/-- Shape already establishes arity, so an empty argument list needs no lookup. -/
def argsMeet (H : Hier) (Δ : Env) : Ty → Bool
  | .cls c ts => ts.isEmpty || (H.cls? c).all fun e => satisfies H Δ e.typeParams ts
  | .iface i ts => ts.isEmpty || (H.iface? i).all fun e => satisfies H Δ e.typeParams ts
  | .struct_ s ts => ts.isEmpty || (H.struct? s).all fun e => satisfies H Δ e.typeParams ts
  | .enum_ (.script d) ts => ts.isEmpty || (H.enum? d).all fun e => satisfies H Δ e.typeParams ts
  | .packedScene t => sub H Δ t H.node
  | _ => true

def allArgsMeet (H : Hier) (Δ : Env) (t : Ty) : Bool :=
  argsMeet H Δ t && t.children.attach.all (fun c => allArgsMeet H Δ c.val)
termination_by sizeOf t
decreasing_by
  obtain ⟨c, h⟩ := c
  cases t <;> simp [TyN.children] at h ⊢
  case func =>
    rcases h with rfl | m | m | m
    · omega
    · have := List.sizeOf_lt_of_mem m; omega
    · have := List.sizeOf_lt_of_mem m; omega
    · simp [m]; omega
  all_goals first
    | (have := List.sizeOf_lt_of_mem h; omega)
    | (subst c; omega)
    | (rcases h with rfl | rfl <;> omega)

/-- Decides `WfTy`. -/
def wfTy (H : Hier) (Δ : Env) (t : Ty) : Bool :=
  shapedTy H Δ t && allArgsMeet H Δ t

/-- Check each upper bound against those before it, in declaration order. -/
def wfEnv (H : Hier) (Δ : Env) : Bool :=
  decide (Δ.map TypeParam.id).Nodup && Δ.all fun p => bounds #[] p.bound.uppers
where
  bounds (seen : Array Upper) : List Upper → Bool
    | [] => true
    | u :: us =>
      wfTy H Δ u.ty && seen.all (fun v => canMeet H Δ v.ty u.ty) && bounds (seen.push u) us

end Types
