import Types.Spec.Wf

/-
Deciding the shape of types and declarations.

Not written yet: problem P46 (lean/Problems/P46.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Decides `ShapedTy`. -/
opaque shapedTy (H : Hier) (Δ : Env) (t : Ty) : Bool

/-- Decides `ShapedEnv`. -/
opaque shapedEnv (H : Hier) (Δ : Env) : Bool

/-- Decides `ShapedClass`. -/
opaque shapedClass (H : Hier) (c : ClassRef) (e : ClassEntry) : Bool

/-- Decides `ShapedIface`. -/
opaque shapedIface (H : Hier) (e : IfaceEntry) : Bool

/-- Decides `ShapedStruct`. -/
opaque shapedStruct (H : Hier) (s : DeclId) (e : StructEntry) : Bool

/-- Decides `ShapedEnum`. -/
opaque shapedEnum (H : Hier) (e : EnumEntry) : Bool

end Types
