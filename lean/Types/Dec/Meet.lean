import Types.Dec.Order
import Types.Dec.Cap
import Types.Dec.Finite

/-
Deciding whether type arguments meet their constraints, whether a method
stands for another, and whether two object types exclude each other.

Not written yet: problem P43 (lean/Problems/P43.json) replaces each `opaque`
by a definition and proves the goals about it.
-/

namespace Types

/-- Decides `Satisfies`. -/
opaque satisfies (H : Hier) (Δ : Env) (ps : List TypeParam) (args : List Ty) : Bool

/-- Decides `Replaces`. -/
opaque replaces (H : Hier) (Δ : Env) (F G : MethodSig) : Bool

/-- Decides `Fulfils`. -/
opaque fulfils (H : Hier) (Δ : Env) (m r : MemberKind) : Bool

/-- Decides `HasUpper`. -/
opaque hasUpper (H : Hier) (Δ : Env) (ts : List Ty) : Bool

/-- Decides `HasLower`. -/
opaque hasLower (H : Hier) (Δ : Env) (ts : List Ty) : Bool

/-- Decides `CanMeet`. It asks for a member only by a name that both types
have, and for none when one type is below the other. -/
opaque canMeet (H : Hier) (Δ : Env) (s t : Ty) : Bool

end Types
