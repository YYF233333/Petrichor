import Types.Spec.Cover

/-
Deciding whether a `match` covers every value.

Not written yet: problem P50 (lean/Problems/P50.json) replaces the `opaque` by
a definition and proves the goal about it.
-/

namespace Types.Match

/-- The branches of a `match` on a value of type `t` up to which every value is
covered, or the first description of what is missing (`Covers`). -/
opaque cover {T : Type} (split : Split T) (t : T) (rows : List Row) : Answer

end Types.Match
