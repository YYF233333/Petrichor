/-
The engine ABI gives these widths to integer arguments (§6.2). The wire
uses the constructor indices. Ops.IntBounds gives the limits for each width.
-/
module

public section

namespace Ops

inductive IntRange where
  | int8 | int16 | int32 | uint8 | uint16 | uint32 | char32 | uint2 | uint4
  deriving DecidableEq, Repr, Inhabited

end Ops
