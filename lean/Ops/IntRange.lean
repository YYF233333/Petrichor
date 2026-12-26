/-
The engine ABI gives these widths to integer arguments (§6.2). The checker and
the game both need the bounds, even though every one of them is an int in Core-K.
-/
namespace Ops

inductive IntRange where
  | int8 | int16 | int32 | uint8 | uint16 | uint32 | char32
  deriving DecidableEq, Repr, Inhabited

def IntRange.bounds : IntRange → Int64 × Int64
  | .int8 => (-128, 127)
  | .int16 => (-32768, 32767)
  | .int32 => (-2147483648, 2147483647)
  | .uint8 => (0, 255)
  | .uint16 => (0, 65535)
  | .uint32 | .char32 => (0, 4294967295)

end Ops
