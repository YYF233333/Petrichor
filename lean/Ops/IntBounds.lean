module

public import Ops.IntRange

public section

namespace Ops

def IntRange.bounds : IntRange → Int64 × Int64
  | .int8 => (-128, 127)
  | .int16 => (-32768, 32767)
  | .int32 => (-2147483648, 2147483647)
  | .uint8 => (0, 255)
  | .uint16 => (0, 65535)
  | .uint32 | .char32 => (0, 4294967295)
  | .uint2 => (0, 3)
  | .uint4 => (0, 15)

end Ops
