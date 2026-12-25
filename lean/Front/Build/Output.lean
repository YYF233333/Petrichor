import Front.Check.Program.Contract

namespace Front.Build

structure Emitted where
  artifact : ByteArray
  /-- The table of src/exec/lines.h for it. -/
  lines    : ByteArray

/-- Why a checked file gets no program. That says nothing against its source. -/
structure Stop where
  at_  : Option Out.Place
  text : String

end Front.Build
