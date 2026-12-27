module

public import Front.Check.Program.Contract

public section

namespace Front.Build

structure Emitted where
  artifact : ByteArray
  /-- The table of src/exec/lines.h for it. -/
  lines    : ByteArray

/-- Why a checked file gets no program. That says nothing against its source. -/
structure Stop where
  at_  : Option Out.Place
  text : String

/-- What became of a script. The numbers are those of the answer. -/
inductive Status where
  | done
  /-- There is an error in the source. -/
  | invalid
  /-- The compiler does not support something in it yet. -/
  | unsupported

structure Built where
  path   : String
  status : Status
  /-- Empty unless `done`. -/
  program : Emitted
  /-- Empty if `done`, and only then. -/
  errors : List String
  /-- These say nothing of the status, and any can have them. -/
  notices : List Check.Program.Told

end Front.Build
