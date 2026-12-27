module

public import Front.Scene.Model

public section

/- One snapshot for project checking, also used by the driver protocol. -/

namespace Front.Check.Program

structure Source where
  /-- The full `res://` path. -/
  path  : String
  bytes : ByteArray

/-- The project as it was at one moment. The `i`-th script is the file `i + 1`, as file 0 is the prelude. -/
structure Snapshot where
  debug   : Bool
  scripts : List Source
  /-- The project beside its scripts, whose files have the numbers behind those of the scripts. None where nobody has
  supplied it, which says nothing of what is there. -/
  world   : Option Scene.World := none

end Front.Check.Program
