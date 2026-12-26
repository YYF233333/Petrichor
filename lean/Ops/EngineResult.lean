/- How the game reads the result of an engine request (§8.2.2). -/
module

public section

namespace Ops.Engine

/-- The getter reports the last operation on this thread. Value results
can be empty even on success. No more calls once a stop is pending. -/
@[export pet_engine_reads_error]
def readsError (object present stopped : Bool) : Bool :=
  !stopped && (!object || !present)

/-- The indicator for objects is the pointer. For values it is the code.
The adapter passes zero if the getter was not needed. -/
@[export pet_engine_failed]
def failed (object present : Bool) (code : UInt64) : Bool :=
  if object then !present else code != 0

end Ops.Engine
