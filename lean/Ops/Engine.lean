/-
Rules at both ends of an engine request (§6.2, §8.2.2). Check applies them
to the project snapshot. The game uses the same functions, extracted from
Lean's C (prims_c.py), on the running engine's methods. Only fixed-width
values cross this boundary.
-/
namespace Ops.Engine

/-- An audited method with an error getter uses the static, fixed ptrcall ABI. -/
@[export pet_engine_can_try]
def canTry (hasGetter isStatic variadic givesValue : Bool) : Bool :=
  hasGetter && isStatic && !variadic && givesValue

/-- An object argument that cannot be null has to be live at the call. -/
@[export pet_engine_needs_alive]
def needsAlive (object nullable : Bool) : Bool := object && !nullable

/-- A missing object faults only for an ordinary call promising an object. -/
@[export pet_engine_null_fault]
def nullFault (tried object nullable : Bool) : Bool := !tried && object && !nullable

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
