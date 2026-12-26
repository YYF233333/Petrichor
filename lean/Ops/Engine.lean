/-
Rules at both ends of an engine request (§6.2, §8.2.2). Check applies them
to the project snapshot. The game uses the same functions, extracted from
Lean's C (prims_c.py), on the running engine's methods. Ops.EngineResult
handles the replies. Only fixed-width values cross this boundary.
-/
module

public section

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

end Ops.Engine
