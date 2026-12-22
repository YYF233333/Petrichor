import Front.Check.Form
import Front.Decls
import Std.Data.HashSet

/-
The names that the language itself gives a meaning in expressions (§2.3 point 3).
-/

namespace Check.Builtin

/-- Called by name, these go before every member of a class (§2.3 point 3, §3.5.3).
So do the engine's functions, which the view knows. -/
def functions : Std.HashSet String := .ofList
  ["len", "char", "ord", "str", "print", "print_debug", "print_stack", "get_stack", "is_instance_valid",
   "is_instance_of", "weakref", "min", "max", "clamp", "wrap", "posmod", "lerp", "snapped", "snappedi",
   "floor", "ceil", "round", "abs", "sign", "floori", "ceili", "roundi", "range", "load", "preload"]

/-- Names that any nearer declaration hides: the constructors of the built-in sums and
the constants. -/
def words : Std.HashSet String := .ofList
  ["Some", "Ok", "Err", "Finished", "Cancelled", "PI", "TAU", "INF", "NAN"]

/-- The type has the method in the table of §3.5.2, §3.4 or §3.3. -/
opaque hasMethod (t : Types.View) (name : String) : Bool

/-- The type has it as a static function: `Task.all`, `int.try_from`. -/
opaque hasStatic (t : Front.Named) (name : String) : Bool

end Check.Builtin
