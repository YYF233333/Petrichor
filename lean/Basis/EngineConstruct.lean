import Basis.Engine
import Basis.EngineConvert
import Basis.EngineTypes
import Types.Dec.Construct
import Types.Spec.Select
import SpecAudit.Project

/-
Godot's answers held against the functions that say what `T(e)` does, what may be
declared again, and which method a call runs (03 §3.1.2, 02 §2.6.3).
-/

namespace Basis
open Types (Builtin Construct MemberSort MethodFacts Chain Named NameId callee)

/-! ## `T(e)` -/

/-- One of the engine's own types goes to another (03 §3.1.1). -/
def goes (s t : Builtin) : Bool := s = t || Types.Conv.widens SpecAudit.H (.builtin s) (.builtin t)

/-- `construct` for two of the engine's own types: `constructs_is` in Basis/Construct.lean. -/
def constructs (s t : Builtin) : Bool := goes s t || t.madeFrom.any (goes s)

/-- GDScript compiles these too. The first four go by conversions that are not implicit here. Every other fails when it runs, whatever
the value is (`PackedOfPacked`). -/
def onlyThere (p : Pair) : Bool :=
  p ∈ [(.transform3D, .transform2D), (.quaternion, .transform3D), (.quaternion, .projection), (.int, .color)] ||
  (packed.contains p.1 && packed.contains p.2)

def makesAnswer (p : Pair) : String := if constructs p.1 p.2 || onlyThere p then "compiles" else "refused"

namespace Godot

asked Constructs : (p ∈ pairs) (.makes p.1 p.2) => makesAnswer p
  saying if makesAnswer p = "compiles" then "" else "1: Parse Error: No constructor of \"" ++ gd p.2 ++ "\" matches the signature \"" ++ gd p.2 ++ "(" ++ gd p.1 ++ ")\"."
asked PackedOfPacked : "static func f(): return PackedInt32Array(PackedFloat64Array([1.0]))\n" => "fails" saying "1: Invalid type in 'PackedInt32Array' constructor. Cannot convert argument 1 from PackedFloat64Array to Array."
/-- Of a `Variant` with a value of type `b` in it, `b(v)` makes a `b` again. -/
asked OfVariant : (b ∈ builtins.filter (·.fromVariant)) (.script (7000 + builtins.idxOf b) ("static func f():\n\tvar a: " ++ gd b ++ "\n\tvar v: Variant = a\n\treturn type_string(typeof(" ++ gd b ++ "(v)))\n")) => gd b
/-- For a `Variant` it compiles for every type, and for these three there is nothing that could be called. -/
asked CallableOfVariant : "static func f():\n\tvar v: Variant = 5\n\treturn Callable(v)\n" => "fails" saying "3: Invalid call. Nonexistent 'Callable' constructor."
/-- The build of the script lets it by. -/
asked PathToNumber : "static func f():\n\tvar p := ^\"12\"\n\tvar s: String = p\n\treturn [int(s), int(p)]\n" => "fails" saying "4: Invalid type in 'int' constructor. Cannot convert argument 1 from NodePath to String."
/-- A function, a signal and a `RID` can be taken out by their names. -/
asked HandlesOfVariant : "static func seven(): return 7\nstatic func f():\n\tvar a := RefCounted.new()\n\tvar v: Variant = seven\n\tvar w: Variant = a.script_changed\n\tvar u: Variant = RID()\n\treturn [Callable(v).call(), Signal(w) == a.script_changed, RID(u) == RID()]\n" => "[7, true, true]"
asked VariantToVariable : "static func f():\n\tvar v: Variant = \"1\"\n\tvar a: int = v\n\treturn a\n" => "fails" saying "3: Trying to assign value of type 'String' to a variable of type 'int'."
/-- An item that does not fit becomes another one. -/
asked PackedOfAny : "static func f():\n\tvar xs: Array = [\"a\", 1.5, null, 3]\n\treturn PackedInt32Array(xs)\n" => "[0, 1, 0, 3]"

/-! ## Declaring again -/

/-- The members that a script can write, as GDScript has them. -/
def written : List (MemberSort × String) :=
  [(.field, "var m := 1"), (.constant, "const m := 1"), (.enumCase, "enum { m }"), (.signal, "signal m"), (.nested, "enum m { A }"),
   (.method, "func m(): pass"), (.static, "static func m(): pass"), (.field, "static var m := 1")]

def twoWritten : List (((MemberSort × String) × (MemberSort × String)) × Nat) := (written.flatMap fun a => written.map (a, ·)).zipIdx

/-- What Godot says of a member under the name of one above. -/
def whyNotAgain (above below : MemberSort) : String :=
  let function (s : MemberSort) := s == .method || s == .static
  if !function below then "The member \"m\" already exists in parent class C."
  else if function above then "The function signature doesn't match the parent."
  else "Member \"m\" is not a function."

asked DeclaredAgain : (p ∈ twoWritten) (.script (8000 + p.2) ("class C:\n\t" ++ p.1.1.2 ++ "\nclass D extends C:\n\t" ++ p.1.2.2 ++ "\n")) =>
  if p.1.1.1.again p.1.2.1 then "compiles" else "refused"
  saying if p.1.1.1.again p.1.2.1 then "" else "4: Parse Error: " ++ whyNotAgain p.1.1.1 p.1.2.1
/-- What a class of the engine has under a name, and what a script declares there. -/
def overEngine : List (((MemberSort × MemberSort) × String) × Nat) :=
  [((.hook, .method), "func _process(_d): pass"), ((.native, .method), "func get_name() -> StringName: return &\"a\""),
   ((.hook, .static), "static func _process(_d: float) -> void: pass"), ((.property, .field), "var name := 1"), ((.signal, .signal), "signal ready"), ((.signal, .field), "var ready := 1"),
   ((.constant, .constant), "const NOTIFICATION_READY := 1")].zipIdx

/-- A method that the engine does not call is refused as a warning, which a project can turn off. -/
asked OverEngine : (p ∈ overEngine) (.script (8100 + p.2) ("class C extends Node:\n\t" ++ p.1.2 ++ "\n")) =>
  if p.1.1.1.again p.1.1.2 then "compiles" else "refused"
  saying if p.1.1.1.again p.1.1.2 then "" else "2: Parse Error: "
/-- A name of the engine is free for a member of another kind: a method called as a signal or a property is, and a variable called as a method is. -/
asked OverEngineTaken : "class C extends Node:\n\tvar get_name := 1\n\tfunc ready(): return 2\n\tfunc name(): return 3\n" => "compiles"
/-- A class within a class may take any name of the class above, and each class sees its own. -/
asked ClassAgain : "class C:\n\tclass m:\n\t\tstatic func who(): return \"C\"\n\tfunc up(): return m.who()\nclass D extends C:\n\tclass m:\n\t\tstatic func who(): return \"D\"\n\tfunc own(): return m.who()\nstatic func f(): return [C.m.who(), D.m.who(), D.new().up(), D.new().own()]\n" => "[\"C\", \"D\", \"C\", \"D\"]"

end Godot

end Basis
