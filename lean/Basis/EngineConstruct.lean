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
open Types (Builtin Construct MemberSort Above MethodFacts Chain Named NameId callee)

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

/-- The members of the name `m` that a script can write, as GDScript has them. -/
def writtenAs (m : String) : List (MemberSort × String) :=
  [(.field, "var " ++ m ++ " := 1"), (.constant, "const " ++ m ++ " := 1"), (.enumCase, "enum { " ++ m ++ " }"), (.signal, "signal " ++ m),
   (.nested, "enum " ++ m ++ " { A }"), (.method, "func " ++ m ++ "(): pass"), (.static, "static func " ++ m ++ "(): pass"),
   (.field, "static var " ++ m ++ " := 1"), (.class_, "class " ++ m ++ ": pass")]

def written : List (MemberSort × String) := writtenAs "m"

def twoWritten : List (((MemberSort × String) × (MemberSort × String)) × Nat) := (written.flatMap fun a => written.map (a, ·)).zipIdx

/-- What Godot says of a member under the name of one above. -/
def whyNotAgain (above below : MemberSort) : String :=
  let function (s : MemberSort) := s == .method || s == .static
  if !function below then "The member \"m\" already exists in parent class C."
  else if function above then "The function signature doesn't match the parent."
  else "Member \"m\" is not a function."

asked DeclaredAgain : (p ∈ twoWritten) (.script (8000 + p.2) ("class C:\n\t" ++ p.1.1.2 ++ "\nclass D extends C:\n\t" ++ p.1.2.2 ++ "\n")) =>
  if (Above.script p.1.1.1).again p.1.2.1 then "compiles" else "refused"
  saying if (Above.script p.1.1.1).again p.1.2.1 then "" else "4: Parse Error: " ++ whyNotAgain p.1.1.1 p.1.2.1

/-- A name of each kind that `Node` has. -/
def ofNode : List (Above × String) :=
  [(.hook, "_ready"), (.native, "queue_free"), (.property, "name"), (.signal, "ready"), (.constant, "NOTIFICATION_READY"), (.enum_, "ProcessMode")]

/-- What GDScript takes there. The check of a function looks at methods alone, that of every other member at no method and at no enum, and nothing
looks at a class. -/
def besideEngine (above : Above) (below : MemberSort) : Bool :=
  match below with
  | .class_ => true
  | .method => above != .native
  | .static => above != .native && above != .hook
  | _ => above == .hook || above == .native || above == .enum_

/-- What Godot prints. A method that the engine does not call is refused as a warning, which a project can turn off, and a static one has another
signature as well. -/
def besideSays (above : Above) (below : MemberSort) : String :=
  if besideEngine above below then "" else if above == .native && below == .static then "2: Parse Error: | 2: Parse Error: " else "2: Parse Error: "

def overEngine : List (((Above × MemberSort) × String) × Nat) :=
  (ofNode.flatMap fun (a, name) => (writtenAs name).map fun (b, code) => ((a, b), code)).zipIdx

asked OverEngine : (p ∈ overEngine) (.script (8100 + p.2) ("class C extends Node:\n\t" ++ p.1.2 ++ "\n")) =>
  if besideEngine p.1.1.1 p.1.1.2 then "compiles" else "refused"
  saying besideSays p.1.1.1 p.1.1.2
/-- The engine asks for a method, and this is none. It says nothing. -/
asked ReadyAsVariable : "static func f():\n\tvar n := Node.new()\n\tvar s := GDScript.new()\n\ts.source_code = \"extends Node\\nstatic var ran := []\\nvar _ready = func(): ran.append(1)\\n\"\n\ts.reload()\n\tn.set_script(s)\n\tn.notification(Node.NOTIFICATION_READY)\n\tn.free()\n\treturn s.get(\"ran\")\n" => "[]"
asked ClassTakesCall : "class C extends Node:\n\tclass get_name: pass\nstatic func f(c: C): return c.get_name()\n" => "refused" saying "3: Parse Error: Member \"get_name\" is not a function. | 3: Parse Error: Name \"get_name\" called as a function but is a"
/-- A class within a class may take any name of the class above, and each class sees its own. -/
asked ClassAgain : "class C:\n\tclass m:\n\t\tstatic func who(): return \"C\"\n\tfunc up(): return m.who()\nclass D extends C:\n\tclass m:\n\t\tstatic func who(): return \"D\"\n\tfunc own(): return m.who()\nstatic func f(): return [C.m.who(), D.m.who(), D.new().up(), D.new().own()]\n" => "[\"C\", \"D\", \"C\", \"D\"]"

end Godot

end Basis
