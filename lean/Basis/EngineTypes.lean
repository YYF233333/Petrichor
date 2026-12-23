import Basis.Form

/- What Godot answers about types, declarations and overriding (02 §2.6, §2.7). One script for each premise. -/

namespace Basis.Godot
open Types (Builtin)

asked VoidNoParam : "static func g(a: void): pass\n" => "refused"
asked VoidNoVariable : "static func g():\n\tvar a: void\n" => "refused"
asked VoidNoElement : "static func g() -> Array[void]: return []\n" => "refused"

/-- Every type of the engine goes into a `Variant`. -/
asked IntoVariant : (b ∈ builtins) (.script (1000 + (builtins.idxOf b)) ("static func g(a: " ++ gd b ++ ") -> Variant: return a\n")) => "compiles"
/-- And a `Variant` into every type, though it may hold another. -/
asked OutOfVariant : (b ∈ builtins) (.script (2000 + (builtins.idxOf b)) ("static func g(a: Variant) -> " ++ gd b ++ ": return a\n")) => "compiles"
asked VariantMember : "static func g(v: Variant): return v.anything\n" => "compiles"

asked IntWraps : "static func f():\n\treturn 9223372036854775807 + 1\n" => "-9223372036854775808"
asked FloatIs64 : "static func f():\n\treturn 0.1 + 0.2 == 0.30000000000000004\n" => "true"
asked WeakRefs : "static func g(o: Object) -> WeakRef: return weakref(o)\nstatic func h(w: WeakRef):\n\tvar r: int = w.get_ref()\n\treturn r\n" => "compiles"
asked SceneRoot : "static func g(s: PackedScene) -> Control: return s.instantiate()\nstatic func h(s: PackedScene) -> RefCounted: return s.instantiate()\n" => "refused"
asked SceneMakesNode : "static func g(s: PackedScene) -> Node: return s.instantiate()\n" => "compiles"
asked SceneIsResource : "static func g(s: PackedScene) -> Resource: return s\nstatic func h(s: Resource) -> RefCounted: return s\nstatic func i(s: RefCounted) -> Object: return s\n" => "compiles"
asked EnumNumbers : "enum E { A, B = 5, C }\nstatic func f(): return [E.A, E.B, E.C]\n" => "[0, 5, 6]"

/-! ## The order of classes -/

asked BelowBase : "class A: pass\nclass B extends A: pass\nstatic func g(b: B) -> A: return b\n" => "compiles"
asked DefaultBase : "class A: pass\nstatic func g(a: A) -> RefCounted: return a\n" => "compiles"
asked NotBySameMembers : "class A:\n\tfunc m(): pass\nclass B:\n\tfunc m(): pass\nstatic func g(b: B) -> A: return b\n" => "refused"
asked UpKeepsObject : "class A: pass\nstatic func f():\n\tvar a := A.new()\n\tvar o: Object = a\n\treturn is_same(a, o)\n" => "true"
asked UpDoesNotLook : "static func f():\n\tvar n: Node = Node.new()\n\tn.free()\n\tvar o: Object = n\n\treturn is_instance_valid(o)\n" => "false"
asked ArrayFixed : "static func g(xs: Array[Node2D]) -> Array[Node]: return xs\n" => "refused"
asked ArrayFixedDown : "static func g(xs: Array[Node]) -> Array[Node2D]: return xs\n" => "refused"
asked DictFixed : "static func g(d: Dictionary[String, int]) -> Dictionary[String, float]: return d\n" => "refused"
asked ArrayShared : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar bare: Array = ints\n\tbare.append(2)\n\treturn ints\n" => "[1, 2]"

/-! ## Overriding -/

def over (inC inD : String) : String :=
  "class A: pass\nclass B extends A: pass\nclass C:\n\t" ++ inC ++ "\nclass D extends C:\n\t" ++ inD ++ "\n"

asked OverResultDown : (over "func m() -> A: return null" "func m() -> B: return null") => "compiles"
asked OverResultUp : (over "func m() -> B: return null" "func m() -> A: return null") => "refused"
asked OverParamUp : (over "func m(x: B): pass" "func m(x: A): pass") => "compiles"
asked OverParamDown : (over "func m(x: A): pass" "func m(x: B): pass") => "refused"
asked OverResultWiden : (over "func m() -> float: return 0" "func m() -> int: return 0") => "refused"
asked OverParamWiden : (over "func m(x: int): pass" "func m(x: float): pass") => "refused"
asked OverParamVariant : (over "func m(x: int): pass" "func m(x: Variant): pass") => "compiles"
asked OverResultVariant : (over "func m() -> Variant: return 0" "func m() -> int: return 0") => "compiles"
asked OverMoreOptional : (over "func m(x: int): pass" "func m(x: int, y: int = 0): pass") => "compiles"
asked OverMoreRequired : (over "func m(x: int): pass" "func m(x: int, y: int): pass") => "refused"
asked OverLessOptional : (over "func m(x: int = 0): pass" "func m(x: int): pass") => "refused"
asked OverMoreRest : (over "func m(x: int): pass" "func m(x: int, ...rest: Array): pass") => "compiles"
asked OverVoidByValue : (over "func m() -> void: pass" "func m() -> int: return 0") => "refused"
asked OverValueByVoid : (over "func m() -> int: return 0" "func m() -> void: pass") => "refused"
asked OverStatic : (over "static func m(): pass" "static func m(): pass") => "compiles"
asked OverByStatic : (over "func m(): pass" "static func m(): pass") => "refused"
asked OverField : (over "var x := 1" "var x := 2") => "refused"
asked OverSignal : (over "signal s" "signal s") => "refused"
asked OverNative : "class D extends Node:\n\tfunc get_name() -> StringName: return &\"\"\n" => "refused"
asked OverHookMore : "class D extends Node:\n\tfunc _process(delta: float, extra: int) -> void: pass\n" => "refused"
asked OverHookNarrow : "class D extends Node:\n\tfunc _process(delta: int) -> void: pass\n" => "refused"
asked OverHookResult : "class D extends Node:\n\tfunc _get_configuration_warnings() -> int: return 0\n" => "refused"

/-! ## `super` -/

asked SuperBySource : "class C:\n\tfunc m() -> String: return \"C\"\nclass D extends C:\n\tfunc m() -> String: return \"D\" + super.m()\n\tfunc n() -> String: return super.m()\nclass E extends D:\n\tfunc m() -> String: return \"E\" + super()\nstatic func f(): return [E.new().m(), E.new().n()]\n" => "[\"EDC\", \"C\"]"
asked SuperStaysVirtual : "class C:\n\tfunc m() -> String: return name()\n\tfunc name() -> String: return \"C\"\nclass D extends C:\n\tfunc m() -> String: return super.m()\n\tfunc name() -> String: return \"D\"\nstatic func f(): return D.new().m()\n" => "D"
asked SuperNoValue : "class C:\n\tfunc m(): pass\nclass D extends C:\n\tfunc m():\n\t\tvar s = super.m\n\t\treturn s\n" => "refused"
asked SuperNoField : "class C:\n\tvar x := 1\nclass D extends C:\n\tfunc m(): return super.x\n" => "refused"
asked SuperInLambda : "class C:\n\tfunc m(): return 1\nclass D extends C:\n\tfunc m(): return (func(): return super.m()).call()\nstatic func f(): return D.new().m()\n" => "1"
asked SuperInStatic : "class C:\n\tstatic func m(): return 1\nclass D extends C:\n\tstatic func n(): return super.m()\n" => "compiles"
asked SuperInit : "class C:\n\tfunc _init(): pass\nclass D extends C:\n\tfunc m(): super._init()\n" => "compiles"
asked SuperHook : "class D extends Node:\n\tfunc _ready(): super._ready()\n" => "refused"
asked SuperAbstract : "@abstract class C:\n\t@abstract func m()\nclass D extends C:\n\tfunc m(): super.m()\n" => "refused"

end Basis.Godot
