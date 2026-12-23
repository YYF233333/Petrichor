import Basis.Form
import Types.Spec.Select

/- What Godot answers about types, declarations and overriding (02 §2.6, §2.7). One script for each premise. -/

namespace Basis.Godot
open Types (Builtin MethodFacts Chain callee)

asked VoidNoParam : "static func g(a: void): pass\n" => "refused"
asked VoidNoVariable : "static func g():\n\tvar a: void\n" => "refused"
asked VoidNoElement : "static func g() -> Array[void]: return []\n" => "refused"

/-- Every type of the engine goes into a `Variant`. -/
asked IntoVariant : (b ∈ builtins) (.script (1000 + (builtins.idxOf b)) ("static func g(a: " ++ gd b ++ ") -> Variant: return a\n")) => "compiles"
/-- And a `Variant` into every type, though it may hold another. -/
asked OutOfVariant : (b ∈ builtins) (.script (2000 + (builtins.idxOf b)) ("static func g(a: Variant) -> " ++ gd b ++ ": return a\n")) => "compiles"
/-- Godot looks for the member when the program runs. -/
asked VariantMember : "class A:\n\tvar x := 3\nstatic func g(v: Variant): return v.x\nstatic func f(): return [g(A.new()), g({\"x\": 4}), g(Vector2(5, 6))]\n" => "[3, 4, 5.0]"
asked VariantNoMember : "static func g(v: Variant): return v.x\nstatic func f(): return g(1)\n" => "fails"
/-- And the value stays of its kind. -/
asked VariantKeepsKind : (b ∈ builtins) (.script (3000 + (builtins.idxOf b)) ("static func f():\n\tvar a: " ++ gd b ++ "\n\tvar v: Variant = a\n\treturn type_string(typeof(v))\n")) => gd b

asked IntWraps : "static func f():\n\treturn 9223372036854775807 + 1\n" => "-9223372036854775808"
asked FloatIs64 : "static func f():\n\treturn 0.1 + 0.2 == 0.30000000000000004\n" => "true"
asked WeakRefs : "static func f():\n\tvar o := RefCounted.new()\n\tvar w: WeakRef = weakref(o)\n\tvar v: Variant = w.get_ref()\n\tvar same: bool = v == o\n\tv = null\n\to = null\n\tv = w.get_ref()\n\treturn [same, v]\n" => "[true, <null>]"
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
/-- Called through the class above, the value arrives as it is. -/
asked OverParamVariant : "class C:\n\tfunc m(x: int): return x\nclass D extends C:\n\tfunc m(x: Variant): return [typeof(x) == TYPE_INT, x]\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(3)\n" => "[true, 3]"
asked OverResultVariant : "class C:\n\tfunc m() -> Variant: return 1\nclass D extends C:\n\tfunc m() -> int: return 5\nstatic func f():\n\tvar c: C = D.new()\n\tvar v: Variant = c.m()\n\treturn v\n" => "5"
/-- Of the 2,025 pairs, those under which Godot sees the same value, and those where only a look at the value says whether it is a `t`. -/
asked OverPairs : (p ∈ triedPairs) (.stands p.1 p.2) => if p.1.same p.2 || p.1.unproved p.2 then "compiles" else "refused"
/-- The value goes through as it is: the number of an enum, and an array with its type. -/
asked OverEnum : "enum E { A, B }\nclass C:\n\tfunc m(x: E) -> int: return 0\nclass D extends C:\n\tfunc m(x: int) -> E:\n\t\treturn E.B if x == 1 else E.A\nstatic func f():\n\tvar c: C = D.new()\n\treturn [c.m(E.B), c.m(E.A)]\n" => "[1, 0]"
asked OverArray : "class C:\n\tfunc m(xs: Array[int]) -> Array: return []\nclass D extends C:\n\tfunc m(xs: Array) -> Array[int]:\n\t\txs.append(3)\n\t\treturn xs\nstatic func f():\n\tvar c: C = D.new()\n\tvar xs: Array[int] = [1, 2]\n\tvar ys := c.m(xs)\n\treturn [xs, is_same(xs, ys), ys.get_typed_builtin() == TYPE_INT]\n" => "[[1, 2, 3], true, true]"
/-- The setter of a property and a method that the engine calls stand for a signature too. -/
asked OverSetter : "class C:\n\tvar n := 0\n\tvar x: int:\n\t\tset = s\n\tfunc s(v: Variant): n = v + 1\nstatic func f():\n\tvar c := C.new()\n\tc.x = 4\n\treturn c.n\n" => "5"
asked OverHook : "class D extends Node:\n\tfunc _input(event: Variant): pass\n" => "compiles"
/-- A default value is that of the method that runs. -/
asked OverOwnDefault : "class C:\n\tfunc m(x: int = 1): return x\nclass D extends C:\n\tfunc m(x: int = 2): return x\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m()\n" => "2"
asked OverMoreOptional : (over "func m(x: int): pass" "func m(x: int, y: int = 0): pass") => "compiles"
asked OverMoreRequired : (over "func m(x: int): pass" "func m(x: int, y: int): pass") => "refused"
asked OverLessOptional : (over "func m(x: int = 0): pass" "func m(x: int): pass") => "refused"
asked OverMoreRest : (over "func m(x: int): pass" "func m(x: int, ...rest: Array): pass") => "compiles"
asked OverVoidByValue : (over "func m() -> void: pass" "func m() -> int: return 0") => "refused"
asked OverValueByVoid : (over "func m() -> int: return 0" "func m() -> void: pass") => "refused"
/-! ### Which method runs

The answers are what `callee` (Types/Spec/Select.lean) says of the calls in the script. -/

/-- What Godot prints for a list of texts, or for one. -/
def shown (found : List (Option String)) : String := "[" ++ String.intercalate ", " (found.map fun c => "\"" ++ c.getD "refused" ++ "\"") ++ "]"
def ran (found : Option String) : String := found.getD "refused"

/-- Classes from the lowest up, each of which declares the one method that the script calls. -/
def classes (names : List String) (f : MethodFacts := {}) : Chain String := names.map (·, fun _ => some f)
def fixed (names : List String) : Chain String := classes names { static := true }
/-- A class that does not declare it, above others. -/
def without (name : String) (above : Chain String) : Chain String := (name, fun _ => none) :: above
/-- In a static method there is no object. -/
def nobody : Chain String := []

def statics : String := "class C:\n\tstatic func make(): return \"C\"\n\tstatic func via(): return make()\n\tfunc by_self(): return self.make()\n\tfunc by_name(): return make()\nclass D extends C:\n\tstatic func make(): return \"D\"\n\tstatic func above(): return super.make()\n"
/-- A static function of the same name goes by the class before the dot, and in a static function by the class it is written in. -/
asked StaticByClass : (statics ++ "static func f(): return [C.make(), D.make(), D.via()]\n") => shown [callee nobody nobody true (.ofClass (fixed ["C"])) 0, callee nobody nobody true (.ofClass (fixed ["D", "C"])) 0, callee (fixed ["C"]) nobody true .bare 0]
/-- Through an instance it goes by the class of the object, also behind a bare name in an instance method. -/
asked StaticByObject : (statics ++ "static func f():\n\tvar c: C = D.new()\n\treturn [c.make(), c.by_self(), c.by_name(), C.new().by_name()]\n") => shown [callee nobody (fixed ["D", "C"]) true .ofValue 0, callee (fixed ["C"]) (fixed ["D", "C"]) false .ofValue 0, callee (fixed ["C"]) (fixed ["D", "C"]) false .bare 0, callee (fixed ["C"]) (fixed ["C"]) false .bare 0]
asked StaticFitsResult : (over "static func m() -> int: return 1" "static func m() -> String: return \"\"") => "refused"
asked StaticFitsParams : (over "static func m(x: int): pass" "static func m(): pass") => "refused"
asked StaticVariant : "class C:\n\tstatic func m(x: int) -> Variant: return x\nclass D extends C:\n\tstatic func m(x: Variant) -> int: return 7\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(3)\n" => "7"
/-- In a closure Godot goes by the class that it is written in, unless the closure has something else of the object in it. -/
asked StaticInClosure : (statics.replace "\tfunc by_name(" "\tvar k := 1\n\tfunc bare():\n\t\tvar g := func(): return make()\n\t\treturn g.call()\n\tfunc beside():\n\t\tvar g := func(): return [make(), k]\n\t\treturn g.call()\n\tfunc by_name(" ++ "static func f(): return [D.new().bare(), D.new().beside()]\n") => "[\"C\", [\"D\", 1]]"
/-- A static function taken as a value from an object, and called where the object is gone. -/
asked StaticAsValue : (statics ++ "static func g(c: C) -> Callable: return c.make\nstatic func f(): return [g(D.new()).call(), g(C.new()).call()]\n") => shown [callee nobody (fixed ["D", "C"]) true .ofValue 0, callee nobody (fixed ["C"]) true .ofValue 0]
asked StaticOfFreed : "class C extends Node:\n\tstatic func make(): return 1\nstatic func f():\n\tvar c := C.new()\n\tc.free()\n\treturn c.make()\n" => "fails"
/-- From an object `super` finds a static function above as well. -/
asked SuperToStatic : (statics ++ "class E extends C:\n\tstatic func make(): return \"E\"\n\tfunc up(): return super.make()\nstatic func f(): return E.new().up()\n") => ran (callee (fixed ["E", "C"]) (fixed ["E", "C"]) false .above 0)
asked SuperNoInstance : "class C:\n\tfunc m(): return 1\nclass D extends C:\n\tstatic func n(): return super.m()\n" => ran (callee (without "D" (classes ["C"])) nobody true .above 0)
asked StaticByInstance : (over "static func m(): pass" "func m(): pass") => "refused"
asked OverByStatic : (over "func m(): pass" "static func m(): pass") => "refused"
asked OverField : (over "var x := 1" "var x := 2") => "refused"
asked OverSignal : (over "signal s" "signal s") => "refused"
asked OverNative : "class D extends Node:\n\tfunc get_name() -> StringName: return &\"\"\n" => "refused"
asked OverHookMore : "class D extends Node:\n\tfunc _process(delta: float, extra: int) -> void: pass\n" => "refused"
asked OverHookNarrow : "class D extends Node:\n\tfunc _process(delta: int) -> void: pass\n" => "refused"
asked OverHookResult : "class D extends Node:\n\tfunc _get_configuration_warnings() -> int: return 0\n" => "refused"

/-! ## `super` -/

asked SuperBySource : "class C:\n\tfunc m() -> String: return \"C\"\nclass D extends C:\n\tfunc m() -> String: return \"D\" + super.m()\n\tfunc n() -> String: return super.m()\nclass E extends D:\n\tfunc m() -> String: return \"E\" + super()\nstatic func f(): return [E.new().m(), E.new().n()]\n" => shown [do return "E" ++ (← callee (classes ["E", "D", "C"]) (classes ["E", "D", "C"]) false .above 0) ++ (← callee (classes ["D", "C"]) (classes ["E", "D", "C"]) false .above 0), callee (classes ["D", "C"]) (classes ["E", "D", "C"]) false .above 0]
asked SuperStaysVirtual : "class C:\n\tfunc m() -> String: return name()\n\tfunc name() -> String: return \"C\"\nclass D extends C:\n\tfunc m() -> String: return super.m()\n\tfunc name() -> String: return \"D\"\nstatic func f(): return D.new().m()\n" => ran (callee (classes ["C"]) (classes ["D", "C"]) false .bare 0)
asked SuperNoValue : "class C:\n\tfunc m(): pass\nclass D extends C:\n\tfunc m():\n\t\tvar s = super.m\n\t\treturn s\n" => "refused"
asked SuperNoField : "class C:\n\tvar x := 1\nclass D extends C:\n\tfunc m(): return super.x\n" => "refused"
asked SuperInLambda : "class C:\n\tfunc m(): return 1\nclass D extends C:\n\tfunc m(): return (func(): return super.m()).call()\nstatic func f(): return D.new().m()\n" => "1"
asked SuperInStatic : (statics ++ "class E extends D:\n\tstatic func make(): return \"E\" + super()\nstatic func f(): return [D.above(), E.above(), E.make()]\n") => shown [callee (fixed ["D", "C"]) nobody true .above 0, callee (fixed ["D", "C"]) nobody true .above 0, (callee (fixed ["E", "D", "C"]) nobody true .above 0).map ("E" ++ ·)]
/-- `super._init` runs the one above the class that it is written in. -/
asked SuperInit : "class C:\n\tvar n := 0\n\tfunc _init(k: int = 5): n += k\nclass D extends C:\n\tfunc _init(): super(2)\n\tfunc again():\n\t\tsuper._init(10)\n\t\treturn n\nclass E extends D:\n\tfunc _init(): n = 100\nstatic func f(): return [D.new().again(), E.new().again()]\n" => "[12, 110]"
/-- A bare `_init` runs that of the object's own class, whose parameters nothing holds to those of the class at hand. -/
asked OwnInit : "class C:\n\tvar n := 0\n\tfunc _init(): n += 1\n\tfunc again():\n\t\t_init()\n\t\treturn n\nclass D extends C:\n\tfunc _init(k: int = 7): n += k\nstatic func f(): return [C.new().again(), D.new().again()]\n" => "[2, 14]"
asked OwnInitArguments : "class C:\n\tfunc _init(): pass\n\tfunc again():\n\t\t_init()\n\t\treturn \"ran\"\nclass D extends C:\n\tfunc _init(k: int): pass\nstatic func f(): return D.new(1).again()\n" => "fails"
asked SuperHook : "class D extends Node:\n\tfunc _ready(): super._ready()\n" => ran (callee (classes ["D"] ++ classes ["Node"] { body := false }) (classes ["D"]) false .above 0)
asked SuperAbstract : "@abstract class C:\n\t@abstract func m()\nclass D extends C:\n\tfunc m(): super.m()\n" => ran (callee (classes ["D"] ++ classes ["C"] { body := false }) (classes ["D"]) false .above 0)

end Basis.Godot
