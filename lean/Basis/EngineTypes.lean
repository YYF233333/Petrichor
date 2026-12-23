import Basis.Form
import Types.Spec.Select

/- What Godot answers about types, declarations and overriding (02 §2.6, §2.7). One script for each premise. -/

namespace Basis.Godot
open Types (Builtin MethodFacts Chain callee)

asked VoidNoParam : "static func g(a: void): pass\n" => "refused" saying "1: Parse Error: \"void\" is only allowed for a function return type."
asked VoidNoVariable : "static func g():\n\tvar a: void\n" => "refused" saying "2: Parse Error: \"void\" is only allowed for a function return type."
asked VoidNoElement : "static func g() -> Array[void]: return []\n" => "refused" saying "1: Parse Error: \"void\" is only allowed for a function return type."

/-- Every type of the engine goes into a `Variant`. -/
asked IntoVariant : (b ∈ builtins) (.script (1000 + (builtins.idxOf b)) ("static func g(a: " ++ gd b ++ ") -> Variant: return a\n")) => "compiles"
/-- And a `Variant` into every type, though it may hold another. -/
asked OutOfVariant : (b ∈ builtins) (.script (2000 + (builtins.idxOf b)) ("static func g(a: Variant) -> " ++ gd b ++ ": return a\n")) => "compiles"
/-- What is in it is looked at when the program runs. -/
asked OutOfVariantLooks : "static func g(a: Variant) -> int: return a\nstatic func f():\n\tvar x: Variant = \"x\"\n\treturn [g(2.5), g(x)]\n" => "[2, 0]" saying "1: Trying to return a value of type \"String\" from a function whose return type is \"int\"."
/-- Godot looks for the member when the program runs. -/
asked VariantMember : "class A:\n\tvar x := 3\nstatic func g(v: Variant): return v.x\nstatic func f(): return [g(A.new()), g({\"x\": 4}), g(Vector2(5, 6))]\n" => "[3, 4, 5.0]"
asked VariantNoMember : "static func g(v: Variant): return v.x\nstatic func f(): return g(1)\n" => "fails" saying "1: Invalid access to property or key 'x' on a base object of type 'int'."
/-- And the value stays of its kind. -/
asked VariantKeepsKind : (b ∈ builtins) (.script (3000 + (builtins.idxOf b)) ("static func f():\n\tvar a: " ++ gd b ++ "\n\tvar v: Variant = a\n\treturn type_string(typeof(v))\n")) => gd b

asked IntWraps : "static func f():\n\treturn 9223372036854775807 + 1\n" => "-9223372036854775808"
/-- At 2^24 a number of 32 bits could not tell the next one, and at 2^53 one of 64 bits cannot. -/
asked FloatIs64 : "static func f():\n\tvar x := 16777216.0\n\tvar y := 9007199254740992.0\n\treturn [x + 1.0 == x, y + 1.0 == y, y + 2.0 > y]\n" => "[false, true, true]"
/-- What it is and gives. The variable is typed, since the function is declared to give a `Variant` (`WeakInferred`). -/
asked WeakRefs : "static func f():\n\tvar o := RefCounted.new()\n\tvar w: WeakRef = weakref(o)\n\tvar v: Variant = w.get_ref()\n\tvar same: bool = v == o\n\tv = null\n\to = null\n\tv = w.get_ref()\n\treturn [same, v]\n" => "[true, <null>]"
/-- `weakref()` and `get_ref()` are declared to give a `Variant`. -/
asked WeakInferred : "static func f(u: WeakRef):\n\tvar w := weakref(RefCounted.new())\n\tvar x := u.get_ref()\n\treturn [w, x]\n" => "refused" saying "2: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.) | 3: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"
asked WeakOfNode : "static func f():\n\tvar n := Node.new()\n\tvar w: WeakRef = weakref(n)\n\tn.free()\n\treturn w.get_ref()\n" => "<null>"
asked SceneRoot : "static func g(s: PackedScene) -> Control: return s.instantiate()\n" => "compiles"
asked SceneArgument : "static func g(p: PackedScene[Node]): return p\n" => "refused" saying "1: Parse Error: Only arrays and dictionaries can specify collection element types."
asked SceneNotOther : "static func g(s: PackedScene) -> RefCounted: return s.instantiate()\n" => "refused" saying "1: Parse Error: Cannot return value of type \"Node\" because the function return type is \"RefCounted\"."
asked SceneEmpty : "static func f(): return PackedScene.new().instantiate() == null\n" => "true" saying "1: Failed to instantiate scene state of \"\", node count is 0. Make sure the PackedScene resource is valid."
asked SceneMakesNode : "static func g(s: PackedScene) -> Node: return s.instantiate()\n" => "compiles"
asked SceneIsResource : "static func g(s: PackedScene) -> Resource: return s\nstatic func h(s: Resource) -> RefCounted: return s\nstatic func i(s: RefCounted) -> Object: return s\n" => "compiles"
asked EnumNumbers : "enum E { A, B = 5, C }\nstatic func f(): return [E.A, E.B, E.C]\n" => "[0, 5, 6]"

/-! ## The order of classes -/

asked BelowBase : "class A: pass\nclass B extends A: pass\nstatic func g(b: B) -> A: return b\n" => "compiles"
asked DefaultBase : "class A: pass\nstatic func g(a: A) -> RefCounted: return a\n" => "compiles"
asked NotBySameMembers : "class A:\n\tfunc m(): pass\nclass B:\n\tfunc m(): pass\nstatic func g(b: B) -> A: return b\n" => "refused" saying "5: Parse Error: Cannot return value of type \"B\" because the function return type is \"A\"."
asked UpKeepsObject : "class A: pass\nstatic func f():\n\tvar a := A.new()\n\tvar o: Object = a\n\treturn is_same(a, o)\n" => "true"
/-- From one typed variable to another, and as a result: the freed object stays the one that it was. -/
asked UpDoesNotLook : "static func up() -> Node:\n\tvar n := Node2D.new()\n\tn.free()\n\treturn n\nstatic func f():\n\tvar x := Node2D.new()\n\tvar y := Node2D.new()\n\tx.free()\n\ty.free()\n\tvar o: Object = x\n\treturn [is_instance_valid(o), is_same(x, o), is_same(y, o), is_same(null, o), typeof(up()) == TYPE_OBJECT]\n" => "[false, true, false, false, true]"
asked UpLooksAtArgument : "static func g(n: Node): return is_instance_valid(n)\nstatic func f():\n\tvar x := Node2D.new()\n\tx.free()\n\treturn g(x)\n" => "fails" saying "5: Invalid type in function 'g' in base 'GDScript'. The Object-derived class of argument 1 (previously freed) is not a subclass of the expected argument class."
asked UpLooksAtField : "class Holder:\n\tvar n: Node\nstatic func f():\n\tvar h := Holder.new()\n\tvar x := Node2D.new()\n\tx.free()\n\th.n = x\n\treturn \"went on\"\n" => "fails" saying "7: Invalid assignment of property or key 'n' with value of type 'previously freed' on a base object of type 'RefCounted (Holder)'."
/-- In the object's own method, and by the bare name, it goes through. With `self.` it does not. -/
asked UpBareField : "class Holder:\n\tvar n: Node\n\tfunc put():\n\t\tvar x := Node2D.new()\n\t\tx.free()\n\t\tn = x\n\t\treturn is_same(n, x)\nstatic func f(): return Holder.new().put()\n" => "true"
asked ArrayFixed : "static func g(xs: Array[Node2D]) -> Array[Node]: return xs\n" => "refused" saying "1: Parse Error: Cannot return value of type \"Array[Node2D]\" because the function return type is \"Array[Node]\"."
asked ArrayFixedDown : "static func g(xs: Array[Node]) -> Array[Node2D]: return xs\n" => "refused" saying "1: Parse Error: Cannot return value of type \"Array[Node]\" because the function return type is \"Array[Node2D]\"."
asked DictFixed : "static func g(d: Dictionary[String, int]) -> Dictionary[String, float]: return d\n" => "refused" saying "1: Parse Error: Cannot return value of type \"Dictionary[String, int]\" because the function return type is \"Dictionary[String, float]\"."
asked ArrayShared : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar bare: Array = ints\n\tbare.append(2)\n\treturn ints\n" => "[1, 2]"
/-- `Array[Variant]` is the array without a type, and takes every other: a new one has no label, and one that was given keeps its own. -/
asked AnyIsBare : "static func f():\n\tvar a: Array[Variant] = [1]\n\ta.append(\"x\")\n\tvar ints: Array[int] = [1]\n\tvar b: Array[Variant] = ints\n\treturn [a.is_typed(), is_same(ints, b), b.is_typed()]\n" => "[false, true, true]"
asked AnyIsBareDict : "static func f():\n\tvar d: Dictionary[String, int] = {\"x\": 1}\n\tvar e: Dictionary[Variant, Variant] = d\n\treturn [is_same(d, e), e.is_typed()]\n" => "[true, true]"
asked DictionaryChecked : "static func g(d: Dictionary[String, int]): return d[\"x\"]\nstatic func f():\n\tvar v: Variant = {\"x\": \"bad\"} as Dictionary[String, String]\n\treturn g(v)\n" => "fails" saying "4: Invalid type in function 'g' in base 'GDScript'. The dictionary of argument 1 (Dictionary[String, String]) does not have the same element type as the expected typed dictionary argument."
/-- A dictionary with `Variant` for its values goes into a parameter that promises more, and not into a variable. -/
asked DictPartial : "static func g(d: Dictionary[String, int]): return d[\"x\"]\nstatic func f():\n\tvar d: Dictionary[String, Variant] = {\"x\": \"wrong\"}\n\treturn g(d)\n" => "wrong"
asked DictPartialVariable : "static func f():\n\tvar a: Dictionary[String, Variant] = {\"a\": 1}\n\tvar b: Dictionary[String, int] = a\n\treturn b\n" => "fails" saying "3: Trying to assign a dictionary of type \"Dictionary[String, Nil]\" to a variable of type \"Dictionary[String, int]\"."
/-- Where a key or a value is a `Variant`, the dictionary passes though it holds something else. -/
asked DictionaryLetIn : "static func g(d: Dictionary[String, int]): return d[\"x\"]\nstatic func f():\n\tvar any: Dictionary[String, Variant] = {\"x\": \"bad\"}\n\tvar v: Variant = any\n\treturn [v is Dictionary[String, int], g(v)]\n" => "[false, \"bad\"]"

/-! ## Overriding -/

def over (inC inD : String) : String :=
  "class A: pass\nclass B extends A: pass\nclass C:\n\t" ++ inC ++ "\nclass D extends C:\n\t" ++ inD ++ "\n"

asked OverResultDown : (over "func m() -> A: return null" "func m() -> B: return null") => "compiles"
asked OverResultUp : (over "func m() -> B: return null" "func m() -> A: return null") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> B\"."
asked OverParamUp : (over "func m(x: B): pass" "func m(x: A): pass") => "compiles"
asked OverParamDown : (over "func m(x: A): pass" "func m(x: B): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m(A) -> Variant\"."
asked OverResultWiden : (over "func m() -> float: return 0" "func m() -> int: return 0") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> float\"."
/-- Below a typed array, a typed dictionary and an enum a method may give what has no such promise, and it arrives. -/
asked OverResultLoose : "enum E { A }\nclass C:\n\tfunc a() -> Array[int]: return [1]\n\tfunc d() -> Dictionary[String, int]: return {\"a\": 1}\n\tfunc e() -> E: return E.A\nclass D extends C:\n\tfunc a() -> Array: return [\"x\"]\n\tfunc d() -> Dictionary: return {\"a\": \"x\"}\n\tfunc e() -> int: return 7\nstatic func f():\n\tvar c: C = D.new()\n\treturn [c.a()[0], c.d()[\"a\"], c.e()]\n" => "[\"x\", \"x\", 7]"
asked OverParamWiden : (over "func m(x: int): pass" "func m(x: float): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m(int) -> Variant\"."
/-- Called through the class above, the value arrives as it is. -/
asked OverParamVariant : "class C:\n\tfunc m(x: int): return x\nclass D extends C:\n\tfunc m(x: Variant): return [typeof(x) == TYPE_INT, x]\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(3)\n" => "[true, 3]"
asked OverResultVariant : "class C:\n\tfunc m() -> Variant: return 1\nclass D extends C:\n\tfunc m() -> int: return 5\nstatic func f():\n\tvar c: C = D.new()\n\tvar v: Variant = c.m()\n\treturn v\n" => "5"
/-- Of the 2,025 pairs, those that compile: where the types have one form, and where the narrower one is an enum or a typed array
(`OverEnumNarrow`, `OverArrayNarrow` run two of these). What arrives is asked in `OverParamVariant`, `OverEnum` and `OverArray`. -/
asked OverPairs : (p ∈ triedPairs) (.stands p.1 p.2) => if p.1.same p.2 || p.1.unproved p.2 then "compiles" else "refused"
  saying if p.1.same p.2 || p.1.unproved p.2 then "" else "9: Parse Error: The function signature doesn't match the parent. | 10: Parse Error: The function signature doesn't match the parent."
/-- The value goes through as it is: the number of an enum, and an array with its type. -/
asked OverEnum : "enum E { A, B }\nclass C:\n\tfunc m(x: E) -> int: return 0\nclass D extends C:\n\tfunc m(x: int) -> E:\n\t\treturn E.B if x == 1 else E.A\nstatic func f():\n\tvar c: C = D.new()\n\treturn [c.m(E.B), c.m(E.A)]\n" => "[1, 0]"
asked OverArray : "class C:\n\tfunc m(xs: Array[int]) -> Array: return []\nclass D extends C:\n\tfunc m(xs: Array) -> Array[int]:\n\t\txs.append(3)\n\t\treturn xs\nstatic func f():\n\tvar c: C = D.new()\n\tvar xs: Array[int] = [1, 2]\n\tvar ys := c.m(xs)\n\treturn [xs, is_same(xs, ys), ys.get_typed_builtin() == TYPE_INT]\n" => "[[1, 2, 3], true, true]"
/-- A wider parameter and a narrower result in one method. -/
asked OverBoth : "class C:\n\tfunc m(xs: Dictionary[String, int]) -> Dictionary: return xs\nclass D extends C:\n\tfunc m(xs: Dictionary) -> Dictionary[String, int]: return xs\nstatic func f():\n\tvar c: C = D.new()\n\tvar d: Dictionary[String, int] = {\"a\": 2}\n\treturn is_same(c.m(d), d)\n" => "true"
/-- The setter is called like any function with the value that is written. -/
asked OverSetter : "class C:\n\tvar got: Array = []\n\tvar x: int:\n\t\tset = s\n\tfunc s(v: Variant): got.append(v)\nstatic func f():\n\tvar c := C.new()\n\tc.x = 4\n\treturn c.got\n" => "[4]"
asked SetterConverts : "class C:\n\tvar got: Array = []\n\tvar x: int:\n\t\tset = s\n\tfunc s(v: float): got.append(v)\nstatic func f():\n\tvar c := C.new()\n\tc.x = 4\n\treturn c.got\n" => "[4.0]"
/-- And it may take less than the property, which shows when something else is written. -/
asked SetterNarrow : "class C:\n\tvar got: Array = []\n\tvar x: Node:\n\t\tset = s\n\tfunc s(v: Node2D): got.append(v)\nstatic func write(c: C, n: Node): c.x = n\nstatic func f():\n\tvar c := C.new()\n\tvar n := Control.new()\n\twrite(c, n)\n\tn.free()\n\treturn c.got.size()\n" => "0" saying "6: Invalid assignment of property or key 'x' with value of type 'Control' on a base object of type 'RefCounted (C)'."
asked SetterWide : "class C:\n\tvar x: Node2D:\n\t\tset = s\n\tfunc s(v: Node): pass\n" => "refused" saying "2: Parse Error: Function with argument type \"Node\" cannot be used as setter for a property of type \"Node2D\"."
asked SetterMore : "class C:\n\tvar x: int:\n\t\tset = s\n\tfunc s(v: int, n: int = 1): pass\n" => "refused" saying "2: Parse Error: Function \"s\" cannot be used as setter because of its signature."
asked SetterRest : "class C:\n\tvar x: int:\n\t\tset = s\n\tvar out := []\n\tfunc s(a: int, ...args: Array): out.append([a, args])\nstatic func f():\n\tvar c := C.new()\n\tc.x = 3\n\treturn c.out\n" => "[[3, []]]"
/-- The value of an `int` getter goes through as it is, though the property is a `float`. -/
asked GetterConverts : "class C:\n\tvar x: float:\n\t\tget = g\n\tfunc g() -> int: return 4\nstatic func f(): return typeof(C.new().x) == TYPE_INT\n" => "true"
asked GetterNarrow : "class C:\n\tvar x: Node2D:\n\t\tget = g\n\tfunc g() -> Node: return null\n" => "refused" saying "2: Parse Error: Function with return type \"Node\" cannot be used as getter for a property of type \"Node2D\"."
asked GetterRest : "class C:\n\tvar x: int:\n\t\tget = g\n\tfunc g(...r: Array) -> int: return r.size()\nstatic func f(): return C.new().x\n" => "0"
asked OverHook : "class D extends Node:\n\tfunc _input(event: Variant): pass\n" => "compiles"
/-- A default value is that of the method that runs, whichever way it is called. -/
asked OverOwnDefault : "class C:\n\tfunc m(x: int = 1): return x\nclass D extends C:\n\tfunc m(x: int = 2): return x\nstatic func f():\n\tvar c: C = D.new()\n\tvar v: Variant = c\n\treturn [c.m(), v.m(), c.call(\"m\"), c.m.call()]\n" => "[2, 2, 2, 2]"
/-- Where `...xs` takes the place of a parameter with a default value, there is none. -/
asked OverRestDefault : "class C:\n\tfunc m(x: int = 2): return x\nclass D extends C:\n\tfunc m(...xs: Array): return xs\nstatic func f():\n\tvar c: C = D.new()\n\treturn [c.m(), c.m(7)]\n" => "[[], [7]]"
asked OverMoreOptional : (over "func m(x: int): pass" "func m(x: int, y: int = 0): pass") => "compiles"
asked OverMoreRequired : (over "func m(x: int): pass" "func m(x: int, y: int): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m(int) -> Variant\"."
asked OverLessOptional : (over "func m(x: int = 0): pass" "func m(x: int): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m(int = <default>) -> Variant\"."
asked OverMoreRest : (over "func m(x: int): pass" "func m(x: int, ...rest: Array): pass") => "compiles"
/-- GDScript does not hold the fixed parameters of the override against the `...args` above. -/
asked OverRestNarrow : "class C:\n\tfunc m(...args: Array): return args\nclass D extends C:\n\tfunc m(x: int = 2, ...args: Array): return x\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(\"A\")\n" => "fails" saying "7: Invalid type in function 'm' in base 'RefCounted (D)'. Cannot convert argument 1 from String to int."
/-- And neither against a parameter without a type. -/
asked OverUntypedNarrow : "class C:\n\tfunc m(x): return x\nclass D extends C:\n\tfunc m(x: int): return x\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(\"abc\")\n" => "fails" saying "7: Invalid type in function 'm' in base 'RefCounted (D)'. Cannot convert argument 1 from String to int."
/-- What `OverPairs` lets through below an `int` and below an `Array`, called with a value that does not fit. -/
asked OverEnumNarrow : "enum E { A, B }\nclass C:\n\tfunc m(x: int): return x\nclass D extends C:\n\tfunc m(x: E): return x\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(3)\n" => "3"
asked OverArrayNarrow : "class C:\n\tfunc m(xs: Array): return xs\nclass D extends C:\n\tfunc m(xs: Array[int]): return xs\nstatic func f():\n\tvar c: C = D.new()\n\tvar bare: Array = [1]\n\treturn c.m(bare)\n" => "fails" saying "8: Invalid type in function 'm' in base 'RefCounted (D)'. The array of argument 1 (Array) does not have the same element type as the expected typed array argument."
asked OverDictNarrow : "class C:\n\tfunc m(x: Dictionary): return x\nclass D extends C:\n\tfunc m(x: Dictionary[String, int]): return x\nstatic func f():\n\tvar c: C = D.new()\n\tvar d: Dictionary = {\"a\": 1}\n\treturn c.m(d)\n" => "fails" saying "8: Invalid type in function 'm' in base 'RefCounted (D)'. The dictionary of argument 1 (Dictionary) does not have the same element type as the expected typed dictionary argument."
asked OverAsync : "class C:\n\tsignal done\n\tfunc m() -> float:\n\t\tawait done\n\t\treturn 0.0\nclass D extends C:\n\tfunc m() -> int:\n\t\tawait done\n\t\treturn 1\n" => "refused" saying "7: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> float\"."
asked OverAsyncSame : "class C:\n\tsignal done\n\tfunc m() -> Node:\n\t\tawait done\n\t\treturn null\nclass D extends C:\n\tfunc m() -> Node2D:\n\t\tawait done\n\t\treturn null\n" => "compiles"
/-- One of the two waits. Who calls it through the class above gets nothing, and an error. -/
asked OverOneAsync : "class C:\n\tsignal done\n\tfunc m() -> int: return 0\nclass D extends C:\n\tfunc m() -> int:\n\t\tawait done\n\t\treturn 1\nstatic func f():\n\tvar c: C = D.new()\n\tvar x: Variant = c.m()\n\treturn x\n" => "fails" saying "10: Trying to call an async function without \"await\"."
/-- Whoever does not ask for the result gets no error, and the method goes on when the signal comes. -/
asked OverAsyncDropped : "class C:\n\tfunc m() -> int: return 1\nclass D extends C:\n\tsignal go\n\tvar out := []\n\tfunc m() -> int:\n\t\tawait go\n\t\tout.append(2)\n\t\treturn 2\nstatic func f():\n\tvar d := D.new()\n\tvar c: C = d\n\tc.m()\n\td.go.emit()\n\treturn d.out\n" => "[2]"
/-- And where it does not come to wait, the result is there. -/
asked OverAsyncDone : "class C:\n\tfunc m() -> int: return 1\nclass D extends C:\n\tsignal go\n\tfunc m() -> int:\n\t\tif false: await go\n\t\treturn 2\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m()\n" => "2"
asked OverVoidByValue : (over "func m() -> void: pass" "func m() -> int: return 0") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> void\"."
asked OverValueByVoid : (over "func m() -> int: return 0" "func m() -> void: pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> int\"."
/-! ### Which method runs

The answers are what `callee` (Types/Spec/Select.lean) says of the calls in the script, each as if no class below declared the method
again (`false`): Godot does not ask for that. -/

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
asked StaticByClass : (statics ++ "static func f(): return [C.make(), D.make(), D.via()]\n") => shown [callee nobody nobody .static false (.ofClass (fixed ["C"])) 0, callee nobody nobody .static false (.ofClass (fixed ["D", "C"])) 0, callee (fixed ["C"]) nobody .static false .bare 0]
/-- Through an instance it goes by the class of the object, also behind a bare name in an instance method. -/
asked StaticByObject : (statics ++ "static func f():\n\tvar c: C = D.new()\n\treturn [c.make(), c.by_self(), c.by_name(), C.new().by_name()]\n") => shown [callee nobody (fixed ["D", "C"]) .static false .ofValue 0, callee (fixed ["C"]) (fixed ["D", "C"]) .object false .ofValue 0, callee (fixed ["C"]) (fixed ["D", "C"]) .object false .bare 0, callee (fixed ["C"]) (fixed ["C"]) .object false .bare 0]
/-- The first value of a member, and an accessor. -/
asked StaticInMembers : "class C:\n\tstatic func make(): return \"C\"\n\tvar field = make()\n\tvar prop:\n\t\tget: return make()\nclass D extends C:\n\tstatic func make(): return \"D\"\nstatic func f():\n\tvar c: C = D.new()\n\treturn [c.field, c.prop]\n" => shown [callee (fixed ["C"]) (fixed ["D", "C"]) .object false .bare 0, callee (fixed ["C"]) (fixed ["D", "C"]) .object false .bare 0]
asked StaticFitsResult : (over "static func m() -> int: return 1" "static func m() -> String: return \"\"") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> int\"."
asked StaticFitsParams : (over "static func m(x: int): pass" "static func m(): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m(int) -> Variant\"."
asked StaticVariant : "class C:\n\tstatic func m(x: int) -> Variant: return x\nclass D extends C:\n\tstatic func m(x: Variant) -> int: return 7\nstatic func f():\n\tvar c: C = D.new()\n\treturn c.m(3)\n" => "7"
/-- In a closure Godot goes by the class that it is written in, unless the closure has something else of the object in it. -/
asked StaticInClosure : (statics.replace "\tfunc by_name(" "\tvar k := 1\n\tfunc bare():\n\t\tvar g := func(): return make()\n\t\treturn g.call()\n\tfunc beside():\n\t\tvar g := func(): return [make(), k]\n\t\treturn g.call()\n\tfunc by_name(" ++ "static func f(): return [D.new().bare(), D.new().beside()]\n") => "[\"C\", [\"D\", 1]]"
/-- A static function taken from an object is that of its class. -/
asked StaticAsValue : (statics ++ "static func g(c: C) -> Callable: return c.make\nstatic func f(): return [g(D.new()).call(), g(C.new()).call()]\n") => shown [callee nobody (fixed ["D", "C"]) .static false .ofValue 0, callee nobody (fixed ["C"]) .static false .ofValue 0]
/-- It holds the object like any method of it. -/
asked StaticValueOfFreed : "class C extends Node:\n\tstatic func make(): return 1\nstatic func f():\n\tvar c := C.new()\n\tvar m: Callable = c.make\n\tvar before := m.is_valid()\n\tc.free()\n\treturn [before, m.is_valid()]\n" => "[true, false]"
asked StaticOfFreed : "class C extends Node:\n\tstatic func make(): return 1\nstatic func f():\n\tvar c := C.new()\n\tc.free()\n\treturn c.make()\n" => "fails" saying "6: Invalid call. Nonexistent function 'make' in base 'previously freed'."
/-- From an object `super` finds a static function above as well. -/
asked SuperToStatic : (statics ++ "class E extends C:\n\tstatic func make(): return \"E\"\n\tfunc up(): return super.make()\nstatic func f(): return E.new().up()\n") => ran (callee (fixed ["E", "C"]) (fixed ["E", "C"]) .object false .above 0)
asked SuperNoInstance : "class C:\n\tfunc m(): return 1\nclass D extends C:\n\tstatic func n(): return super.m()\n" => ran (callee (without "D" (classes ["C"])) nobody .static false .above 0) saying "4: Parse Error: Cannot call non-static function \"m()\" from the static function \"n()\"."
asked StaticByInstance : (over "static func m(): pass" "func m(): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> Variant\"."
asked OverByStatic : (over "func m(): pass" "static func m(): pass") => "refused" saying "6: Parse Error: The function signature doesn't match the parent. Parent signature is \"m() -> Variant\"."
asked OverField : (over "var x := 1" "var x := 2") => "refused" saying "6: Parse Error: The member \"x\" already exists in parent class C."
asked OverSignal : (over "signal s" "signal s") => "refused" saying "6: Parse Error: The member \"s\" already exists in parent class C."
asked OverNative : "class D extends Node:\n\tfunc get_name() -> StringName: return &\"\"\n" => "refused" saying "2: Parse Error: The method \"get_name()\" overrides a method from native class \"Node\". This won't be called by the engine and may not work as expected. (Warning treated as error.)"
/-- Only the call by its name, on a value of the class, goes to the engine. -/
asked OverNativeAnyway : "class D extends Node:\n\t@warning_ignore(\"native_method_override\")\n\tfunc get_name() -> StringName: return &\"Script\"\nstatic func f():\n\tvar d := D.new()\n\td.name = \"Real\"\n\tvar v: Variant = d\n\tvar c: Callable = d.get_name\n\tvar r := [d.get_name(), d.call(\"get_name\"), c.call(), v.get_name()]\n\td.free()\n\treturn r\n" => "[&\"Real\", &\"Script\", &\"Script\", &\"Script\"]"
asked OverHookMore : "class D extends Node:\n\tfunc _process(delta: float, extra: int) -> void: pass\n" => "refused" saying "2: Parse Error: The function signature doesn't match the parent. Parent signature is \"_process(float) -> void\"."
asked OverHookNarrow : "class D extends Node:\n\tfunc _process(delta: int) -> void: pass\n" => "refused" saying "2: Parse Error: The function signature doesn't match the parent. Parent signature is \"_process(float) -> void\"."
asked OverHookResult : "class D extends Node:\n\tfunc _get_configuration_warnings() -> int: return 0\n" => "refused" saying "2: Parse Error: The function signature doesn't match the parent. Parent signature is \"_get_configuration_warnings() -> PackedStringArray\"."
/-- The result has another type than the engine declares, which it takes. It says so once in a run. -/
asked OverHookLoose : "class A:\n\tfunc _get_property_list() -> Array: return [{\"name\": \"foo\", \"type\": TYPE_INT}]\nstatic func f(): return A.new().get_property_list().any(func(p): return p[\"name\"] == \"foo\")\n" => "true" saying "3: \"_get_property_list()\" should return \"Array[Dictionary]\", not \"Array\". The old behavior is supported for compatibility and may be removed in the future. This message is printed once and will not be repeated for similar errors."
asked OverHookAwaits : "class D extends Node:\n\tfunc _ready() -> void: await tree_exiting\n" => "compiles"

/-! ## `super` -/

asked SuperBySource : "class C:\n\tfunc m() -> String: return \"C\"\nclass D extends C:\n\tfunc m() -> String: return \"D\" + super.m()\n\tfunc n() -> String: return super.m()\nclass E extends D:\n\tfunc m() -> String: return \"E\" + super()\nstatic func f(): return [E.new().m(), E.new().n()]\n" => shown [do return "E" ++ (← callee (classes ["E", "D", "C"]) (classes ["E", "D", "C"]) .object false .above 0) ++ (← callee (classes ["D", "C"]) (classes ["E", "D", "C"]) .object false .above 0), callee (classes ["D", "C"]) (classes ["E", "D", "C"]) .object false .above 0]
asked SuperStaysVirtual : "class C:\n\tfunc m() -> String: return name()\n\tfunc name() -> String: return \"C\"\nclass D extends C:\n\tfunc m() -> String: return super.m()\n\tfunc name() -> String: return \"D\"\nstatic func f(): return D.new().m()\n" => ran (callee (classes ["C"]) (classes ["D", "C"]) .object false .bare 0)
asked SuperNoValue : "class C:\n\tfunc m(): pass\nclass D extends C:\n\tfunc m():\n\t\tvar s = super.m\n\t\treturn s\n" => "refused" saying "5: Parse Error: Expected \"(\" after function name."
asked SuperNoField : "class C:\n\tvar x := 1\nclass D extends C:\n\tfunc m(): return super.x\n" => "refused" saying "4: Parse Error: Expected \"(\" after function name."
asked SuperInLambda : "class C:\n\tfunc m(): return \"C\"\nclass D extends C:\n\tfunc m(): return (func(): return super.m()).call()\nstatic func f(): return D.new().m()\n" => ran (callee (classes ["D", "C"]) (classes ["D", "C"]) .object false .above 0)
asked SuperShortInLambda : "class C:\n\tfunc m(): return \"C\"\nclass D extends C:\n\tfunc m(): return (func(): return super()).call()\n" => "refused" saying "4: Parse Error: Cannot use `super()` inside a lambda. | 4: Parse Error: Function \"<anonymous>()\" not found in base C."
/-- The first value of a member and of a static one, and an accessor. -/
asked SuperInMembers : "class C:\n\tfunc m(): return \"C\"\n\tstatic func s(): return \"C\"\nclass D extends C:\n\tvar x = super.m()\n\tstatic var y = super.s()\n\tvar z:\n\t\tget: return super.m()\n\tfunc m(): return \"D\"\n\tstatic func s(): return \"D\"\nstatic func f():\n\tvar d := D.new()\n\treturn [d.x, D.y, d.z]\n" => shown [callee (classes ["D", "C"]) (classes ["D", "C"]) .object false .above 0, callee (fixed ["D", "C"]) nobody .static false .above 0, callee (classes ["D", "C"]) (classes ["D", "C"]) .object false .above 0]
/-- The default value of a parameter is a part of its function, so `super()` stands for that one too. -/
asked SuperInDefaults : "class C:\n\tfunc m(): return \"C\"\n\tstatic func s(): return \"C\"\nclass D extends C:\n\tfunc m(k = super()): return k\n\tfunc g(k = super.m()): return k\n\tstatic func s(k = super.s()): return k\nstatic func f(): return [D.new().m(), D.new().g(), D.s()]\n" => shown [callee (classes ["D", "C"]) (classes ["D", "C"]) .object false .above 0, callee (classes ["D", "C"]) (classes ["D", "C"]) .object false .above 0, callee (fixed ["D", "C"]) nobody .static false .above 0]
/-- Outside of a function there is no name to go by. -/
asked SuperShortInMember : "class C:\n\tfunc m(): return \"C\"\nclass D extends C:\n\tvar x = super()\n" => "refused" saying "4: Parse Error: Cannot use implicit \"super\" call outside of a function."
asked SuperInStaticMember : "class C:\n\tfunc m(): return \"C\"\nclass D extends C:\n\tstatic var y = super.m()\n" => ran (callee (classes ["D", "C"]) nobody .once false .above 0) saying "4: Parse Error: Cannot call non-static function \"m()\" from a static variable initializer."
asked SuperInStatic : (statics ++ "class E extends D:\n\tstatic func make(): return \"E\" + super()\nstatic func f(): return [D.above(), E.above(), E.make()]\n") => shown [callee (fixed ["D", "C"]) nobody .static false .above 0, callee (fixed ["D", "C"]) nobody .static false .above 0, (callee (fixed ["E", "D", "C"]) nobody .static false .above 0).map ("E" ++ ·)]
/-- `super._init` runs the one above the class that it is written in. -/
asked SuperInit : "class C:\n\tvar n := 0\n\tfunc _init(k: int = 5): n += k\nclass D extends C:\n\tfunc _init(): super(2)\n\tfunc again():\n\t\tsuper._init(10)\n\t\treturn n\nclass E extends D:\n\tfunc _init(): n = 100\nstatic func f(): return [D.new().again(), E.new().again()]\n" => "[12, 110]"
/-- Where no class above has written one there is nothing to call. -/
asked SuperInitNone : "class C: pass\nclass D extends C:\n\tfunc again(): super._init()\n" => "refused" saying "3: Parse Error: Cannot call the parent class' virtual function \"_init()\" because it hasn't been defined."
/-- A bare `_init` runs that of the object's own class, whose parameters nothing holds to those of the class at hand. -/
asked OwnInit : "class C:\n\tvar n := 0\n\tfunc _init(): n += 1\n\tfunc again():\n\t\t_init()\n\t\treturn n\nclass D extends C:\n\tfunc _init(k: int = 7): n += k\nstatic func f(): return [C.new().again(), D.new().again()]\n" => "[2, 14]"
asked OwnInitArguments : "class C:\n\tfunc _init(): pass\n\tfunc again():\n\t\t_init()\n\t\treturn \"ran\"\nclass D extends C:\n\tfunc _init(k: int): pass\nstatic func f(): return D.new(1).again()\n" => "fails" saying "4: Invalid call to function '_init' in base 'RefCounted (D)'. Expected 1 argument(s)."
asked SuperHook : "class D extends Node:\n\tfunc _ready(): super._ready()\n" => ran (callee (classes ["D"] ++ classes ["Node"] { body := false }) (classes ["D"]) .object false .above 0) saying "2: Parse Error: Cannot call the parent class' virtual function \"_ready()\" because it hasn't been defined."
asked SuperAbstract : "@abstract class C:\n\t@abstract func m()\nclass D extends C:\n\tfunc m(): super.m()\n" => ran (callee (classes ["D"] ++ classes ["C"] { body := false }) (classes ["D"]) .object false .above 0) saying "4: Parse Error: Cannot call the parent class' abstract function \"m()\" because it hasn't been defined."

end Basis.Godot
