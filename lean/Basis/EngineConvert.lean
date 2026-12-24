import Basis.Form

/- What Godot answers about assignment, construction, `is` and `as` (03 §3.1). -/

namespace Basis.Godot

def noValue (use : String) : String := "static func g() -> void: pass\nstatic func h():\n\t" ++ use ++ "\n"
asked NothingToVariable : (noValue "var b: Variant = g()") => "refused" saying "3: Parse Error: Cannot get return value of call to \"g()\" because it returns \"void\"."
/-- The function around it says nothing of its result. -/
asked NothingToReturn : "static func g() -> void: pass\nstatic func h(): return g()\n" => "refused" saying "2: Parse Error: Cannot get return value of call to \"g()\" because it returns \"void\"."
asked NothingToValue : "static func g() -> void: pass\nstatic func h() -> int: return g()\n" => "refused" saying "2: Parse Error: Cannot get return value of call to \"g()\" because it returns \"void\". | 2: Parse Error: Cannot return value of type \"null\" because the function return type is \"int\"."
/-- A function without a result may end with a call of another. -/
asked NothingFromNothing : "static func g(xs: Array) -> void: xs.append(7)\nstatic func h(xs: Array) -> void: return g(xs)\nstatic func f():\n\tvar xs := []\n\th(xs)\n\treturn xs\n" => "[7]"
/-- Also where the class above says that it has none. -/
asked NothingFromInherited : "class C:\n\tfunc m() -> void: pass\nclass D extends C:\n\tfunc g() -> void: pass\n\tfunc m(): return g()\n" => "compiles"
/-- And in a closure. A type of a function that would say so for it does not exist. -/
asked NothingFromLambda : "static func g(xs: Array) -> void: xs.append(7)\nstatic func f():\n\tvar xs := []\n\tvar h := func() -> void: return g(xs)\n\th.call()\n\treturn xs\n" => "[7]"
/-- But not with one that it waits for. -/
asked NothingFromAwait : "static func wait() -> void: await Engine.get_main_loop().process_frame\nstatic func use() -> void: return await wait()\n" => "refused" saying "2: Parse Error: A void function cannot return a value."
asked NothingToArgument : (noValue "print(g())") => "refused" saying "3: Parse Error: Cannot get return value of call to \"g()\" because it returns \"void\"."
asked NothingToItem : (noValue "return [g()]") => "refused" saying "3: Parse Error: Cannot get return value of call to \"g()\" because it returns \"void\"."
asked NothingAlone : (noValue "g()") => "compiles"
/-- To wait for a signal without parameters, or for a function without a result, gives `null`. -/
asked AwaitNothing : "class A:\n\tsignal done\n\tvar out := []\n\tfunc wait() -> void: await done\n\tfunc first():\n\t\tvar v: Variant = await done\n\t\tout.append(v)\n\tfunc second():\n\t\tvar v: Variant = await wait()\n\t\tout.append(v)\nstatic func f():\n\tvar a := A.new()\n\ta.first()\n\ta.second()\n\ta.done.emit()\n\treturn a.out\n" => "[<null>, <null>]"
/-- And for one with several, an array that one can write into. -/
asked AwaitMany : "class A:\n\tsignal pair(x: int, y: String)\n\tvar out := []\n\tfunc wait():\n\t\tvar got: Variant = await pair\n\t\tgot[0] = 9\n\t\tout.append(got)\nstatic func f():\n\tvar a := A.new()\n\ta.wait()\n\ta.pair.emit(7, \"b\")\n\treturn a.out\n" => "[[9, \"b\"]]"
/-- What was emitted counts, and not what the signal declares. -/
asked AwaitByEmitted : "class A:\n\tsignal none\n\tsignal two(a, b)\n\tvar out := []\n\tfunc first():\n\t\tvar v: Variant = await none\n\t\tout.append(v)\n\tfunc second():\n\t\tvar v: Variant = await two\n\t\tout.append(v)\nstatic func f():\n\tvar a := A.new()\n\ta.first()\n\ta.second()\n\ta.emit_signal(\"none\", 1, 2)\n\ta.emit_signal(\"two\")\n\treturn a.out\n" => "[[1, 2], <null>]"

/-! ## Numbers, enums and texts -/

asked RoundsToEven : "static func f():\n\tvar x: float = 9007199254740993\n\tvar y: float = 9007199254740995\n\tvar z: float = -9007199254740993\n\tvar v: Vector4 = Vector4i(16777217, 16777219, -16777217, -16777219)\n\tvar r: Rect2 = Rect2i(16777217, 0, 1, 1)\n\treturn [x == 9007199254740992.0, y == 9007199254740996.0, z == -9007199254740992.0, v.x == 16777216, v.y == 16777220, v.z == -16777216, r.position.x == 16777216]\n" => "[true, true, true, true, true, true, true]"
asked EnumToNumber : "enum E { A, B = 5 }\nstatic func f():\n\tvar n: int = E.B\n\tvar x: float = E.B\n\treturn [n, x]\n" => "[5, 5.0]"
/-- GDScript takes a number for a case, also one that no case has. -/
asked NumberToEnum : "enum E { A, B = 5 }\nstatic func g(n: int) -> E: return n\nstatic func f(): return g(3)\n" => "3"
asked TextToText : "static func f():\n\tvar n := StringName(\"a\")\n\tvar s: String = n\n\tvar m: StringName = s\n\tvar p: NodePath = \"a/b\"\n\tvar t: String = p\n\treturn [s, m, t]\n" => "[\"a\", &\"a\", \"a/b\"]"
/-- A path that no text gives, read from its bytes: one name with a slash in it. As a text it is that of a path of two names. -/
asked PathOfBytes : "static func f():\n\tvar bytes := var_to_bytes(NodePath(\"a_b\"))\n\tbytes[21] = 47\n\tvar x: NodePath = bytes_to_var(bytes)\n\tvar y: NodePath = \"a/b\"\n\tvar p: String = x\n\tvar q: String = y\n\tvar back: NodePath = p\n\treturn [x.get_name_count(), y.get_name_count(), x == y, p == q, back == x, back == y]\n" => "[1, 2, false, true, false, true]"
/-- The host can hand over such a path, and seldom has one: a node cannot have a name that would need it. -/
asked NodeNames : "static func f():\n\tvar out := []\n\tfor t in [\"a/b\", \"a:b\"]:\n\t\tvar n := Node.new()\n\t\tn.name = t\n\t\tout.append(n.name)\n\t\tn.free()\n\treturn out\n" => "[&\"a_b\", &\"a_b\"]"
asked BoolToNumber : "static func f():\n\tvar n: int = true\n\tvar m: int = false\n\tvar x: float = true\n\treturn [n, m, x]\n" => "[1, 0, 1.0]"
asked TransformWiden : "static func f():\n\tvar a: Transform3D = Basis.from_scale(Vector3(2, 3, 4))\n\tvar b: Transform3D = Transform2D(Vector2(1, 2), Vector2(3, 4), Vector2(5, 6))\n\tvar c: Projection = Transform3D(Basis.IDENTITY, Vector3(5, 6, 7))\n\treturn [a.origin, a.basis.get_scale(), b.origin, b.basis.x, b.basis.z, c.w]\n" => "[(0.0, 0.0, 0.0), (2.0, 3.0, 4.0), (5.0, 6.0, 0.0), (1.0, 2.0, 0.0), (0.0, 0.0, 1.0), (5.0, 6.0, 7.0, 1.0)]"
asked NullToTyped : "static func g() -> int: return null\n" => "refused" saying "1: Parse Error: Cannot return a value of type \"null\" as \"int\". | 1: Parse Error: Cannot return value of type \"null\" because the function return type is \"int\"."
asked NullInBare : "static func f():\n\tvar bare: Array = [1, null]\n\treturn bare\n" => "[1, <null>]"
asked NullToObject : "static func g() -> Node: return null\nstatic func h() -> Variant: return null\n" => "compiles"
/-- `null` has no kind, whatever the variable is written with. -/
asked NullKinds : "static func f():\n\tvar v: Variant = null\n\tvar n: Node = null\n\treturn [typeof(v) == TYPE_NIL, typeof(n) == TYPE_NIL]\n" => "[true, true]"
/-- An object that is not there and that the engine gives equals `null`, and its kind is that of an object. -/
asked EmptyObjectKind : "static func f():\n\tvar s := Sprite2D.new()\n\tvar v: Variant = s.get(\"texture\")\n\ts.free()\n\treturn [typeof(v) == TYPE_OBJECT, v == null, v is Object, is_instance_of(v, TYPE_OBJECT)]\n" => "[true, true, false, true]"
asked ArrayToBare : "static func g(xs: Array[int]) -> Array: return xs\nstatic func h(d: Dictionary[String, int]) -> Dictionary: return d\n" => "compiles"
/-- A function and a signal go to the bare types, and can be called and compared there. -/
asked FunctionToBare : "class A:\n\tsignal s\nstatic func twice(a: int) -> int: return a * 2\nstatic func f():\n\tvar c: Callable = twice\n\tvar a := A.new()\n\tvar s: Signal = a.s\n\treturn [c.call(3), s == a.s]\n" => "[6, true]"
asked IntToArray : "static func g(n: int) -> Array: return n\n" => "refused" saying "1: Parse Error: Cannot return value of type \"int\" because the function return type is \"Array\"."

/-! ## `T(e)` -/

/-- A text is read as `to_int()` reads it: all digits up to a point, and 0 without one. -/
asked IntOf : "static func f(): return [int(1.9), int(-1.9), int(\"abc\"), int(\"1e3\"), int(\"12.34x5\"), int(true), float(\"1e3\"), float(\"abc\"), float(\"2x3\")]\n" => "[1, -1, 0, 13, 12, 1, 1000.0, 0.0, 2.0]"
/-- C++ does not say what these are, and neither does the documentation of 4.8. This is what an x86-64 processor gives. -/
asked NumberOfBool : "static func f(): return [int(true), int(false), float(true), float(false)]\n" => "[1, 0, 1.0, 0.0]"
asked IntOfNone : "static func f():\n\tvar big := 1e30\n\tvar none := NAN\n\tvar ever := INF\n\treturn [int(big), int(none), int(ever)]\n" => "[-9223372036854775808, -9223372036854775808, -9223372036854775808]"
asked PackedInVariant : "static func f():\n\tvar p := PackedInt32Array([1])\n\tvar v: Variant = p\n\tv.append(2)\n\treturn [typeof(v) == TYPE_PACKED_INT32_ARRAY, p.size()]\n" => "[true, 2]"
asked ClassNotCalled : "static func g(n: Object): return Node(n)\n" => "refused" saying "1: Parse Error: Function \"Node()\" not found in base self."
asked EnumNotCalled : "enum E { A }\nstatic func f(): return E(0)\n" => "refused" saying "2: Parse Error: Member \"E\" is not a function. | 2: Parse Error: Name \"E\" called as a function but is a"
asked IntOfVariant : "static func f():\n\tvar v: Variant = 3.0\n\tvar w: Variant = \"12\"\n\treturn [int(v), int(w)]\n" => "[3, 12]"
asked IntOfNull : "static func f():\n\tvar v: Variant = null\n\treturn int(v)\n" => "fails" saying "3: Invalid call. Nonexistent 'int' constructor."
asked IntOfVector : "static func f():\n\tvar v: Variant = Vector2(1, 2)\n\treturn int(v)\n" => "fails" saying "3: Invalid call. Nonexistent 'int' constructor."
/-- A new array with the same items in the same order. -/
asked ArrayOfPacked : "static func f():\n\tvar p := PackedStringArray([\"z\", \"a\", \"z\"])\n\tvar a := Array(p)\n\ta[0] = \"t\"\n\tp[1] = \"k\"\n\treturn [p, a]\n" => "[[\"z\", \"k\", \"z\"], [\"t\", \"a\", \"z\"]]"
asked PackedOfArray : "static func f():\n\tvar xs: Array = [\"z\", \"a\", \"z\"]\n\tvar p := PackedStringArray(xs)\n\tp[1] = \"k\"\n\treturn [xs, p]\n" => "[[\"z\", \"a\", \"z\"], [\"z\", \"k\", \"z\"]]"
asked VariantNotCalled : "static func g(p: PackedInt32Array): return Variant(p)\n" => "refused" saying "1: Parse Error: Function \"Variant()\" not found in base self."
asked ArrayOfVariant : "static func f():\n\tvar v: Variant = [1]\n\tvar a := Array(v)\n\ta.append(2)\n\treturn v\n" => "[1, 2]"
asked ArrayOfVariantPacked : "static func f():\n\tvar v: Variant = PackedInt32Array([1])\n\tvar a := Array(v)\n\ta.append(2)\n\treturn [v.size(), a.size()]\n" => "[1, 2]"
asked ArrayOfArray : "static func f():\n\tvar a: Array = [1]\n\tvar b := Array(a)\n\tb.append(2)\n\treturn a\n" => "[1, 2]"

/-! ## `is` and `as` -/

asked IsSure : "static func f():\n\tvar x := 1\n\treturn x is int\n" => "true"
/-- Of a freed object it is not sure, though the type says it. -/
asked SureOfFreed : "static func f():\n\tvar n := Node2D.new()\n\tn.free()\n\treturn n is Node\n" => "fails" saying "4: Left operand of 'is' is a previously freed instance."
asked AsOfFreed : "static func f():\n\tvar n := Node2D.new()\n\tn.free()\n\treturn n as Node\n" => "fails" saying "4: Trying to cast a freed object."
/-- And neither of one that has lost its script. -/
asked SureUntilUnscripted : "class A: pass\nstatic func f():\n\tvar a: A = A.new()\n\tvar o: Object = a\n\to.set_script(null)\n\treturn [a is A, is_instance_valid(a)]\n" => "[false, true]"
asked IsNullFalse : "static func f():\n\tvar n: Node2D = null\n\treturn [n is Node2D, n is Node]\n" => "[false, false]"
asked IsNeverValue : "static func g(x: int): return x is String\n" => "refused" saying "1: Parse Error: Expression is of type \"int\" so it can't be of type \"String\"."
asked IsNeverNumber : "static func g(x: int): return x is float\n" => "refused" saying "1: Parse Error: Expression is of type \"int\" so it can't be of type \"float\"."
asked IsNeverClass : "static func g(n: Node2D): return n is Control\n" => "refused" saying "1: Parse Error: Expression is of type \"Node2D\" so it can't be of type \"Control\"."
asked AsNeverClass : "static func g(n: Node2D): return n as Control\n" => "refused" saying "1: Parse Error: Invalid cast. Cannot convert from \"Node2D\" to \"Control\"."
asked NumberAsEnum : "enum E { A, B = 5 }\nstatic func g(n: int) -> E: return n as E\nstatic func f(): return g(3)\n" => "3"
/-- And it makes an array of a packed one. -/
asked AsCopies : "static func f():\n\tvar p := PackedInt32Array([1])\n\tvar a: Variant = p as Array\n\ta.append(2)\n\treturn [typeof(a) == TYPE_ARRAY, p.size()]\n" => "[true, 1]"
/-- `as` converts a number in GDScript. -/
asked AsConverts : "static func f(): return [1.9 as int, 1 as float]\n" => "[1, 1.0]"
asked TextAs : "static func f():\n\tvar s := \"a\"\n\tvar p := ^\"a/b\"\n\treturn [s as StringName, s as NodePath, p as String, &\"a\" as String]\n" => "[&\"a\", ^\"a\", \"a/b\", \"a\"]"
/-- What goes one way by itself here goes back by itself too, and loses what does not fit. -/
asked BackTaken : "static func f():\n\tvar b: bool = 2\n\tvar c: bool = 0.5\n\tvar t: Transform2D = Transform3D(Basis(), Vector3(1, 2, 3))\n\tvar u: Transform3D = Projection()\n\treturn [b, c, t.origin, u == Transform3D()]\n" => "[true, true, (1.0, 2.0), true]"
asked IsByClass : "static func f():\n\tvar n := Node2D.new()\n\tvar o: Node = n\n\tvar r := [o is Node2D, o is Sprite2D, (o as Sprite2D) == null, (o as Node2D) == n]\n\tn.free()\n\treturn r\n" => "[true, false, true, true]"
asked IsByKind : "static func f():\n\tvar v: Variant = 1\n\treturn [v is float, v is int]\n" => "[false, true]"
asked IsNot : "static func f():\n\tvar v: Variant = 1\n\treturn [v is not int, v is not float]\n" => "[false, true]"
/-- `as` converts what is in a `Variant` too: 1 is no `float`, and yet `v as float` is 1.0. The migration has to write `float(v)`. -/
asked AsInVariant : "static func f():\n\tvar v: Variant = 1\n\tvar w: Variant = 1.9\n\treturn [v is float, v as float, w as int]\n" => "[false, 1.0, 1]"
/-- What is no object at all ends the function, and does not give `null` as an object of another class does. -/
asked AsOnOther : "static func f():\n\tvar v: Variant = 1\n\treturn v as RefCounted\n" => "fails" saying "3: Invalid cast: can't convert a non-object value to an object type."
/-- An array comes back as it is, whatever type it has and whatever is in it. Only `is` looks at the type. -/
asked AsLeavesLabel : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar v: Variant = [\"x\"]\n\tvar d: Variant = {\"x\": \"y\"}\n\treturn [is_same(ints, ints as Array[float]), v is Array[int], is_same(v, v as Array[int]), is_same(d, d as Dictionary[String, int])]\n" => "[true, false, true, true]"
/-- What `as` gives is what was there: a number that no case has, an array of numbers for one of cases, and a dictionary with other values. -/
asked AsLetsBy : "enum E { A = 1 }\nstatic func f():\n\tvar v: Variant = 7\n\tvar xs: Variant = [7] as Array[int]\n\tvar d: Dictionary = {\"a\": \"x\"}\n\tvar ints: Array[int] = [1]\n\treturn [v as E, xs as Array[E], xs is Array[E], d as Dictionary[Variant, int], is_same(ints, ints as Array)]\n" => "[7, [7], true, { \"a\": \"x\" }, true]"
asked IsOnFreed : "static func f():\n\tvar n: Variant = Node2D.new()\n\tn.free()\n\treturn n is Node\n" => "fails" saying "4: Left operand of 'is' is a previously freed instance."
asked IsInstanceOf : "static func f(): return [is_instance_of(1, TYPE_INT), is_instance_of(null, TYPE_OBJECT)]\n" => "[true, false]"
/-- The name of one of the engine's own types is no value, and `TYPE_INT` stands for it. -/
asked InstanceOfName : "static func g(v: Variant): return is_instance_of(v, int)\n" => "refused" saying "1: Parse Error: Builtin type cannot be used as a name on its own. | 1: Parse Error: Identifier \"int\" not declared in the current scope."
/-- And what `is` refuses it answers. -/
asked InstanceOfNever : "static func f():\n\tvar n := Node2D.new()\n\tvar r := is_instance_of(n, Control)\n\tn.free()\n\treturn r\n" => "false"
asked InstanceOfScript : "class A: pass\nclass B extends A: pass\nstatic func f():\n\tvar s: Script = A\n\tvar t: Script = B\n\treturn [is_instance_of(A.new(), s), is_instance_of(A.new(), t), is_instance_of(B.new(), s)]\n" => "[true, false, true]"
asked InstanceOfScriptFreed : "class A extends Node: pass\nstatic func f():\n\tvar n := A.new()\n\tvar s: Script = A\n\tn.free()\n\treturn is_instance_of(n, s)\n" => "fails" saying "6: Error calling GDScript utility function \"is_instance_of()\": Value argument is a previously freed instance."
asked KindOfFreed : "static func f():\n\tvar n: Node = Node2D.new()\n\tn.free()\n\treturn [is_instance_of(n, TYPE_OBJECT), is_instance_valid(n)]\n" => "[true, false]"
/-- `is` with a type of the engine's own says no. -/
asked KindOnFreed : "static func f():\n\tvar n := Node.new()\n\tvar v: Variant = n\n\tn.free()\n\treturn [v is int, v is Array, v is Callable]\n" => "[false, false, false]"
/-- A script on a node of a class below the one that it extends: GDScript does not test for that class. -/
asked ScriptOnDerived : "class Mine extends Control: pass\nstatic func g(m: Mine): return m is Button\n" => "refused" saying "2: Parse Error: Expression is of type \"Mine\" so it can't be of type \"Button\"."
asked AsOnDerived : "class Mine extends Control: pass\nstatic func g(m: Mine): return m as Button\n" => "refused" saying "2: Parse Error: Invalid cast. Cannot convert from \"Mine\" to \"Button\"."
/-- The other way round it is refused as well, where the script has a member of its own under a name of `Button`. -/
asked AsOnDerivedUp : "class Mine extends Control:\n\tconst MODE = 1\n\tvar text: int\nstatic func g(b: Button): return b as Mine\n" => "refused" saying "4: Parse Error: Invalid cast. Cannot convert from \"Button\" to \"Mine\"."
asked ScriptOnDerivedIs : "class Mine extends Control: pass\nstatic func f():\n\tvar b := Button.new()\n\tb.set_script(Mine)\n\tvar v: Variant = b\n\tvar r := [v is Mine, v is Button]\n\tb.free()\n\treturn r\n" => "[true, true]"
/-- Both have a `text`. By its name GDScript finds that of the script, also behind a variable of type `Button`. -/
asked MemberOfScript : "class Mine extends Control:\n\tvar text: int = 7\nstatic func f():\n\tvar b := Button.new()\n\tb.text = \"native\"\n\tb.set_script(Mine)\n\tvar v: Variant = b\n\tvar m: Mine = v\n\tvar r := [m.text, b.text, b.get_text()]\n\tb.free()\n\treturn r\n" => "[7, 7, \"native\"]"
/-- The object has another script since. GDScript goes by the one that it has now. -/
asked BoundAgain : "class A: pass\nclass B extends A: pass\nstatic func f():\n\tvar a: A = A.new()\n\tvar o: Object = a\n\tvar before := a is B\n\to.set_script(B)\n\treturn [before, a is B]\n" => "[false, true]"

/-! ## Labels of containers -/

asked LabelNeeded : "static func f():\n\tvar v: Variant = [1, 2]\n\treturn [v is Array, v is Array[int]]\n" => "[true, false]"
asked LabelShows : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar v: Variant = ints\n\treturn [v is Array[int], v is Array[float]]\n" => "[true, false]"
/-- GDScript takes `Array[Variant]` for `Array`, whatever the label. -/
asked LabelVariant : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar v: Variant = ints\n\treturn v is Array[Variant]\n" => "true"
asked LabelExact : "static func f():\n\tvar ns: Array[Node2D] = []\n\tvar v: Variant = ns\n\treturn [v is Array[Node], v is Array[Node2D]]\n" => "[false, true]"
asked LabelStays : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar bare: Array = ints\n\tvar d: Dictionary[String, int] = {\"a\": 1}\n\tvar any: Dictionary = d\n\tvar v: Variant = ints\n\treturn [bare is Array[int], any is Dictionary[String, int], is_same(d, any), v is Array[int]]\n" => "[true, true, true, true]"
/-- Two arrays with other items in them are both an `Array` to the one that holds them. -/
asked LabelOneLevel : "static func f():\n\tvar ints: Array[int] = [2]\n\tvar texts: Array[String] = [\"n\"]\n\tvar both: Array[Array] = [ints, texts]\n\treturn [both.get_typed_builtin() == TYPE_ARRAY, both[0] is Array[int], both[1] is Array[int]]\n" => "[true, true, false]"
asked LabelNested : "static func g(xs: Array[Array[int]]): return xs\n" => "refused" saying "1: Parse Error: Nested typed collections are not supported."
/-- `is` does not look at what is in it: also with `null` or a freed object it is an `Array[Node]`. -/
asked LabelHoldsNull : "static func f():\n\tvar n := Node.new()\n\tvar xs: Array[Node] = [null, n]\n\tvar v: Variant = xs\n\tn.free()\n\treturn [xs[0] == null, is_instance_valid(xs[1]), v is Array[Node]]\n" => "[true, false, true]"
/-- The label says for what class the array was made, and not what its items are now. -/
asked LabelAfterScript : "class A: pass\nclass B extends A: pass\nstatic func f():\n\tvar a: Array[B] = [B.new()]\n\tvar v: Variant = a\n\tvar o: Object = a[0]\n\to.set_script(A)\n\treturn [v is Array[B], v is Array[A], v[0] is B]\n" => "[true, false, false]"
/-- `as` lets an array without a label by, and the variable refuses it. -/
asked LabelToVariable : "static func f():\n\tvar v: Variant = [\"s\"]\n\tvar same := is_same(v, v as Array[float])\n\tvar xs: Array[float] = v as Array[float]\n\treturn [same, xs]\n" => "fails" saying "4: Trying to assign an array of type \"Array\" to a variable of type \"Array[float]\"."
asked LabelOfEnum : "enum E { A, B }\nstatic func f():\n\tvar es: Array[E] = [E.B]\n\tvar bare: Array = es\n\tbare.append(7)\n\treturn [es.get_typed_builtin() == TYPE_INT, es]\n" => "[true, [1, 7]]"

end Basis.Godot
