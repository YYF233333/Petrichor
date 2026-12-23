import Basis.Form

/- What Godot answers about assignment, construction, `is` and `as` (03 §3.1). -/

namespace Basis.Godot

def noValue (use : String) : String := "static func g() -> void: pass\nstatic func h():\n\t" ++ use ++ "\n"
asked NothingToVariable : (noValue "var b: Variant = g()") => "refused"
asked NothingToReturn : (noValue "return g()") => "refused"
asked NothingToArgument : (noValue "print(g())") => "refused"
asked NothingToItem : (noValue "return [g()]") => "refused"
asked NothingAlone : (noValue "g()") => "compiles"

/-! ## Numbers, enums and texts -/

/-- To the nearest number, and of two equally near to the even one. -/
asked RoundsToEven : "static func f():\n\tvar x: float = 9007199254740993\n\tvar y: float = 9007199254740995\n\tvar z: float = -9007199254740993\n\treturn [x == 9007199254740992.0, y == 9007199254740996.0, z == -9007199254740992.0]\n" => "[true, true, true]"
asked EnumToNumber : "enum E { A, B = 5 }\nstatic func f():\n\tvar n: int = E.B\n\tvar x: float = E.B\n\treturn [n, x]\n" => "[5, 5.0]"
/-- GDScript takes a number for a case, also one that no case has. -/
asked NumberToEnum : "enum E { A, B = 5 }\nstatic func g(n: int) -> E: return n\nstatic func f(): return g(3)\n" => "3"
asked TextToText : "static func f():\n\tvar n := StringName(\"a\")\n\tvar s: String = n\n\tvar m: StringName = s\n\tvar p: NodePath = \"a/b\"\n\tvar t: String = p\n\treturn [s, m, t]\n" => "[\"a\", &\"a\", \"a/b\"]"
asked BoolToNumber : "static func f():\n\tvar n: int = true\n\tvar m: int = false\n\tvar x: float = true\n\treturn [n, m, x]\n" => "[1, 0, 1.0]"
asked TransformWiden : "static func f():\n\tvar a: Transform3D = Basis.from_scale(Vector3(2, 3, 4))\n\tvar b: Transform3D = Transform2D(Vector2(1, 2), Vector2(3, 4), Vector2(5, 6))\n\tvar c: Projection = Transform3D(Basis.IDENTITY, Vector3(5, 6, 7))\n\treturn [a.origin, a.basis.get_scale(), b.origin, b.basis.x, b.basis.z, c.w]\n" => "[(0.0, 0.0, 0.0), (2.0, 3.0, 4.0), (5.0, 6.0, 0.0), (1.0, 2.0, 0.0), (0.0, 0.0, 1.0), (5.0, 6.0, 7.0, 1.0)]"
asked NullToTyped : "static func g() -> int: return null\n" => "refused"
asked NullToObject : "static func g() -> Node: return null\nstatic func h() -> Variant: return null\n" => "compiles"
asked ArrayToBare : "static func g(xs: Array[int]) -> Array: return xs\nstatic func h(d: Dictionary[String, int]) -> Dictionary: return d\n" => "compiles"
asked IntToArray : "static func g(n: int) -> Array: return n\n" => "refused"

/-! ## `T(e)` -/

asked IntOf : "static func f(): return [int(1.9), int(-1.9), int(\"abc\"), int(\"1e3\"), float(\"1e3\"), int(\"12\"), int(true)]\n" => "[1, -1, 0, 13, 1000.0, 12, 1]"
/-- GDScript gives a number for what is none. -/
asked IntOfNone : "static func f(): return [int(1e30), int(NAN), int(INF)]\n" => "[-9223372036854775808, -9223372036854775808, -9223372036854775808]"
asked PackedInVariant : "static func f():\n\tvar p := PackedInt32Array([1])\n\tvar v: Variant = p\n\tv.append(2)\n\treturn [typeof(v) == TYPE_PACKED_INT32_ARRAY, p.size()]\n" => "[true, 2]"
asked ClassNotCalled : "static func g(n: Object): return Node(n)\n" => "refused"
asked EnumNotCalled : "enum E { A }\nstatic func f(): return E(0)\n" => "refused"
asked IntOfVariant : "static func f():\n\tvar v: Variant = 3.0\n\tvar w: Variant = \"12\"\n\treturn [int(v), int(w)]\n" => "[3, 12]"
asked IntOfNull : "static func f():\n\tvar v: Variant = null\n\treturn int(v)\n" => "fails"
asked IntOfVector : "static func f():\n\tvar v: Variant = Vector2(1, 2)\n\treturn int(v)\n" => "fails"
asked ArrayOfPacked : "static func f():\n\tvar p := PackedStringArray([\"a\"])\n\tvar a := Array(p)\n\ta.append(\"b\")\n\treturn [p.size(), a.size()]\n" => "[1, 2]"
asked ArrayOfVariant : "static func f():\n\tvar v: Variant = [1]\n\tvar a := Array(v)\n\ta.append(2)\n\treturn v\n" => "[1, 2]"
asked ArrayOfVariantPacked : "static func f():\n\tvar v: Variant = PackedInt32Array([1])\n\tvar a := Array(v)\n\ta.append(2)\n\treturn [v.size(), a.size()]\n" => "[1, 2]"
asked ArrayOfArray : "static func f():\n\tvar a: Array = [1]\n\tvar b := Array(a)\n\tb.append(2)\n\treturn a\n" => "[1, 2]"

/-! ## `is` and `as` -/

asked IsSure : "static func f():\n\tvar x := 1\n\treturn x is int\n" => "true"
asked IsNullFalse : "static func f():\n\tvar n: Node2D = null\n\treturn [n is Node2D, n is Node]\n" => "[false, false]"
asked IsNeverValue : "static func g(x: int): return x is String\n" => "refused"
asked IsNeverNumber : "static func g(x: int): return x is float\n" => "refused"
asked IsNeverClass : "static func g(n: Node2D): return n is Control\n" => "refused"
asked AsNeverClass : "static func g(n: Node2D): return n as Control\n" => "refused"
asked NumberAsEnum : "enum E { A, B = 5 }\nstatic func g(n: int) -> E: return n as E\nstatic func f(): return g(3)\n" => "3"
/-- And it makes an array of a packed one. -/
asked AsCopies : "static func f():\n\tvar p := PackedInt32Array([1])\n\tvar a: Variant = p as Array\n\ta.append(2)\n\treturn [typeof(a) == TYPE_ARRAY, p.size()]\n" => "[true, 1]"
/-- `as` converts a number in GDScript. -/
asked AsConverts : "static func f(): return [1.9 as int, 1 as float]\n" => "[1, 1.0]"
asked IsByClass : "static func f():\n\tvar n := Node2D.new()\n\tvar o: Node = n\n\tvar r := [o is Node2D, o is Sprite2D, (o as Sprite2D) == null, (o as Node2D) == n]\n\tn.free()\n\treturn r\n" => "[true, false, true, true]"
asked IsByKind : "static func f():\n\tvar v: Variant = 1\n\treturn [v is float, v is int]\n" => "[false, true]"
/-- `as` converts what is in a `Variant` too: 1 is no `float`, and yet `v as float` is 1.0. The migration has to write `float(v)`. -/
asked AsInVariant : "static func f():\n\tvar v: Variant = 1\n\tvar w: Variant = 1.9\n\treturn [v is float, v as float, w as int]\n" => "[false, 1.0, 1]"
asked IsOnFreed : "static func f():\n\tvar n: Variant = Node2D.new()\n\tn.free()\n\treturn n is Node\n" => "fails"
asked IsInstanceOf : "static func f(): return [is_instance_of(1, TYPE_INT), is_instance_of(null, TYPE_OBJECT)]\n" => "[true, false]"
asked KindOfFreed : "static func f():\n\tvar n: Node = Node2D.new()\n\tn.free()\n\treturn [is_instance_of(n, TYPE_OBJECT), is_instance_valid(n)]\n" => "[true, false]"
/-- A script on a node of a class below the one that it extends: GDScript does not test for that class. -/
asked ScriptOnDerived : "class Mine extends Control: pass\nstatic func g(m: Mine): return m is Button\n" => "refused"
asked ScriptOnDerivedIs : "class Mine extends Control: pass\nstatic func f():\n\tvar b := Button.new()\n\tb.set_script(Mine)\n\tvar v: Variant = b\n\tvar r := [v is Mine, v is Button]\n\tb.free()\n\treturn r\n" => "[true, true]"

/-! ## Labels of containers -/

asked LabelNeeded : "static func f():\n\tvar v: Variant = [1, 2]\n\treturn [v is Array, v is Array[int]]\n" => "[true, false]"
asked LabelShows : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar v: Variant = ints\n\treturn [v is Array[int], v is Array[float]]\n" => "[true, false]"
/-- GDScript takes `Array[Variant]` for `Array`, whatever the label. -/
asked LabelVariant : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar v: Variant = ints\n\treturn v is Array[Variant]\n" => "true"
asked LabelExact : "static func f():\n\tvar ns: Array[Node2D] = []\n\tvar v: Variant = ns\n\treturn [v is Array[Node], v is Array[Node2D]]\n" => "[false, true]"
asked LabelStays : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar bare: Array = ints\n\treturn bare is Array[int]\n" => "true"
asked LabelOneLevel : "static func g(xs: Array[Array[int]]): return xs\n" => "refused"
asked LabelHoldsNull : "static func f():\n\tvar xs: Array[Node] = [null]\n\treturn xs\n" => "[<null>]"
asked LabelOfEnum : "enum E { A, B }\nstatic func f():\n\tvar es: Array[E] = [E.B]\n\tvar bare: Array = es\n\tbare.append(7)\n\treturn [es.get_typed_builtin() == TYPE_INT, es]\n" => "[true, [1, 7]]"

end Basis.Godot
