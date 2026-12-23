import Basis.Form

/- What Godot answers about operators (03 §3.5.1). -/

namespace Basis.Godot

/-- Between two whole numbers `/` goes towards 0, and what is left over has the sign of the first. -/
asked IntArithmetic : "static func f(): return [7 / 2, -7 / 2, 7 % 3, -7 % 3, 7 / 2.0, 2 ** 3, type_string(typeof(1 + 1.0)), type_string(typeof(2 ** 2.0))]\n" => "[3, -3, 1, -1, 3.5, 8, \"float\", \"float\"]"
/-- An enum counts as its number in every operator, also beside another enum, whose cases it equals by the number. -/
asked EnumCounts : "enum E { A = 1 }\nenum F { B = 1 }\nstatic func f():\n\tvar e := E.A\n\tvar g := F.B\n\treturn [e + 0.5, e | 2, e << 1, e == 1, e == 1.5, e < 2, e == g, e < g]\n" => "[1.5, 3, 2, true, false, true, true, false]"
asked DividedByZero : "static func f():\n\tvar zero := 0\n\treturn 1 / zero\n" => "fails" saying "3: Division by zero error in operator '/'."
asked VectorByInt : "static func f(): return [Vector2i(7, -7) / 2, Vector2i(7, -7) % 4]\n" => "[(3, -3), (3, -3)]"
/-- The divisor 4294967298 has lost its upper half, and is 2. -/
asked VectorByBig : "static func f():\n\tvar big := 4294967298\n\treturn Vector2i(7, 7) / big\n" => "(3, 3)"
/-- The table of the engine: by a number, and two of one kind. -/
asked VectorArithmetic : "static func f(): return [Vector2(1, 2) * 2, Vector2i(3, 4) * 2, Vector2i(3, 4) * 0.5, Vector2(1, 2) + Vector2(3, 4)]\n" => "[(2.0, 4.0), (6, 8), (1.5, 2.0), (4.0, 6.0)]"
/-- The sign goes along to the right. -/
asked Bits : "static func f():\n\tvar n := -8\n\tvar one := 1\n\tvar far := 63\n\treturn [~5, 5 & 3, 5 ^ 3, 5 | 3, n >> one, one << far, n >> far]\n" => "[-6, 1, 6, 7, -4, -9223372036854775808, -1]"
asked BitsOfFloat : "static func g(x: float): return x & 1\n" => "refused" saying "1: Parse Error: Invalid operands \"float\" and \"int\" for \"&\" operator."
/-- By 64 places it goes by none, and by -1 it goes by 63. -/
asked ShiftBeyond : "static func f():\n\tvar one := 1\n\tvar all := 64\n\tvar back := -1\n\treturn [one << all, one << back, one >> all]\n" => "[1, -9223372036854775808, 1]"
/-- A number is true unless it is 0, and a container, a text and an object unless they are empty. -/
asked TruthOfAnything : "static func f():\n\tvar n := 5\n\tvar xs := []\n\tvar s := \"\"\n\tvar o: Node = null\n\treturn [1 if n else 0, 1 if xs else 0, 1 if s else 0, 1 if o else 0, not n, n and true]\n" => "[1, 0, 0, 0, false, true]"
asked TruthOfFreed : "static func f():\n\tvar n := Node.new()\n\tn.free()\n\treturn 1 if n else 0\n" => "0"
/-- A `Variant` goes into every operator, and what is in it is looked at then. -/
asked VariantInOperators : "static func g(v: Variant): return [v + 1, v < 2, v[0] if v is Array else 0]\nstatic func f(): return g(1)\n" => "[2, true, 0]"
asked VariantNotFit : "static func g(v: Variant): return v + 1\nstatic func f(): return g(\"a\")\n" => "fails" saying "1: Invalid operands 'String' and 'int' in operator '+'."
/-- Every type can be held against `null`, also one that never is. -/
asked NullEqual : "static func g(n: int): return n == null\nstatic func h(n: Node): return n == null\nstatic func f(): return [null == null, g(0), h(null)]\n" => "[true, false, true]"
/-- The whole number is rounded first: 9007199254740993 equals the number below it, and is not more. -/
asked NumbersEqual : "static func f():\n\tvar big := 9007199254740993\n\tvar x := 9007199254740992.0\n\treturn [1 == 1.0, big == x, big > x]\n" => "[true, true, false]"
asked BoolNoNumber : "static func g(b: bool): return b == 1\n" => "refused" saying "1: Parse Error: Invalid operands \"bool\" and \"int\" for \"==\" operator."
asked BoolNoOrder : "static func g(b: bool): return b < 1\n" => "refused" saying "1: Parse Error: Invalid operands \"bool\" and \"int\" for \"<\" operator."
asked BoolsInOrder : "static func f():\n\tvar yes := true\n\tvar no := false\n\treturn yes > no\n" => "true"
asked TextsEqual : "static func f():\n\tvar s := \"a\"\n\tvar n := &\"a\"\n\treturn [s == n, n == s]\n" => "[true, true]"
asked TextsInOrder : "static func f():\n\tvar a := &\"b\"\n\tvar b := &\"a\"\n\treturn [\"a\" < \"b\", a < b, b < a]\n" => "[true, false, true]"
/-- A text and a name have no order together. -/
asked TextsMixedOrder : "static func g(s: String, n: StringName): return s < n\n" => "refused" saying "1: Parse Error: Invalid operands \"String\" and \"StringName\" for \"<\" operator."
/-- By identity, whatever the two types are. -/
asked ObjectsEqual : "static func f():\n\tvar a := Node2D.new()\n\tvar b: Node = a\n\tvar c: Object = Control.new()\n\tvar r := [a == b, b == c]\n\ta.free()\n\tc.free()\n\treturn r\n" => "[true, false]"
asked ClassesApart : "static func g(a: Node2D, b: Control): return a == b\n" => "compiles"
/-- Freed objects are equal to each other and to `null`. -/
asked FreedEqual : "static func f():\n\tvar a := Node.new()\n\tvar b := Node.new()\n\tvar alive := a == b\n\ta.free()\n\tb.free()\n\treturn [alive, a == b, a == null]\n" => "[false, true, true]"
/-- And not to one that is there. -/
asked FreedBesideAlive : "static func f():\n\tvar a := Node.new()\n\tvar b := Node.new()\n\ta.free()\n\tvar r := [a == b, b == null]\n\tb.free()\n\treturn r\n" => "[false, false]"
/-- By what is in them: 1 is 1.0, and a text its name. -/
asked VariantsEqual : "static func f():\n\tvar v: Variant = 1\n\tvar w: Variant = 1.0\n\tvar s: Variant = \"a\"\n\tvar n: Variant = &\"a\"\n\treturn [v == w, s == n, v == null, v == 1]\n" => "[true, true, false, true]"
/-- As without a `Variant`, the whole number is rounded first. -/
asked VariantsRounded : "static func g(v: Variant, w: Variant): return [v == w, v != w]\nstatic func f(): return g(9007199254740993, 9007199254740992.0)\n" => "[true, false]"
/-- JSON gives each number as a `float`, and it is found equal to the whole one. -/
asked JsonNumbers : "static func f():\n\tvar data: Dictionary = JSON.parse_string(\"{\\\"version\\\": 2}\")\n\treturn [type_string(typeof(data[\"version\"])), data[\"version\"] == 2, data[\"version\"] == 3]\n" => "[\"float\", true, false]"
/-- Of two kinds that have nothing to do with each other it does not say `false`. -/
asked VariantsApart : "static func g(v: Variant): return v == \"1\"\nstatic func f(): return g(1)\n" => "fails" saying "1: Invalid operands 'int' and 'String' in operator '=='."
asked VariantBool : "static func g(v: Variant): return v == 1\nstatic func f(): return g(true)\n" => "fails" saying "1: Invalid operands 'bool' and 'int' in operator '=='."
asked VariantVectors : "static func g(v: Variant): return v == Vector2i(1, 2)\nstatic func f(): return g(Vector2(1, 2))\n" => "fails" saying "1: Invalid operands 'Vector2' and 'Vector2i' in operator '=='."
/-- Two arrays with a type have to have one type, and the bare one goes by the items and their kinds. -/
asked ArraysEqual : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar floats: Array[float] = [1]\n\tvar bare: Array = [1]\n\treturn [ints == bare, floats == bare, ints == floats]\n" => "[true, false, false]"
/-- Inside of containers a number is one of its kind, also where two of them stand in a `Variant`. -/
asked KindsWithin : "static func g(v: Variant, w: Variant): return v == w\nstatic func f(): return [[1] == [1.0], g([1], [1.0]), {1: 2} == {1: 2.0}, {1: 2} == {1.0: 2}]\n" => "[false, false, false, false]"
/-- The order of the entries does not count. -/
asked DictionariesEqual : "static func f():\n\tvar a := {1: 2, 3: 4}\n\tvar b := {3: 4, 1: 2}\n\treturn a == b\n" => "true"
asked NotANumber : "static func f():\n\tvar x := NAN\n\treturn [x == x, [x] == [x], 0.0 == -0.0]\n" => "[false, false, true]"
/-- A method of an object is equal to itself, and not to that of another object. -/
asked FunctionsEqual : "class C:\n\tfunc m(): pass\nstatic func bump(): pass\nstatic func f():\n\tvar c: Callable = bump\n\tvar a := C.new()\n\tvar b := C.new()\n\treturn [c == bump, a.m == a.m, a.m == b.m]\n" => "[true, true, false]"
asked VectorsInOrder : "static func f(): return Vector2(1, 2) < Vector2(1, 3)\n" => "true"
asked DictionariesNoOrder : "static func g(a: Dictionary, b: Dictionary): return a < b\n" => "refused" saying "1: Parse Error: Invalid operands \"Dictionary\" and \"Dictionary\" for \"<\" operator."
asked ObjectsNoOrder : "static func g(a: Node, b: Node): return a < b\n" => "refused" saying "1: Parse Error: Invalid operands \"Node\" and \"Node\" for \"<\" operator."
/-- A key is looked for by its kind, and a text is its name. -/
asked InDictionary : "static func f():\n\tvar d := {1.0: \"a\"}\n\treturn [1 in d, 1.0 in d, \"a\" in {&\"a\": 1}]\n" => "[false, true, true]"
/-- What looks for an item goes by its kind too, in a container that has no type and in an array that is written there. -/
asked ItemsByKind : "static func g(v: Variant):\n\tvar vs: Array[Variant] = [1.0]\n\tvar r := [v in vs, vs.has(v), vs.find(v), vs.rfind(v), vs.count(v), v in [1.0], [1.0].has(v), {\"a\": 1.0}.find_key(v)]\n\tvs.erase(v)\n\treturn r + [vs.size()]\nstatic func f(): return g(1)\n" => "[false, false, -1, -1, 0, false, false, <null>, 1]"
/-- A container with a type makes what is looked for one of its items first, so a number is found. -/
asked ItemsByType : "static func g(v: Variant):\n\tvar fs: Array[float] = [1.0]\n\tvar d: Dictionary[String, float] = {\"a\": 1.0}\n\tvar p := PackedFloat64Array([1.0])\n\treturn [v in fs, fs.has(v), fs.find(v), fs.rfind(v), fs.count(v), d.find_key(v), v in p, p.has(v)]\nstatic func f(): return g(1)\n" => "[true, true, 0, 0, 1, \"a\", true, true]"
/-- And 1.5 is made 1. -/
asked ItemsCut : "static func g(v: Variant):\n\tvar ns: Array[int] = [1]\n\treturn ns.has(v)\nstatic func f(): return g(1.5)\n" => "true"
asked InText : "static func f(): return [\"b\" in \"abc\", &\"b\" in \"abc\", \"d\" in \"abc\"]\n" => "[true, true, false]"
asked NumberInText : "static func g(n: int): return n in \"abc\"\n" => "refused" saying "1: Parse Error: Invalid operands \"int\" and \"String\" for \"in\" operator."
/-- Whether it has a property of that name. A method is none. -/
asked InObject : "static func f():\n\tvar o := Node.new()\n\tvar r := [\"name\" in o, &\"name\" in o, \"get_name\" in o, \"none\" in o]\n\to.free()\n\treturn r\n" => "[true, true, true, false]"
/-- With an error, and the function goes on. -/
asked InFreed : "static func f():\n\tvar o := Node.new()\n\to.free()\n\treturn \"name\" in o\n" => "false" saying "4: Invalid base object for 'in'."
asked Concat : "static func f(): return [\"a\" + \"b\", \"a\" + &\"b\", type_string(typeof(&\"a\" + &\"b\"))]\n" => "[\"ab\", \"ab\", \"String\"]"
/-- An array gives the arguments one by one, and a packed one is one. -/
asked Formats : "static func f(): return [\"%s-%s\" % [1, \"a\"], \"%s\" % 5, \"%s\" % PackedInt32Array([1, 2]), \"%s\" % [[1, 2]]]\n" => "[\"1-a\", \"5\", \"[1, 2]\", \"[1, 2]\"]"
/-- The text comes out as it was, with an error, and the function goes on. -/
asked FormatShort : "static func f(): return \"%s-%s\" % [1]\n" => "%s-%s" saying "1: String formatting error: not enough arguments for format string."
asked FormatLong : "static func f(): return \"x\" % [1]\n" => "x" saying "1: String formatting error: not all arguments converted during string formatting."

end Basis.Godot
