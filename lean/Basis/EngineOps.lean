import Basis.Form

/- What Godot answers about operators (03 §3.5.1). -/

namespace Basis.Godot

/-- Between two whole numbers `/` goes towards 0, and what is left over has the sign of the first. -/
asked IntArithmetic : "static func g(x: int, y: int): return [-x, x - y, x * y, x / y, x % y]\nstatic func f(): return [g(7, 3), g(-7, 3), 7 / 2.0, 2 ** 3, type_string(typeof(1 + 1.0)), type_string(typeof(2 ** 2.0))]\n" => "[[-7, 4, 21, 2, 1], [7, -10, -21, -2, -1], 3.5, 8, \"float\", \"float\"]"
/-- Beside a `float` a whole number counts as the nearest one, on either side. There is no `%` for them. -/
asked MixedArithmetic : "static func g(n: int, x: float): return [n + x, x - n, n * x, n / x, x / n, n ** x]\nstatic func f():\n\tvar far := 9007199254740993\n\tvar none := 0.0\n\treturn [g(3, 2.0), far + none == 9007199254740992.0]\n" => "[[5.0, -1.0, 6.0, 1.5, 0.66666666666667, 9.0], true]"
asked MixedRemainder : "static func f():\n\tvar x := 2.5\n\treturn 7 % x\n" => "refused" saying "3: Parse Error: Invalid operands \"int\" and \"float\" for \"%\" operator."
/-- An enum counts as its number in every operator, also beside another enum, whose cases it equals by the number. -/
asked EnumCounts : "enum E { A = 1 }\nenum F { B = 1 }\nstatic func f():\n\tvar e := E.A\n\tvar g := F.B\n\treturn [e + 0.5, e | 2, e << 1, e == 1, e == 1.5, e < 2, e == g, e < g]\n" => "[1.5, 3, 2, true, false, true, true, false]"
/-- Two cases of one enum with one number are equal. -/
asked SameEnum : "enum E { A = 1, B = 1, C = 2 }\nstatic func g(x: E, y: E, z: E): return [x == y, x < z, x == z]\nstatic func f(): return g(E.A, E.B, E.C)\n" => "[true, true, false]"
/-- Beside a `float` the number of an enum is rounded as any other. -/
asked EnumRounded : "enum E { A = 9007199254740993 }\nstatic func g(x: E, y: float): return x == y\nstatic func f(): return g(E.A, 9007199254740992.0)\n" => "true"
asked DividedByZero : "static func f():\n\tvar zero := 0\n\treturn 1 / zero\n" => "fails" saying "3: Division by zero error in operator '/'."
asked RemainderByZero : "static func f():\n\tvar zero := 0\n\treturn 1 % zero\n" => "fails" saying "3: Modulo by zero error in operator '%'."
asked ConstantByZero : "static func f(): return 1 / 0\n" => "refused" saying "1: Parse Error: Division by zero error in operator /."
asked FloatByZero : "static func f():\n\tvar zero := 0.0\n\treturn [1.0 / zero, -1.0 / zero, 0.0 / zero]\n" => "[inf, -inf, nan]"
asked VectorByInt : "static func f(): return [Vector2i(7, -7) / 2, Vector2i(7, -7) % 4]\n" => "[(3, -3), (3, -3)]"
/-- The divisor 4294967298 has lost its upper half, and is 2. -/
asked VectorByBig : "static func f():\n\tvar big := 4294967298\n\treturn [Vector2i(7, 7) / big, Vector2i(7, -7) % big, Vector3i(7, -7, 4) % big, Vector4i(7, -7, 4, -4) / big]\n" => "[(3, 3), (1, -1), (1, -1, 0), (3, -3, 2, -2)]"
/-- The table of the engine: by a number, two of one kind, and a transform with what it transforms. -/
asked VectorArithmetic : "static func f(): return [Vector2(1, 2) * 2, Vector2i(3, 4) * 2, Vector2i(3, 4) * 0.5, Vector2(1, 2) + Vector2(3, 4), Transform2D(0, Vector2(1, 1)) * Vector2(3, 4), Basis() * Vector3(1, 2, 3), Basis() * Basis() == Basis()]\n" => "[(2.0, 4.0), (6, 8), (1.5, 2.0), (4.0, 6.0), (4.0, 5.0), (1.0, 2.0, 3.0), true]"
/-- The sign goes along to the right. -/
asked Bits : "static func f():\n\tvar n := -8\n\tvar one := 1\n\tvar far := 63\n\treturn [~5, 5 & 3, 5 ^ 3, 5 | 3, n >> one, one << far, n >> far]\n" => "[-6, 1, 6, 7, -4, -9223372036854775808, -1]"
asked BitsOfFloat : "static func g(x: float): return x & 1\n" => "refused" saying "1: Parse Error: Invalid operands \"float\" and \"int\" for \"&\" operator."
/-- By 64 places it goes by none, and by -1 it goes by 63. -/
asked ShiftBeyond : "static func f():\n\tvar one := 1\n\tvar all := 64\n\tvar back := -1\n\treturn [one << all, one << back, one >> all]\n" => "[1, -9223372036854775808, 1]"
/-- A number is true unless it is 0, and a container, a text and an object unless they are empty. -/
asked TruthOfAnything : "static func f():\n\tvar n := 5\n\tvar xs := []\n\tvar s := \"\"\n\tvar o: Node = null\n\treturn [1 if n else 0, 1 if xs else 0, 1 if s else 0, 1 if o else 0, not n, n and true]\n" => "[1, 0, 0, 0, false, true]"
asked TruthOfFreed : "static func f():\n\tvar n := Node.new()\n\tn.free()\n\treturn 1 if n else 0\n" => "0"
asked TruthOfMore : "static func f(): return [not 0, not {}, not Vector2(), not NAN, not Callable(), not -0.0]\n" => "[true, true, true, false, true, true]"
asked TruthOfNothing : "static func g() -> void: pass\nstatic func f(): return 1 if g() else 0\n" => "refused" saying "2: Parse Error: Cannot get return value of call to \"g()\" because it returns \"void\"."
/-- A `Variant` goes into every operator, and what is in it is looked at then. -/
asked VariantInOperators : "static func g(v: Variant): return [v + 1, v < 2, v | 4]\nstatic func f(): return g(1)\n" => "[2, true, 5]"
asked VariantIndexed : "static func g(v: Variant): return v[0]\nstatic func f():\n\tvar v: Variant = [3, 4]\n\tvar sum := 0\n\tfor i in v: sum += i\n\treturn [g([7]), g({0: 8}), sum]\n" => "[7, 8, 7]"
asked VariantNoIndex : "static func g(v: Variant): return v[0]\nstatic func f(): return g(1)\n" => "fails" saying "1: Invalid access to property or key '0' on a base object of type 'int'."
/-- Not every error stops the function. -/
asked VariantGoesOn : "static func f():\n\tvar v: Variant = Node.new()\n\tv.free()\n\treturn [\"name\" in v, 7]\n" => "[false, 7]" saying "4: Invalid base object for 'in'."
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
asked OrderFour : "static func g(x, y): return [x < y, x <= y, x > y, x >= y]\nstatic func f(): return [g(1.5, 2), g(2, 2.0), g(\"a\", \"b\"), g(&\"b\", &\"a\")]\n" => "[[true, true, false, false], [false, true, false, true], [true, true, false, false], [false, false, true, true]]"
asked TextsMixedOther : "static func g(s: String, n: StringName): return n < s\n" => "refused" saying "1: Parse Error: Invalid operands \"StringName\" and \"String\" for \"<\" operator."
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
/-- Item by item, and an item is one of its kind. -/
asked ArraysEqual : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar floats: Array[float] = [1]\n\tvar bare: Array = [1]\n\treturn [ints == bare, floats == bare, ints == floats]\n" => "[true, false, false]"
/-- What the containers were made for does not count. -/
asked LabelsEqual : "static func f():\n\tvar ints: Array[int] = []\n\tvar floats: Array[float] = []\n\tvar n := Node2D.new()\n\tvar nodes: Array[Node] = [n]\n\tvar flat: Array[Node2D] = [n]\n\tvar of_ints: Dictionary[String, int] = {\"a\": 1}\n\tvar of_any: Dictionary[String, Variant] = {\"a\": 1}\n\tvar r := [ints == floats, nodes == flat, of_ints == of_any, of_ints == {\"a\": 1}]\n\tn.free()\n\treturn r\n" => "[true, true, true, true]"
/-- A text and its name are one key, and as values two. -/
asked DictionaryTexts : "static func f(): return [{\"x\": 1} == {&\"x\": 1}, {\"x\": \"a\"} == {\"x\": &\"a\"}, [\"a\"] == [&\"a\"]]\n" => "[true, false, false]"
/-- A container equals itself, also with a NAN in it, and its copy does not. -/
asked SameContainer : "static func f():\n\tvar a: Array[float] = [NAN]\n\tvar d: Dictionary[String, float] = {\"x\": NAN}\n\treturn [a == a, a == a.duplicate(), d == d, d == d.duplicate()]\n" => "[true, false, true, false]"
/-- Beyond 51 levels it says that they are equal. -/
asked DeepEqual : "static func f():\n\tvar a := [1]\n\tvar b := [2]\n\tvar out := []\n\tfor i in 52:\n\t\tif i >= 50: out.append(a == b)\n\t\ta = [a]\n\t\tb = [b]\n\treturn out\n" => "[false, true]" saying "6: Max recursion reached"
/-- Inside of containers a number is one of its kind, also where two of them stand in a `Variant`. -/
asked KindsWithin : "static func g(v: Variant, w: Variant): return v == w\nstatic func f(): return [[1] == [1.0], g([1], [1.0]), {1: 2} == {1: 2.0}, {1: 2} == {1.0: 2}]\n" => "[false, false, false, false]"
/-- The order of the entries does not count. -/
asked DictionariesEqual : "static func f():\n\tvar a := {1: 2, 3: 4}\n\tvar b := {3: 4, 1: 2}\n\treturn a == b\n" => "true"
asked NotANumber : "static func f():\n\tvar x := NAN\n\treturn [x == x, [x] == [x], 0.0 == -0.0]\n" => "[false, false, true]"
/-- A method of an object is equal to itself, and not to that of another object. -/
asked FunctionsEqual : "class C:\n\tfunc m(): pass\nstatic func bump(): pass\nstatic func f():\n\tvar c: Callable = bump\n\tvar a := C.new()\n\tvar b := C.new()\n\treturn [c == bump, a.m == a.m, a.m == b.m]\n" => "[true, true, false]"
asked SignalsEqual : "static func f():\n\tvar a := RefCounted.new()\n\tvar b := RefCounted.new()\n\tvar s: Signal = a.script_changed\n\treturn [a.script_changed == s, b.script_changed == s]\n" => "[true, false]"
/-- With the script put on again, the signal of before is the one of now. -/
asked SignalAgain : "class A:\n\tsignal s\nstatic func f():\n\tvar a := A.new()\n\tvar o: Object = a\n\tvar before: Signal = a.s\n\to.set_script(null)\n\to.set_script(A)\n\treturn before == a.s\n" => "true"
/-- Two functions made with `bind` are equal whatever is bound. -/
asked BoundEqual : "class A:\n\tfunc m(i): return i\nstatic func f():\n\tvar a := A.new()\n\tvar x := a.m.bind(1)\n\tvar y := a.m.bind(2)\n\treturn [x == y, x.call(), y.call(), x == a.m]\n" => "[true, 1, 2, false]"
/-- One static function, taken from two objects. -/
asked StaticsApart : "class C:\n\tstatic func m(): return 1\nstatic func f():\n\tvar a := C.new()\n\tvar b := C.new()\n\treturn [a.m == b.m, a.m == C.m, C.m == C.m]\n" => "[false, false, true]"
asked VectorsInOrder : "static func f(): return Vector2(1, 2) < Vector2(1, 3)\n" => "true"
/-- Arrays go by the first two items of which one is less, also of two kinds. -/
asked OrderMixed : "static func f(): return [[1] < [1.0, 2], [1, 1] < [1.0, 2], [1] < [\"a\"]]\n" => "[true, true, true]"
asked OrderTyped : "static func g(a: Array[int], b: Array[float], c: Array, d: Array[Node], e: Array[Variant]): return [a < b, a < c, c < c, d < d, e < e]\n" => "compiles"
/-- Of two items that are not equal and of which none is less, the next two decide. -/
asked OrderNan : "static func f():\n\tvar a: Array[float] = [NAN, 0.0]\n\tvar b: Array[float] = [NAN, 1.0]\n\treturn [a[0] == b[0], a[0] < b[0], a < b, b < a]\n" => "[false, false, true, false]"
asked OrderPacked : "static func g(a: PackedInt32Array, b: PackedInt32Array): return a < b\n" => "refused" saying "1: Parse Error: Invalid operands \"PackedInt32Array\" and \"PackedInt32Array\" for \"<\" operator."
asked OrderPackedText : "static func g(a: PackedStringArray, b: PackedStringArray): return a < b\n" => "refused" saying "1: Parse Error: Invalid operands \"PackedStringArray\" and \"PackedStringArray\" for \"<\" operator."
asked DictionariesNoOrder : "static func g(a: Dictionary, b: Dictionary): return a < b\n" => "refused" saying "1: Parse Error: Invalid operands \"Dictionary\" and \"Dictionary\" for \"<\" operator."
asked ObjectsNoOrder : "static func g(a: Node, b: Node): return a < b\n" => "refused" saying "1: Parse Error: Invalid operands \"Node\" and \"Node\" for \"<\" operator."
/-- A key is looked for by its kind, and a text is its name. -/
asked InDictionary : "static func f():\n\tvar d := {1.0: \"a\"}\n\treturn [1 in d, 1.0 in d, \"a\" in {&\"a\": 1}]\n" => "[false, true, true]"
/-- A key of another type is no error before it runs. -/
asked InTypedOther : "static func g(d: Dictionary[int, String]): return [\"a\" in d, 7]\nstatic func f(): return g({1: \"a\"})\n" => "[false, 7]" saying "1: Attempted to use 'has' a variable of type 'String' into a TypedDictionary.Key of incompatible type 'int'. | 1: Parameter \"key\" is null."
/-- A dictionary with a type for its keys makes the key one of them first. -/
asked InTypedConverts : "static func f():\n\tvar d: Dictionary[float, int] = {1.0: 1}\n\treturn [1 in d, 1 in {1.0: 1}]\n" => "[true, false]"
/-- What looks for an item goes by its kind too, in a container that has no type and in an array that is written there. -/
asked ItemsByKind : "static func g(v: Variant):\n\tvar vs: Array[Variant] = [1.0]\n\tvar r := [v in vs, vs.has(v), vs.find(v), vs.rfind(v), vs.count(v), v in [1.0], [1.0].has(v), {\"a\": 1.0}.find_key(v)]\n\tvs.erase(v)\n\treturn r + [vs.size()]\nstatic func f(): return g(1)\n" => "[false, false, -1, -1, 0, false, false, <null>, 1]"
/-- A container with a type makes what is looked for one of its items first, so a number is found. -/
asked ItemsByType : "static func g(v: Variant):\n\tvar fs: Array[float] = [1.0]\n\tvar d: Dictionary[String, float] = {\"a\": 1.0}\n\tvar p := PackedFloat64Array([1.0])\n\treturn [v in fs, fs.has(v), fs.find(v), fs.rfind(v), fs.count(v), d.find_key(v), v in p, p.has(v)]\nstatic func f(): return g(1)\n" => "[true, true, 0, 0, 1, \"a\", true, true]"
/-- And 1.5 is made 1, is found, and 1 is taken out. -/
asked ItemsCut : "static func g(v: Variant):\n\tvar ns: Array[int] = [1]\n\tvar d: Dictionary[String, int] = {\"a\": 1}\n\tvar r := [v == ns[0], v in ns, ns.find(v), ns.count(v), d.find_key(v)]\n\tns.erase(v)\n\treturn r + [ns.size()]\nstatic func f(): return g(1.5)\n" => "[false, true, 0, 1, \"a\", 0]"
/-- What counts is what the container was made for, and not the type of the variable. -/
asked ItemsByLabel : "static func g(v: Variant):\n\tvar fs: Array[float] = [1.0]\n\tvar bare: Array = fs\n\tvar d: Dictionary[String, float] = {\"a\": 1.0}\n\tvar any: Dictionary = d\n\treturn [v in bare, bare.find(v), any.find_key(v)]\nstatic func f(): return g(1)\n" => "[true, 0, \"a\"]"
/-- A text is found by its name, but `erase` and `find_key` do not find it. -/
asked ItemsText : "static func f():\n\tvar a := [\"s\"]\n\tvar r := [&\"s\" in a, a.has(&\"s\"), a.find(&\"s\"), a.count(&\"s\"), {\"a\": \"s\"}.find_key(&\"s\")]\n\ta.erase(&\"s\")\n\treturn r + [a.size()]\n" => "[true, true, 0, 1, <null>, 1]"
/-- A NAN is found, though it equals nothing. -/
asked ItemsNan : "static func f():\n\tvar x := NAN\n\treturn [x == x, x in [x], [x].find(NAN), {\"a\": x}.find_key(NAN)]\n" => "[false, true, 0, \"a\"]"
asked InText : "static func f(): return [\"b\" in \"abc\", &\"b\" in \"abc\", \"d\" in \"abc\"]\n" => "[true, true, false]"
asked NumberInText : "static func g(n: int): return n in \"abc\"\n" => "refused" saying "1: Parse Error: Invalid operands \"int\" and \"String\" for \"in\" operator."
/-- Whether the object has something of that name: a property, a method or a signal. -/
asked InObject : "static func f():\n\tvar o := Node.new()\n\tvar r := [\"name\" in o, &\"name\" in o, \"get_name\" in o, \"ready\" in o, \"none\" in o]\n\to.free()\n\treturn r\n" => "[true, true, true, true, false]"
asked InScript : "class C:\n\tvar x := 1\n\tsignal ping\n\tfunc m(): pass\nstatic func f():\n\tvar o := C.new()\n\treturn [\"x\" in o, \"m\" in o, \"ping\" in o, \"none\" in o]\n" => "[true, true, true, false]"
/-- With an error, and the function goes on. -/
asked InFreed : "static func f():\n\tvar o := Node.new()\n\to.free()\n\treturn \"name\" in o\n" => "false" saying "4: Invalid base object for 'in'."
asked InNull : "static func f():\n\tvar o: Node = null\n\treturn [\"name\" in o, 7]\n" => "fails" saying "3: Invalid operands 'String' and 'Nil' in operator 'in'."
asked Concat : "static func f(): return [\"a\" + \"b\", \"a\" + &\"b\", type_string(typeof(&\"a\" + &\"b\"))]\n" => "[\"ab\", \"ab\", \"String\"]"
/-- An array gives the arguments one by one, and a packed one is one. -/
asked Formats : "static func f(): return [\"%s-%s\" % [1, \"a\"], \"%s\" % 5, \"%s\" % PackedInt32Array([1, 2]), \"%s\" % [[1, 2]]]\n" => "[\"1-a\", \"5\", \"[1, 2]\", \"[1, 2]\"]"
/-- The text comes out as it was, with an error, and the function goes on. -/
asked FormatShort : "static func f():\n\tvar fmt := \"%s-%s\"\n\treturn [fmt % [1], 7]\n" => "[\"%s-%s\", 7]" saying "3: String formatting error: not enough arguments for format string."
/-- With a `Variant` on both sides it stops. -/
asked FormatVariant : "static func f():\n\tvar fmt: Variant = \"%s-%s\"\n\tvar args: Variant = [1]\n\treturn [fmt % args, 7]\n" => "fails" saying "4: not enough arguments for format string in operator '%'."
asked FormatConstant : "static func f(): return \"%d\" % \"x\"\n" => "refused" saying "1: Parse Error: a number is required in operator %."
asked FormatKind : "static func f():\n\tvar fmt := \"%d\"\n\tvar arg := \"x\"\n\treturn [fmt % arg, 7]\n" => "[\"%d\", 7]" saying "4: String formatting error: a number is required."
asked FormatLong : "static func f(): return \"x\" % [1]\n" => "x" saying "1: String formatting error: not all arguments converted during string formatting."

end Basis.Godot
