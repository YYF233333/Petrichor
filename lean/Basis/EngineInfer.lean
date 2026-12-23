import Basis.Form

/- What Godot answers about types that follow from the place or from the parts (03 §3.2). -/

namespace Basis.Godot

def keyKind (declared literal : String) : String :=
  "static func f():\n\tvar d" ++ declared ++ " " ++ literal ++ "\n\treturn type_string(typeof(d.keys()[0]))\n"

/-- GDScript has no type for the keys here, and the name is a `StringName`. -/
asked NameKeyInferred : "static func f():\n\tvar d := {a = 1}\n\treturn [d.is_typed(), type_string(typeof(d.keys()[0]))]\n" => "[false, \"StringName\"]"
/-- From the items GDScript infers no type for them, and anything can be put in later. -/
asked InferredBare : "static func f():\n\tvar a := [1, 2]\n\ta.append(\"x\")\n\tvar d := {\"a\": 1}\n\treturn [a.is_typed(), a, d.is_typed()]\n" => "[false, [1, 2, \"x\"], false]"
/-- Two arms of other types have none together. -/
asked InferredMixed : "static func g(c: bool):\n\tvar x := 1 if c else 2.0\n\treturn x\n" => "refused" saying "2: Parse Error: The variable type is being inferred from a Variant value, so it will be typed as Variant. (Warning treated as error.)"
asked InferredNull : "static func f():\n\tvar x := null\n\treturn x\n" => "refused" saying "2: Parse Error: Cannot infer the type of \"x\" variable because the value is \"null\"."
asked InferredEmpty : "static func f():\n\tvar a := []\n\treturn a\n" => "[]"
asked UntoldVariable : "static func f():\n\tvar x\n\tx = 1\n\tx = \"a\"\n\treturn x\n" => "a"
/-- Each arm goes to the type of the place. -/
asked ArmsToPlace : "static func f():\n\tvar x: float = 1 if true else 2.0\n\treturn typeof(x) == TYPE_FLOAT\n" => "true"
/-- And so does each item, in a variable, an argument and a packed array. -/
asked ItemsToPlace : "static func g(x: Array[int]): return x.is_typed()\nstatic func h(x: PackedInt32Array): return x\nstatic func f():\n\tvar fs: Array[float] = [1, 2]\n\treturn [fs, typeof(fs[0]) == TYPE_FLOAT, g([1]), h([1, 2])]\n" => "[[1.0, 2.0], true, true, [1, 2]]"
/-- As an assignment does, it makes 1 of 1.5. -/
asked ItemsRounded : "static func f():\n\tvar xs: Array[int] = [1.5]\n\treturn xs\n" => "[1]"
asked ItemsRefused : "static func f():\n\tvar xs: Array[int] = [\"a\"]\n\treturn xs\n" => "refused" saying "2: Parse Error: Cannot include a value of type \"String\" as \"int\"."
/-- What is known only when the program runs is converted there. Where it does not fit there is an error, a 0 in its place, and the function goes on. -/
asked ItemsLooked : "static func f():\n\tvar v: Variant = 2.5\n\tvar xs: Array[int] = [v]\n\tvar w: Variant = \"a\"\n\tvar ys: Array[int] = [w]\n\treturn [xs, ys]\n" => "[[2], [0]]" saying "5: Attempted to set a variable of type 'String' into a TypedArray of incompatible type 'int'."
asked ItemsFreed : "static func f():\n\tvar n := Node2D.new()\n\tn.free()\n\tvar xs: Array[Node] = [n]\n\treturn xs.size()\n" => "1" saying "4: Attempted to set an invalid (previously freed?) object instance into a 'TypedArray'."
/-- A list within a list for bare arrays is bare, and an array that is there keeps its type. -/
asked ItemsWithin : "static func f():\n\tvar ints: Array[int] = [1]\n\tvar xs: Array[Array] = [[1], ints]\n\treturn [xs[0].is_typed(), is_same(xs[1], ints)]\n" => "[false, true]"
/-- Beside `==` a literal takes no type from the other side, and 1 is no 1.0 within an array. -/
asked ComparedLiteral : "static func f():\n\tvar fs: Array[float] = [1.0]\n\treturn [fs == [1], fs == [1.0], [] == []]\n" => "[false, true, true]"
/-- Beside `+` neither: the sum is a bare array. -/
asked AddedLiteral : "static func f():\n\tvar fs: Array[float] = [1.0]\n\tvar gs := fs + [2]\n\treturn [gs.is_typed(), gs]\n" => "[false, [1.0, 2]]"
/-- With `+=` it does. -/
asked AddedInPlace : "static func f():\n\tvar fs: Array[float] = [1.0]\n\tfs += [2]\n\treturn [fs, fs.is_typed()]\n" => "[[1.0, 2.0], true]"
/-- And `as` gives it a type. -/
asked CastLiteral : "static func f(): return [([1] as Array[int]).is_typed(), [].is_empty()]\n" => "[true, true]"
/-- Each item goes to the type of the loop variable. -/
asked LoopItems : "static func f():\n\tvar out := []\n\tfor x: float in [1, 2.0]: out.append(typeof(x) == TYPE_FLOAT)\n\tfor x: int in [3, 1.5]: out.append(x)\n\treturn out\n" => "[true, true, 3, 1]"
asked LoopItemsRefused : "static func f():\n\tfor x: Node2D in [Node2D.new(), Control.new()]: print(x)\n" => "refused" saying "2: Parse Error: Cannot have an element of type \"Control\" in an array of type \"Array[Node2D]\"."
/-- Without a type each item is what it is. -/
asked LoopItemsPlain : "static func f():\n\tvar out := []\n\tfor x in [1, 2.0, \"a\"]: out.append(type_string(typeof(x)))\n\treturn out\n" => "[\"int\", \"float\", \"String\"]"
/-- `:=` takes the type of the default value. -/
asked DefaultType : "static func g(x := 1): return x\nstatic func f(): return g(\"a\")\n" => "refused" saying "2: Parse Error: Cannot pass a value of type \"String\" as \"int\"."
/-- A parameter without a type has none, also below a method that has one. -/
asked UntoldParameter : "class C:\n\tfunc m(x: int): return x\nclass D extends C:\n\tfunc m(x): return x\nstatic func f(): return D.new().m(\"a\")\n" => "a"
/-- A result without a type has that of the method above. -/
asked InheritedResult : "class C:\n\tfunc m() -> int: return 1\nclass D extends C:\n\tfunc m(): return 2.5\nstatic func f(): return D.new().m()\n" => "2"
/-- And without one above none, so nothing follows from it. -/
asked UntoldResult : "static func g(): return 1\nstatic func f():\n\tvar x := g()\n\treturn x\n" => "refused" saying "3: Parse Error: Cannot infer the type of \"x\" variable because the value doesn't have a set type."
/-- A function without a type for its result may give a value here and none there. -/
asked MixedReturns : "static func g(c: bool):\n\tif c: return 1\n\treturn\nstatic func f(): return [g(true), g(false)]\n" => "[1, <null>]"
asked MissingReturn : "static func g(c: bool) -> int:\n\tif c: return 1\n" => "refused" saying "1: Parse Error: Not all code paths return a value."
/-- It does not see that a loop has no end. -/
asked EndlessLoop : "static func g() -> int:\n\twhile true: pass\n" => "refused" saying "1: Parse Error: Not all code paths return a value."
asked RestIsArray : "static func g(...xs: Array): return xs\nstatic func f(): return g(1, \"a\")\n" => "[1, \"a\"]"
asked RestTyped : "static func g(...xs: Array[int]): return xs\n" => "refused" saying "1: Parse Error: Typed arrays are currently not supported for the rest parameter."
asked RestOfItems : "static func g(...xs: int): return xs\n" => "refused" saying "1: Parse Error: The rest parameter type must be \"Array\", but \"int\" is specified."
/-- What is looked for keeps its kind: 1 is not 1.0 here, and a text is its name. -/
asked HasByValue : "static func f():\n\tvar fs: Array[float] = [1.0]\n\tvar bare: Array = [1.0, &\"a\"]\n\treturn [1 in [1.0], 1 in fs, 1 in bare, fs.has(1), \"a\" in bare, \"a\" in [&\"a\"]]\n" => "[false, true, false, true, true, true]"
asked NameKeyText : (keyKind ": Dictionary[String, int] =" "{a = 1}") => "String"
asked NameKeyName : (keyKind ": Dictionary[StringName, int] =" "{a = 1}") => "StringName"
asked NameKeyBare : (keyKind ": Dictionary =" "{a = 1}") => "StringName"
asked NameKeyVariant : (keyKind ": Variant =" "{a = 1}") => "StringName"
asked NameKeyOfVariants : (keyKind ": Dictionary[Variant, int] =" "{a = 1}") => "StringName"
/-- No `StringName` becomes a `NodePath`: the engine prints an error, and the dictionary stays empty. -/
asked NameKeyPath : (keyKind ": Dictionary[NodePath, int] =" "{a = 1}") => "fails" saying "2: Attempted to set a variable of type 'StringName' into a TypedDictionary.Key of incompatible type 'NodePath'."
asked TextKeyPath : (keyKind ": Dictionary[NodePath, int] =" "{\"a\": 1}") => "NodePath"
asked NameKeyArgument : "static func g(d: Dictionary[String, int]): return type_string(typeof(d.keys()[0]))\nstatic func f(): return g({a = 1})\n" => "String"
/-- What is quoted before `:` is a text. -/
asked TextKeyBare : (keyKind ": Dictionary =" "{\"a\": 1}") => "String"
/-- And before `=` it is a name like one without quotes. -/
asked TextKeyByName : (keyKind ": Dictionary =" "{\"a\" = 1}") => "StringName"

end Basis.Godot
