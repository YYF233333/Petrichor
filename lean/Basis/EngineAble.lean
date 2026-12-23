import Basis.Form

/- What Godot answers about order and what a container may hold (03 §3.6.1). -/

namespace Basis.Godot

/-- Item by item, and the first that differs decides. -/
asked ArrayOrder : "static func f(): return [[1, 2] < [1, 3], [2] < [1, 3], [1] < [1, 0]]\n" => "[true, false, true]"
/-- An array for whole numbers has no room for `null`. -/
asked NullAmongInts : "static func f():\n\tvar xs: Array[int] = [1]\n\tvar bare: Array = xs\n\tbare.append(null)\n\treturn xs\n" => "[1]" saying "4: Attempted to push_back a variable of type 'Nil' into a TypedArray of incompatible type 'int'. | 4: Parameter \"value\" is null."
/-- With an index the function stops there. -/
asked NullInDictionary : "static func f():\n\tvar d: Dictionary[String, int] = {}\n\tvar bare: Dictionary = d\n\tbare[\"a\"] = null\n\treturn d\n" => "fails" saying "4: Attempted to set a variable of type 'Nil' into a TypedDictionary.Value of incompatible type 'int'. | 4: Parameter \"value\" is null. | 4: Invalid assignment of property or key 'a' with value of type 'Nil' on a base object of type 'Dictionary[String, int]'."
/-- With an index the array says so and stays as it is, and the function goes on. -/
asked NullByIndex : "static func f():\n\tvar xs: Array[int] = [2]\n\tvar bare: Array = xs\n\tbare[0] = null\n\treturn [\"went on\", xs]\n" => "[\"went on\", [2]]" saying "4: Attempted to set a variable of type 'Nil' into a TypedArray of incompatible type 'int'. | 4: Parameter \"value\" is null."
/-- A variable without a first value: `null` for an object, and 0 for an enum that has no such case. -/
asked NoDefaultRead : "enum E { A = 1 }\nclass S extends Node: pass\nstatic func f():\n\tvar n: Node\n\tvar s: S\n\tvar e: E\n\treturn [n, s, e]\n" => "[<null>, <null>, 0]"
/-- An array may be a key, and is not found any more when it has changed. -/
asked KeyChanged : "static func f():\n\tvar key: Array = [1]\n\tvar d: Dictionary[Array, int] = {key: 5}\n\tvar before := d.has(key)\n\tkey.append(2)\n\treturn [before, d.has(key), d.size()]\n" => "[true, false, 1]"
/-- A dictionary with any keys goes to a `Variant` as it is. -/
asked VariantKeyed : "static func g(d: Dictionary[Variant, int]) -> Variant: return d\nstatic func f():\n\tvar d: Dictionary[Variant, int] = {1: 2, \"a\": 3}\n\treturn is_same(d, g(d))\n" => "true"

/-- A static variable is one, also behind the name of a class below. -/
asked StaticVarShared : "class C:\n\tstatic var n := 0\nclass D extends C: pass\nstatic func f():\n\tD.n += 1\n\tC.n += 1\n\treturn [C.n, D.n]\n" => "[2, 2]"

end Basis.Godot
