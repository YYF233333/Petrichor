import Basis.Form

/- What Godot answers about order and what a container may hold (03 §3.6.1). -/

namespace Basis.Godot

/-- Item by item, and the first that differs decides. -/
asked ArrayOrder : "static func f(): return [[1, 2] < [1, 3], [2] < [1, 3], [1] < [1, 0]]\n" => "[true, false, true]"
/-- An array for whole numbers has no room for `null`. -/
asked NullAmongInts : "static func f():\n\tvar xs: Array[int] = [1]\n\tvar bare: Array = xs\n\tbare.append(null)\n\treturn xs\n" => "[1]" saying "4: Attempted to push_back a variable of type 'Nil' into a TypedArray of incompatible type 'int'."
/-- With an index the function stops there. -/
asked NullInDictionary : "static func f():\n\tvar d: Dictionary[String, int] = {}\n\tvar bare: Dictionary = d\n\tbare[\"a\"] = null\n\treturn d\n" => "fails" saying "4: Attempted to set a variable of type 'Nil' into a TypedDictionary.Value of incompatible type 'int'."

/-- A static variable is one, also behind the name of a class below. -/
asked StaticVarShared : "class C:\n\tstatic var n := 0\nclass D extends C: pass\nstatic func f():\n\tD.n += 1\n\tC.n += 1\n\treturn [C.n, D.n]\n" => "[2, 2]"

end Basis.Godot
