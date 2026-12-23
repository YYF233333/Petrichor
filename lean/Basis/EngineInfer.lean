import Basis.Form

/- What Godot answers about types that follow from the place or from the parts (03 §3.2). -/

namespace Basis.Godot

def keyKind (declared literal : String) : String :=
  "static func f():\n\tvar d" ++ declared ++ " " ++ literal ++ "\n\treturn type_string(typeof(d.keys()[0]))\n"

/-- GDScript has no type for the keys here, and the name is a `StringName`. -/
asked NameKeyInferred : "static func f():\n\tvar d := {a = 1}\n\treturn [d.is_typed(), type_string(typeof(d.keys()[0]))]\n" => "[false, \"StringName\"]"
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
