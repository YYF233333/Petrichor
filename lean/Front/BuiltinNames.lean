module

public import Types

public section

/- The spellings of built-in value types are shared by lookup, messages
and the operation names in the runtime library. -/

namespace Front
open Types

/-- The prelude is file zero. The compiler and the generated library rows
refer to its declarations by the numbers assigned by `base::ProjectTables`. -/
def conversionError : DeclId := ⟨0, 1⟩
def cancelReason : DeclId := ⟨0, 3⟩

def builtinNames : List (String × Builtin) :=
  [("bool", .bool), ("int", .int), ("float", .float), ("String", .string),
   ("StringName", .stringName), ("NodePath", .nodePath), ("RID", .rid),
   ("Vector2", .vector2), ("Vector2i", .vector2i), ("Vector3", .vector3),
   ("Vector3i", .vector3i), ("Vector4", .vector4), ("Vector4i", .vector4i),
   ("Rect2", .rect2), ("Rect2i", .rect2i), ("Transform2D", .transform2D),
   ("Transform3D", .transform3D), ("Plane", .plane), ("Quaternion", .quaternion),
   ("AABB", .aabb), ("Basis", .basis), ("Projection", .projection), ("Color", .color),
   ("Callable", .bareCallable), ("Signal", .bareSignal),
   ("PackedByteArray", .packedByteArray), ("PackedInt32Array", .packedInt32Array),
   ("PackedInt64Array", .packedInt64Array), ("PackedFloat32Array", .packedFloat32Array),
   ("PackedFloat64Array", .packedFloat64Array), ("PackedStringArray", .packedStringArray),
   ("PackedVector2Array", .packedVector2Array), ("PackedVector3Array", .packedVector3Array),
   ("PackedVector4Array", .packedVector4Array), ("PackedColorArray", .packedColorArray)]

def builtinText : Builtin → String
  | .bareArray => "Array"
  | .bareDict => "Dictionary"
  | b => ((builtinNames.find? (·.2 == b)).map (·.1)).getD ""

end Front
