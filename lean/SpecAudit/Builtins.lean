import Types.Ty

namespace SpecAudit.Builtins
open Types

def builtins : List Builtin :=
  [.bool, .int, .float, .string, .stringName, .nodePath, .rid, .vector2, .vector2i, .vector3, .vector3i, .vector4, .vector4i,
   .rect2, .rect2i, .transform2D, .transform3D, .plane, .quaternion, .aabb, .basis, .projection, .color, .bareArray, .bareDict,
   .bareCallable, .bareSignal, .packedByteArray, .packedInt32Array, .packedInt64Array, .packedFloat32Array, .packedFloat64Array,
   .packedStringArray, .packedVector2Array, .packedVector3Array, .packedVector4Array, .packedColorArray]

example (b : Builtin) : b ∈ builtins := by cases b <;> decide

def pairs : List (Builtin × Builtin) := builtins.flatMap fun s => builtins.map (s, ·)

def H : Hier where
  objectId := 0
  refCountedId := 1
  resourceId := 2
  packedSceneId := 3
  nodeId := 4
  conversionErrorId := ⟨1, 1⟩
  cancelReasonId := ⟨1, 2⟩
  positional n := 1000 + n.toUInt32
  cls? _ := none
  iface? _ := none
  struct? _ := none
  enum? := fun
    | ⟨1, 10⟩ | ⟨1, 11⟩ => some ⟨[], .plain [20, 21]⟩
    | ⟨1, 12⟩ => some ⟨[], .payload [(20, []), (21, [(30, .builtin .int)])]⟩
    | _ => none
  engineEnum? := fun | none, 40 => some default | _, _ => none
  fieldTy? _ _ := none
  caseNumber? := fun
    | ⟨1, 10⟩, 20 | ⟨1, 11⟩, 20 => some 0
    | ⟨1, 10⟩, 21 | ⟨1, 11⟩, 21 => some 1
    | _, _ => none
  memberNames _ := []
  member? _ _ := none
  declCount _ := 3

end SpecAudit.Builtins
