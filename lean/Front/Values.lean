module

public import Types

public section

/- Values shared by the checker, host and emitter. -/

namespace Front
open Types

/-- A value as far as it is known before the program runs: a constant's
(§3.6.3), or one that a scene or resource file stores. -/
inductive ConstVal where
  /-- Known only once the script is loaded, or not readable in the file. -/
  | later
  /-- `None` and `null`. -/
  | none
  | some (v : ConstVal)
  | bool (b : Bool)
  | int (n : Int64)
  | float (bits : UInt64)
  | string (s : String)
  | stringName (s : String)
  | nodePath (s : String)
  /-- Any other value of the type, and all that a scene or resource file stores
  of a math type or a packed array. No rule looks into it. -/
  | value (t : Builtin)
  | enum_ (e : EnumRef) (n : Int64)
  | ok (v : ConstVal)
  | err (v : ConstVal)
  /-- A struct, or a case of an enum with fields: the fields in the order of
  their declarations. A constant pattern covers what its parts do (§3.8). -/
  | fields (d : DeclId) (vs : List ConstVal)
  /-- Another file that a scene or resource file names. -/
  | resource (file : UInt32)
  /-- An object of the same scene or resource file (`Saved.objects`), also where
  the file writes the path to a node. -/
  | object (i : Nat)
  /-- `of` records the tags carried by a stored container, including when
  a constant is seen through a bare container or Variant. -/
  | array (of : Option View) (vs : List ConstVal)
  | dict (of : Option (View × View)) (kvs : List (ConstVal × ConstVal))
  /-- Of a constant, a math value by its `storedMembers` or a packed array by its
  elements (§3.6.3). Each is what reading it gives, after it was cut or rounded to
  the width in which the value holds it (§4.4.1, `HostBuiltin.single`). An empty
  `Callable`, `Signal` or `RID` has none. -/
  | parts (t : Builtin) (vs : List ConstVal)
  /-- A preloaded file, which has to be a `type`, whatever the constant sees it as. -/
  | preload (type : Ty) (path : String)
  /-- The script of a class that has no file of its own (§2.3 point 5). -/
  | script (cls : DeclId)
  deriving Inhabited

mutual
def ConstVal.beq : ConstVal → ConstVal → Bool
  | .later, .later | .none, .none => true
  | .some v, .some w | .ok v, .ok w | .err v, .err w => v.beq w
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a == b
  | .string a, .string b | .stringName a, .stringName b | .nodePath a, .nodePath b => a == b
  | .value a, .value b => a == b
  | .enum_ e a, .enum_ f b => e == f && a == b
  | .fields d vs, .fields e ws => d == e && ConstVal.beqList vs ws
  | .resource a, .resource b => a == b
  | .object a, .object b => a == b
  | .array t vs, .array u ws => decide (t = u) && ConstVal.beqList vs ws
  | .dict t vs, .dict u ws => decide (t = u) && ConstVal.beqPairs vs ws
  | .parts t vs, .parts u ws => t == u && ConstVal.beqList vs ws
  | .preload t a, .preload u b => decide (t = u) && a == b
  | .script a, .script b => a == b
  | _, _ => false

def ConstVal.beqList : List ConstVal → List ConstVal → Bool
  | [], [] => true
  | v :: vs, w :: ws => v.beq w && ConstVal.beqList vs ws
  | _, _ => false

def ConstVal.beqPairs : List (ConstVal × ConstVal) → List (ConstVal × ConstVal) → Bool
  | [], [] => true
  | (k, v) :: vs, (l, w) :: ws => k.beq l && v.beq w && ConstVal.beqPairs vs ws
  | _, _ => false
end

theorem ConstVal.beq_iff (v w : ConstVal) : v.beq w = true ↔ v = w := by
  constructor
  · induction v, w using ConstVal.beq.induct
      (motive_2 := fun vs ws => ConstVal.beqPairs vs ws = true → vs = ws)
      (motive_3 := fun vs ws => ConstVal.beqList vs ws = true → vs = ws) with
    | _ => intros; simp_all [ConstVal.beq, ConstVal.beqList, ConstVal.beqPairs]
  · rintro rfl
    induction v using ConstVal.rec
      (motive_2 := fun vs => ConstVal.beqList vs vs = true)
      (motive_3 := fun vs => ConstVal.beqPairs vs vs = true)
      (motive_4 := fun p => p.1.beq p.1 = true ∧ p.2.beq p.2 = true) with
    | _ => simp_all [ConstVal.beq, ConstVal.beqList, ConstVal.beqPairs]

instance : DecidableEq ConstVal := fun v w => decidable_of_iff _ (ConstVal.beq_iff v w)

/-- The members that a math value holds. The engine works out the others from
them, such as `Rect2.end` and `Color.h`; `x`, `y` and `z` of a `Plane` are those of
its `normal`. -/
def storedMembers : Builtin → List String
  | .vector2 | .vector2i => ["x", "y"]
  | .vector3 | .vector3i | .basis => ["x", "y", "z"]
  | .vector4 | .vector4i | .quaternion | .projection => ["x", "y", "z", "w"]
  | .rect2 | .rect2i | .aabb => ["position", "size"]
  | .transform2D => ["x", "y", "origin"]
  | .transform3D => ["basis", "origin"]
  | .plane => ["normal", "d"]
  | .color => ["r", "g", "b", "a"]
  | _ => []

end Front
