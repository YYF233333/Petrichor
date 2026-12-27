module

public import Types.Dec.Conv

public section

/-
What `T(e)` does (03 §3.1.2). The rule is a function: it says what happens, and
`none` where the call is refused. `T.try_from(v)` is another call (§6.4.1).
-/

namespace Types

/-- The parameters of the engine's constructors that take one value of another
type (thirdparty/godot-cpp/gdextension/extension_api-4-8.json, `builtin_classes`).
Basis/EngineConstruct.lean asks Godot for every two types. -/
def Builtin.madeFrom : Builtin → List Builtin
  | .bool => [.int, .float]
  | .int => [.float, .bool, .string]
  | .float => [.int, .bool, .string]
  | .string => [.stringName, .nodePath]
  | .stringName | .nodePath | .color => [.string]
  | .vector2 => [.vector2i]
  | .vector2i => [.vector2]
  | .vector3 => [.vector3i]
  | .vector3i => [.vector3]
  | .vector4 => [.vector4i]
  | .vector4i => [.vector4]
  | .rect2 => [.rect2i]
  | .rect2i => [.rect2]
  | .plane => [.vector3]
  | .quaternion => [.basis]
  | .basis => [.quaternion]
  | .transform3D => [.projection]
  | .projection => [.transform3D]
  | .bareArray => [.packedByteArray, .packedInt32Array, .packedInt64Array, .packedFloat32Array, .packedFloat64Array,
      .packedStringArray, .packedVector2Array, .packedVector3Array, .packedColorArray, .packedVector4Array]
  | .packedByteArray | .packedInt32Array | .packedInt64Array | .packedFloat32Array | .packedFloat64Array
  | .packedStringArray | .packedVector2Array | .packedVector3Array | .packedVector4Array | .packedColorArray => [.bareArray]
  | .rid | .transform2D | .aabb | .bareDict | .bareCallable | .bareSignal => []

/-- `T(v)` for a `Variant` goes by what is in it (03 §3.1.2). The three others hold
something of the engine, and only `as` takes it out. -/
def Builtin.fromVariant : Builtin → Bool
  | .rid | .bareCallable | .bareSignal => false
  | _ => true

inductive Construct where
  /-- The assignment (03 §3.1.1). -/
  | assign (k : ConvKind)
  /-- The constructor of the engine that takes this type. -/
  | engine (param : Builtin)
  /-- By the kind of the value that is in a `Variant`. -/
  | byValue
  /-- The case that has this number. -/
  | case
  /-- The encoding of data (06 §6.4). -/
  | encode
  deriving DecidableEq, Repr

/-- `Array(xs)` of an array and `Dictionary(d)` of a dictionary encode what is in
them, and so do not change the kind of container. -/
def Ty.sameBare : Builtin → Ty → Bool
  | .bareArray, .array _ | .bareArray, .builtin .bareArray => true
  | .bareDict, .dict _ _ | .bareDict, .builtin .bareDict => true
  | _, _ => false

/-- What `t(e)` does for one `e` of type `s`. Its type is `t`. Which of the rules
applies goes by `s` alone, so an array in a `Variant` is taken as it is, and one
of a known type is encoded. -/
def construct (H : Hier) (Δ : Env) (o : Origin) (s t : Ty) : Option Construct :=
  match t with
  | .variant => if encodes H Δ o s then some .encode else none
  | .builtin b =>
    if s = .variant then if b.fromVariant then some .byValue else none
    else if Ty.sameBare b s then if encodes H Δ o s then some .encode else none
    else match conv H Δ o s t with
      | some k => some (.assign k)
      | none => (b.madeFrom.find? fun p => (conv H Δ o s (.builtin p)).isSome).map .engine
  | .enum_ e _ =>
    if H.isPlainEnum e then
      match conv H Δ o s t with
      | some k => some (.assign k)
      | none => if (conv H Δ o s (.builtin .int)).isSome then some .case else none
    else none
  -- A struct is made with the names of its fields, a class with `new()`.
  | _ => none

/-! ## Accessors by name -/

/-- `SetterFits`. -/
def setterFits (H : Hier) (Δ : Env) (t : Ty) (s : FuncSig) : Bool :=
  !s.async && s.opt.isEmpty && s.rest.isNone && match s.req with
    | [p] => (conv H Δ {} t p).isSome
    | _ => false

/-- `GetterFits`. -/
def getterFits (H : Hier) (Δ : Env) (t : Ty) (g : FuncSig) : Bool :=
  !g.async && g.req.isEmpty && g.opt.isEmpty && g.rest.isNone && (conv H Δ {} g.ret t).isSome

end Types
