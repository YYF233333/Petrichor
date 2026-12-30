module

public import Front.Check.Folded
public import Front.Check.Shape
public import Ops.Prims

public section

/-
One row on operands that are known (docs/spec 03 §3.6.3): its meaning before the program runs.
`Front.Check.Fold` puts rows together.
-/

namespace Check
open Types
open Front (ConstVal)

namespace Folding

abbrev V := ConstVal
abbrev Values := List V
abbrev Entries := List (V × V)
abbrev Answer := Except Stop (V × V)

/-- Declaration facts needed by a row. Enum numbers may still be under evaluation. -/
structure Domain where
  member : DeclId → Int64 → Except Stop Bool
  layout : DeclId → List Ty → String × String × List (String × Ty)
  native : Ty → Bool
  /-- Language functions and conversions can share a row with an engine call, e.g. abs and absi. -/
  intrinsic : Bool := true

def checkedNumber (domain : Domain) (e : EnumRef) (n : Int64) (fault : String) : Except Stop V := do
  if let .script d := e then
    unless ← domain.member d n do throw (.fails fault)
  return .enum_ e n

def give (v : V) (after : V := .none) : Answer := .ok (v, after)

def limit := 65536

def arg (vs : Values) (i : Nat) := vs[i]?.getD .later

/- Rows that use all their inputs can compute any function of them once they are complete.
   Rows that only rearrange parts or inspect a tag don't need this traversal. -/
mutual
def complete (paths : Bool) : V → Bool
  | .later => false
  | .preload .. | .script _ => paths
  | .some x | .ok x | .err x => complete paths x
  | .fields _ xs | .array _ xs | .parts _ xs => completeAll paths xs
  | .dict _ xs => completePairs paths xs
  | _ => true

def completeAll (paths : Bool) : Values → Bool
  | [] => true
  | x :: xs => complete paths x && completeAll paths xs

def completePairs (paths : Bool) : Entries → Bool
  | [] => true
  | (k, v) :: xs => complete paths k && complete paths v && completePairs paths xs
end

def ready := complete false
def allReady := completeAll false
def pairsReady := completePairs false

def strict (f : Values → Answer) (vs : Values) : Answer :=
  if allReady vs then f vs else .error .later

/-! ## Numbers -/

def num (n : Int) : V := .int (.ofInt n)
def flt (f : Float) : V := .float f.toBits
def single (f : Float32) : V := flt f.toFloat

/-- Lean canonicalizes NaNs at toBits. Formatting and serialization can see
the sign of a propagated NaN or of an invalid operation on x86 (§4.4.1). -/
def calculated (vs : Values) (x : Float) : V :=
  if !x.isNaN then flt x else
  (vs.find? fun | .float u => (Float.ofBits u).isNaN | _ => false).getD (.float 0xfff8000000000000)

def negated (u : UInt64) : V := .float (u ^^^ 0x8000000000000000)

def narrow (n : Int64) : V := .int n.toInt32.toInt64
def fits (x : Float) : Bool := -9223372036854775808.0 ≤ x && x < 9223372036854775808.0

/-- A row with a precondition. -/
def checked (ok : Bool) (kind : String) (v : Int64) : Answer :=
  if ok then give (.int v) else .error (.fails kind)

/-- Unordered is distinct from greater. A NaN stops lexicographic comparison. -/
inductive Order where
  | lt | eq | gt | unordered
  deriving DecidableEq

def Order.flip : Order → Order
  | .lt => .gt | .gt => .lt | o => o

def ordered {α : Type} [LT α] [DecidableLT α] [BEq α] (x y : α) : Order :=
  if x == y then .eq else if x < y then .lt else if y < x then .gt else .unordered

/-- Only a truncated float in range is compared as an integer. If it ties, check its
fractional part. A float that has one is small enough to convert the integer back exactly. -/
def mixed (i : Int64) (x : Float) : Order :=
  if x.isNaN then .unordered
  else if x < -9223372036854775808.0 then .gt
  else if x ≥ 9223372036854775808.0 then .lt
  else if i == x.toInt64 then ordered i.toFloat x else ordered i x.toInt64

def test (op : String) (o : Order) : Bool :=
  match op with
  | "lt" => o == .lt
  | "le" => o == .lt || o == .eq
  | _ => o == .eq

def ints (name : Lean.Name) (a b : Int64) : Answer :=
  match name with
  | `addInt => give (.int (Ops.addInt a b))
  | `subInt => give (.int (Ops.subInt a b))
  | `mulInt => give (.int (Ops.mulInt a b))
  | `divInt => checked (Ops.divisorOk b) "IntDivByZero" (Ops.divInt a b)
  | `modInt => checked (Ops.divisorOk b) "IntDivByZero" (Ops.modInt a b)
  | `posmodInt => checked (Ops.divisorOk b) "IntDivByZero" (Ops.posmodInt a b)
  | `powInt => checked (Ops.powOk a b) "IntPowNegative" (Ops.powInt a b)
  | `powOk => give (.bool (Ops.powOk a b))
  | `eqInt => give (.bool (Ops.eqInt a b))
  | `ltInt => give (.bool (Ops.ltInt a b))
  | `leInt => give (.bool (Ops.leInt a b))
  | `bitAnd => give (.int (Ops.bitAnd a b))
  | `bitOr => give (.int (Ops.bitOr a b))
  | `bitXor => give (.int (Ops.bitXor a b))
  | `shiftLeft => checked (Ops.shiftOk b) "ShiftRange" (Ops.shiftLeft a b)
  | `shiftRight => checked (Ops.shiftOk b) "ShiftRange" (Ops.shiftRight a b)
  | `indexFrom => give (.int (Ops.indexFrom a b))
  | `inRange => give (.bool (Ops.inRange a b))
  | `insertOk => give (.bool (Ops.insertOk a b))
  | _ => .error .later

def snap (x step : Float) : Float := if step == 0 then x else (x / step + 0.5).floor * step

def scalars (name : Lean.Name) : Values → Answer
  | [.int a, .int b] => ints name a b
  | [.int a] => match name with
    | `negInt => give (.int (Ops.negInt a))
    | `bitNot => give (.int (Ops.bitNot a))
    | `floatOfInt => give (flt a.toFloat)
    | `wrapInt32 => give (.int (Ops.wrapInt32 a))
    | `wrapUint8 => give (.int (Ops.wrapUint8 a))
    | `shiftOk => give (.bool (Ops.shiftOk a))
    | `divisorOk => give (.bool (Ops.divisorOk a))
    | `depthOk => give (.bool (Ops.depthOk a))
    | _ => .error .later
  | [.int a, .int b, .int c] => match name with
    | `fitsInt => give (.bool (Ops.fitsInt a b c))
    | `rangeHas => give (.bool (Ops.rangeHas a b c))
    | _ => .error .later
  | [.bool a] => give (.bool (Ops.notBool a))
  | [.bool a, .bool b] => give (.bool (Ops.eqBool a b))
  | [.enum_ _ n] => give (.int n)
  | [.float u] =>
    let x := Float.ofBits u
    match name with
    | `negFloat => give (negated u)
    | `float32 => give (calculated [.float u] x.toFloat32.toFloat)
    | `floatFitsInt => give (.bool (fits x))
    | `intOfFloat => if fits x then give (.int x.toInt64) else .error (.fails "FloatToInt")
    | _ => .error .later
  | vs@([.float u, .float v]) =>
    let x := Float.ofBits u
    let y := Float.ofBits v
    match name with
    | `addFloat => give (calculated vs (x + y))
    | `subFloat => give (calculated vs (x - y))
    | `mulFloat => give (calculated vs (x * y))
    | `divFloat => give (calculated vs (x / y))
    | `powFloat => give (calculated vs (x.pow y))
    | `snapFloat => give (calculated vs (snap x y))
    | `eqFloat => give (.bool (x == y))
    | `ltFloat => give (.bool (x < y))
    | `leFloat => give (.bool (x ≤ y))
    | _ => .error .later
  | [.int i, .float u] =>
    let o := mixed i (.ofBits u)
    give (.bool (test (if name == `ltIntFloat then "lt" else if name == `leIntFloat then "le" else "eq") o))
  | [.float u, .int i] =>
    give (.bool (test (if name == `ltFloatInt then "lt" else "le") (mixed i (.ofBits u)).flip))
  | _ => .error .later

/-! ## Values and the three comparisons (§4.4.2)

A Variant has no extra layer. In particular, a plain enum contributes just its number,
including when it occurs in a container viewed through the engine. -/
/-- The native representation of a plain enum has an integer tag (§6.1.2). -/
def tagType : Ty → Ty
  | .enum_ _ [] => .builtin .int
  | .array u => .array (tagType u)
  | .dict k v => .dict (tagType k) (tagType v)
  | t => t

/- When erasing a container type, save the tag it gave the host.
A bare literal has no tag to add, but a bare view can already have one.
The same rule applies to containers reached through an item. -/
mutual
def nativeAs (s : Ty) : V → V
  | .enum_ _ i => .int i
  | .some x => nativeAs (match s with | .option t => t | _ => .variant) x
  | .array tag xs =>
    let label := match s with | .array t => some (Ty.unnamed (tagType t)) | _ => tag
    .array label (nativeList (label.map TyN.ty |>.getD .variant) xs)
  | .dict tag xs =>
    let label := match s with | .dict k v => some (Ty.unnamed (tagType k), Ty.unnamed (tagType v)) | _ => tag
    let (k, v) := (label.map fun (k, v) => (k.ty, v.ty)).getD (.variant, .variant)
    .dict label (nativePairs k v xs)
  | x => x

def nativeList (t : Ty) : Values → Values
  | [] => []
  | x :: xs => nativeAs t x :: nativeList t xs

def nativePairs (k v : Ty) : Entries → Entries
  | [] => []
  | (x, y) :: xs => (nativeAs k x, nativeAs v y) :: nativePairs k v xs
end

def native := nativeAs .variant

def items : V → Values
  | .array _ xs | .parts _ xs | .fields _ xs => xs
  | _ => []

def entries : V → Entries
  | .dict _ xs => xs
  | _ => []

def payload : V → V
  | .some x | .ok x | .err x => x
  | _ => .later

/-- Only the outer constructor and the data that cannot change. -/
def head : V → Except Stop V
  | .later | .preload .. | .script _ => .error .later
  | .some _ => .ok (.some .none)
  | .ok _ => .ok (.ok .none)
  | .err _ => .ok (.err .none)
  | .array _ _ => .ok (.array none [])
  | .dict _ _ => .ok (.dict none [])
  | .parts b _ => .ok (.parts b [])
  | .fields d _ => .ok (.fields d [])
  | x => .ok x

def atom (key : Bool) (a b : V) : Order :=
  match a, b with
  | .int i, .int j | .enum_ _ i, .enum_ _ j => ordered i j
  | .float u, .float v =>
    let x := Float.ofBits u
    let y := Float.ofBits v
    if key && x.isNaN && y.isNaN then .eq else ordered x y
  | .string x, .string y | .stringName x, .stringName y
  | .string x, .stringName y | .stringName x, .string y => ordered x y
  | .none, .some _ | .ok _, .err _ | .bool false, .bool true => .lt
  | .some _, .none | .err _, .ok _ | .bool true, .bool false => .gt
  | .fields d _, .fields e _ => if d.file == e.file then ordered d.path e.path else .unordered
  | _, _ => if a == b then .eq else .unordered

/- Same-key hashing ignores the order of dictionary entries and normalizes only
for the hash. A matching hash never substitutes for comparing the keys. -/
mutual
def keyHash : V → UInt64
  | .bool b => hash b
  | .int n | .enum_ _ n => hash n
  | .float u =>
    let x := Float.ofBits u
    hash (if x.isNaN then 0x7ff8000000000000 else if x == 0 then 0 else u)
  | .string s | .stringName s | .nodePath s => hash s
  | .some x => mixHash 1 (keyHash x)
  | .ok x => mixHash 2 (keyHash x)
  | .err x => mixHash 3 (keyHash x)
  | .parts _ xs | .fields _ xs | .array _ xs => hashItems 0 xs
  | .dict _ ps => hashPairs 0 ps
  | .resource i => hash i
  | .object i => hash i
  | _ => 0

def hashItems (acc : UInt64) : Values → UInt64
  | [] => acc
  | x :: xs => hashItems (mixHash acc (keyHash x)) xs

def hashPairs (acc : UInt64) : Entries → UInt64
  | [] => acc
  | (k, v) :: ps => hashPairs (acc + mixHash (keyHash k) (keyHash v)) ps
end

abbrev Buckets := Std.HashMap UInt64 Entries

def groupEntries (ps : Entries) : Buckets :=
  ps.foldl (fun bs p =>
    let h := mixHash (keyHash p.1) (keyHash p.2)
    bs.insert h (p :: bs.getD h [])) {}

/-- Delete one matching occurrence. On complete values equality is an equivalence on
the reflexive values; a non-reflexive value (NaN) has no match. Thus two candidates
for the same pair are interchangeable. This also covers repeated keys in bare tables. -/
def consume (fitsPair : V → V → Bool) (ys : Entries) : Option Entries :=
  let i := ys.findIdx fun (k, v) => fitsPair k v
  if i < ys.length then some (ys.eraseIdx i) else none

mutual
def cmp (key : Bool) (x y : V) : Except Stop Order := do
  let o := atom key (← head x) (← head y)
  if o != .eq then return o
  match x with
  | .some a | .ok a | .err a => cmp key a (payload y)
  | .array _ xs | .fields _ xs | .parts _ xs => lex key xs (items y)
  | .dict _ xs =>
    let ys := entries y
    if xs.length != ys.length then .ok .unordered
    else if pairsReady xs && pairsReady ys then .ok (if matchPairs key xs (groupEntries ys) then .eq else .unordered)
    else .error .later
  | _ => return .eq

def lex (key : Bool) : Values → Values → Except Stop Order
  | [], [] => .ok .eq
  | [], _ :: _ => .ok .lt
  | _ :: _, [] => .ok .gt
  | x :: xs, y :: ys => do
    let o ← cmp key x y
    if o == .eq then lex key xs ys else return o

def matchPairs (key : Bool) : Entries → Buckets → Bool
  | [], _ => true
  | (k, v) :: xs, buckets =>
    let h := mixHash (keyHash k) (keyHash v)
    let fitsPair := fun l w => (cmp true k l).toOption == some .eq && (cmp key v w).toOption == some .eq
    match consume fitsPair (buckets.getD h []) with
    | none => false
    | some rest => matchPairs key xs (buckets.insert h rest)
end

def comparison (op : String) (x y : V) : Answer := do
  let o ← cmp false x y
  give (.bool (test op o))

/-- Expose the implicit tag for comparison with a typed optional. -/
def withTags : Ty → V → V
  | .option t, .some v => .some (withTags t v)
  | .variant, .none => .none
  | .variant, v => .some v
  | _, v => v

def align : Nat → V → V
  | 0, v => v
  | n + 1, v => .some (align n v)

def equalAt (a b : Ty) (x y : V) : Except Stop Bool :=
  let (m, n) := (a.layerCount, b.layerCount)
  go (max m n) a.peel.2 b.peel.2 (align (n - m) (withTags a x)) (align (m - n) (withTags b y))
where
  go : Nat → Ty → Ty → V → V → Except Stop Bool
    | n + 1, s, t, .some x, .some y => go n s t x y
    | 0, s, t, x, y => do
      if s == .variant || t == .variant || s == .builtin .bareArray || t == .builtin .bareArray ||
          s == .builtin .bareDict || t == .builtin .bareDict then
        match native x, native y with
        | .int i, .float f | .float f, .int i => return a != .variant && mixed i (.ofBits f) == .eq
        | u, v => return (← cmp false u v) == .eq
      match x, y with
      | .int i, .float f | .enum_ _ i, .float f | .float f, .int i | .float f, .enum_ _ i =>
        return mixed i (.ofBits f) == .eq
      | .enum_ _ i, .int j | .int i, .enum_ _ j => return i == j
      | _, _ => return (← cmp false x y) == .eq
    | _, _, _, x, y => do return (← cmp false x y) == .eq

/-- Godot 6b1d992, core/variant/variant.h:96-143. -/
def kindId : Builtin → Int64
  | .bool => 1 | .int => 2 | .float => 3 | .string => 4
  | .vector2 => 5 | .vector2i => 6 | .rect2 => 7 | .rect2i => 8
  | .vector3 => 9 | .vector3i => 10 | .transform2D => 11 | .vector4 => 12 | .vector4i => 13
  | .plane => 14 | .quaternion => 15 | .aabb => 16 | .basis => 17 | .transform3D => 18
  | .projection => 19 | .color => 20 | .stringName => 21 | .nodePath => 22 | .rid => 23
  | .bareCallable => 25 | .bareSignal => 26 | .bareDict => 27 | .bareArray => 28
  | .packedByteArray => 29 | .packedInt32Array => 30 | .packedInt64Array => 31
  | .packedFloat32Array => 32 | .packedFloat64Array => 33 | .packedStringArray => 34
  | .packedVector2Array => 35 | .packedVector3Array => 36 | .packedColorArray => 37 | .packedVector4Array => 38

def kind : V → Int64
  | .none => 0 | .bool _ => 1 | .int _ | .enum_ .. => 2 | .float _ => 3
  | .string _ => 4 | .stringName _ => 21 | .nodePath _ => 22
  | .parts b _ | .value b => kindId b
  | .dict .. => 27 | .array .. => 28
  | _ => 24

/-- Check a freshly built value by its outer length alone. -/
def bounded (_name : Lean.Name) (v : V) : Answer :=
  match v with
  | .later => .error .later
  | .array _ xs | .parts _ xs =>
    if xs.length > limit then .error .later else give v
  | .dict _ ps => if ps.length > limit then .error .later else give v
  | .string s | .stringName s | .nodePath s => if s.length > limit then .error .later else give v
  | _ => give v

inductive Construct where
  | identity | some | none | ok | err | fields (id : DeclId) | native | isNil | kind
  | asNumber (b : Builtin)
  | array | dict | parts (b : Builtin) | copy | writable | freeze | admitted | preload (t : Ty)
  /-- What it makes depends on the type put in for a type parameter. -/
  | open_

def construct (name : Lean.Name) (s : Ty) (op : Construct) (vs : Values) : Answer :=
  let v := arg vs 0
  match op with
  | .identity => give v
  | .writable => give (.bool false)
  | .freeze => give .none v
  | .admitted => give (arg vs 1)
  | .some => give (.some v)
  | .none => give .none
  | .ok => give (.ok v)
  | .err => give (.err v)
  | .fields d => give (.fields d vs)
  | .native => bounded name (nativeAs s v)
  | .copy => bounded name v
  | .isNil => do give (.bool ((← head v) == .none))
  | .kind => do give (.int (kind (← head v)))
  | .asNumber b => do give (if kind (← head v) == kindId b then .some v else .none)
  | .array => bounded name (.array none vs)
  | .dict => give (.dict none [])
  | .parts t => bounded name (.parts t vs)
  | .preload t => match v with
    | .string path => give (.preload t path)
    | _ => .error .later
  | .open_ => .error .later

/-! ## Sequences

Storage rows receive indices after indexFrom. Only the library entries (get, item,
pop, slice) and text.at do that conversion for themselves. -/

def intArg : V → Except Stop Int
  | .int i => .ok i.toInt
  | _ => .error .later

def vecInt (b : Builtin) : Bool := b == .rect2i || Builtin.ints.contains b

def vector (b : Builtin) : Bool := Builtin.floats.contains b || Builtin.ints.contains b

def pointType : Builtin → Builtin
  | .rect2i => .vector2i
  | .aabb => .vector3
  | _ => .vector2

def zero (b : Builtin) : V :=
  let axis (t : Builtin) (i : Nat) := ConstVal.parts t ((List.range (Front.storedMembers t).length).map fun j =>
    flt (if j == i then 1 else 0))
  let basis := ConstVal.parts .basis ((List.range 3).map (axis .vector3))
  match b with
  | .color | .quaternion => axis b 3
  | .basis => basis
  | .transform3D => .parts b [basis, axis .vector3 3]
  | .transform2D => .parts b ((List.range 3).map (axis .vector2))
  | .projection => .parts b ((List.range 4).map (axis .vector4))
  | .plane => .parts b [axis .vector3 3, flt 0]
  | .rect2 | .rect2i | .aabb =>
    let t := pointType b
    let z := if b == .rect2i then num 0 else flt 0
    .parts b (List.replicate 2 (.parts t (List.replicate (Front.storedMembers t).length z)))
  | _ => .parts b (List.replicate (Front.storedMembers b).length (if vecInt b then num 0 else flt 0))

def defaultValue (domain : Domain) (name : Lean.Name) : Ty → Except Stop V
  | .variant | .option _ => .ok .none
  | .builtin .bool => .ok (.bool false)
  | .builtin .int => .ok (num 0)
  | .builtin .float => .ok (flt 0)
  | .builtin .string => .ok (.string "")
  | .builtin .stringName => .ok (.stringName "")
  | .builtin .nodePath => .ok (.nodePath "")
  | .array _ | .builtin .bareArray => .ok (.array none [])
  | .dict .. | .builtin .bareDict => .ok (.dict none [])
  | .builtin b => .ok (zero b)
  | .enum_ e [] => checkedNumber domain e 0 "NoDefault"
  | .struct_ .. | .enum_ .. | .param _ => .error (.missing name)
  | _ => .error (.fails "NoDefault")

def element : Ty → Ty
  | .array t => t
  | .builtin b => (b.elem?.map TyN.builtin).getD .variant
  | _ => .variant

def cut (b : Builtin) (x : V) : V :=
  match x with
  | .int n => match b with
    | .packedByteArray => .int (n.toUInt64 &&& 255).toInt64
    | .packedInt32Array | .vector2i | .vector3i | .vector4i => narrow n
    | _ => x
  | .float u => match b with
    | .packedFloat32Array | .vector2 | .vector3 | .vector4 | .color => calculated [x] (Float.ofBits u).toFloat32.toFloat
    | _ => x
  | _ => x

def seqType : V → Builtin
  | .parts b _ => b
  | _ => .bareArray

def seqVal (b : Builtin) (xs : Values) : V :=
  if b == .bareArray then .array none xs else .parts b xs

def save (_name : Lean.Name) (b : Builtin) (xs : Values) (result : Option V := none) : Answer :=
  if xs.length > limit then .error .later
  else match result with
    | none => give (seqVal b xs)
    | some v => give v (seqVal b xs)

def sized (domain : Domain) (name : Lean.Name) (b : Builtin) (t : Ty) (xs : Values) (n : Int) : Answer := do
  if n < 0 then throw (.fails "ResizeNegative")
  if n > limit then throw .later
  let val := if b == .bareArray then ConstVal.none else num 0
  if n.toNat ≤ xs.length then save name b (xs.take n.toNat) (some val)
  else
    let z ← defaultValue domain name t
    save name b (xs ++ List.replicate (n.toNat - xs.length) z) (some val)

def relative (n : Nat) (i : Int) : Int := if i < 0 then n + i else i

def stride (xs : Values) (step : Nat) : Values :=
  xs.zipIdx.filterMap fun (x, i) => if i % step == 0 then some x else none

def slice (xs : Values) (i j step : Int) : Values :=
  let n := xs.length
  let bound (k : Int) := if step < 0 then (n - 1 : Int) - relative n k else relative n k
  let a := (bound i).toNat
  let b := (bound j).toNat
  stride (((if step < 0 then xs.reverse else xs).take b).drop a) step.natAbs

inductive Access where
  | read | get | item | pop | remove | insert | write | withAxis
  deriving DecidableEq

def access (name : Lean.Name) (b : Builtin) (op : Access) (xs : Values) (i : Int) (v : V) : Answer :=
  let j := if op == .get || op == .item || op == .pop then relative xs.length i else i
  let k := j.toNat
  let packed := b != .bareArray
  if op == .insert && 0 ≤ j && k ≤ xs.length then
    save name b (xs.take k ++ cut b v :: xs.drop k) (some (if packed then num 0 else .none))
  else if j < 0 || k ≥ xs.length then
    match op with
    | .get => give .none
    | .pop => give .none (seqVal b xs)
    | .item => .error (.fails "EmptyContainer")
    | _ => .error (.fails "IndexOutOfRange")
  else
    let x := arg xs k
    match op with
    | .read | .item => give x
    | .get => give (.some x)
    | .pop => save name b (xs.take k ++ xs.drop (k + 1)) (some (.some x))
    | .remove => save name b (xs.take k ++ xs.drop (k + 1)) (some (if packed then .none else x))
    | .write => save name b (xs.set k (cut b v)) (some .none)
    | .withAxis => save name b (xs.set k (cut b v))
    | .insert => .error (.fails "IndexOutOfRange")

inductive SeqOp where
  | size | copy | concat | append | swap | push | reverse | fill | resize | slice | packedSlice
  | atIdx (op : Access)
  | member (index : Nat) (write : Bool)

def sequence (domain : Domain) (name : Lean.Name) (t : Ty) (op : SeqOp) (vs : Values) : Answer := do
  let a := arg vs 0
  let v := arg vs 1
  let outer ← head a
  let b := seqType outer
  let xs := items a
  match op with
  | .size => give (num (match outer with | .string s => s.length | _ => xs.length))
  | .copy => bounded name a
  | .concat | .append | .swap =>
    let _ ← head v
    match op with
    | .concat => save name b (xs ++ items v)
    | .append => save name b (xs ++ items v) (some .none)
    | _ => save name b (items v) (some (seqVal b xs))
  | .push => save name b (xs ++ [cut b v]) (some (if b == .bareArray then .none else .bool true))
  | .reverse => save name b xs.reverse (some .none)
  | .fill => save name b (List.replicate xs.length v) (some .none)
  | .resize => sized domain name b (element t) xs (← intArg v)
  | .slice | .packedSlice =>
    let i ← intArg v
    let j ← intArg (arg vs 2)
    let step ← match op with | .packedSlice => pure 1 | _ => intArg (arg vs 3)
    if step == 0 then throw (.fails "StepZero")
    let part := slice xs i j step
    match a with
    | .array tag _ => bounded name (.array tag part)
    | _ => save name b part
  | .atIdx k => access name b k xs (← intArg v) (arg vs 2)
  | .member i write => if write then give (seqVal b (xs.set i (cut b v))) else give (arg xs i)

def range (_name : Lean.Name) : Values → Answer
  | [.int x, .int y, .int z] =>
    if z == 0 then .error (.fails "StepZero") else
    let d := if z > 0 then y.toInt - x.toInt else x.toInt - y.toInt
    let n := (d.toNat + z.toInt.natAbs - 1) / z.toInt.natAbs
    if n > limit then .error .later
    else give (.array none ((List.range n).map fun i => num (x.toInt + (i : Nat) * z.toInt)))
  | _ => .error .later

/-! ## Math values (§4.4.1) -/

def realPart : V → Float32
  | .float u => (Float.ofBits u).toFloat32
  | .int n => n.toFloat32
  | _ => 0

def asSingle (x : V) : V := calculated [x] (realPart x).toFloat

def intPart : V → Int64
  | .int n => n
  | .float u => (Float.ofBits u).toInt64
  | _ => 0

def makeVector (b : Builtin) (xs : Values) : V :=
  .parts b (xs.map fun x =>
    if !vecInt b then asSingle x else
    match x with
    | .float bits =>
      let f := Float.ofBits bits
      .int (if -2147483648.0 ≤ f && f < 2147483648.0 then f.toInt64 else -2147483648)
    | _ => narrow (intPart x))

def makeMath (b : Builtin) (vs : Values) : Except Stop V :=
  match b, vs with
  | _, [] => .ok (zero b)
  | .projection, [.parts .transform3D [.parts .basis cols, o]] =>
    let extend (v last : V) := ConstVal.parts .vector4 (items v ++ [last])
    .ok (.parts b (cols.map (extend · (flt 0)) ++ [extend o (flt 1)]))
  | .transform3D, [.parts .projection [x, y, z, w]] =>
    let drop (v : V) := ConstVal.parts .vector3 ((items v).take 3)
    .ok (.parts b [.parts .basis ([x,y,z].map drop), drop w])
  | .plane, [v@(.parts .vector3 _)] => .ok (.parts b [v, flt 0])
  | _, [.parts c xs] =>
    if b == c then .ok (.parts b xs)
    else if vector b && vector c then .ok (makeVector b xs)
    else if b == .rect2 || b == .rect2i then .ok (.parts b (xs.map fun x => makeVector (pointType b) (items x)))
    else .error .later
  | .rect2, [x, y, w, h] | .rect2i, [x, y, w, h] =>
    .ok (.parts b [makeVector (pointType b) [x, y], makeVector (pointType b) [w, h]])
  | .rect2, _ | .rect2i, _ | .aabb, _ | .projection, _ | .basis, [_,_,_] | .transform2D, [_,_,_]
  | .transform3D, [_,_] => .ok (.parts b vs)
  | .transform3D, [x,y,z,o] => .ok (.parts b [.parts .basis [x,y,z], o])
  | .plane, [v, d@(.float _)] => .ok (.parts b [v, asSingle d])
  | .plane, [x,y,z,d] => .ok (.parts b [makeVector .vector3 [x,y,z], asSingle d])
  | .quaternion, [_,_,_,_] => .ok (makeVector b vs)
  | .color, [.parts .color xs, a] => .ok (.parts .color (xs.set 3 (cut .color a)))
  | .color, [r,g,b] => .ok (makeVector .color [r,g,b,flt 1])
  | .color, [_,_,_,_] => .ok (makeVector b vs)
  | _, _ => if vector b then .ok (makeVector b vs) else .error .later

def component (op : String) (b : Builtin) (x y : V) : V :=
  if vecInt b then
    let a := intPart x
    let d := intPart y
    -- Keep the full scalar divisor, even though the quotient is stored in 32 bits.
    narrow (match op with
      | "add" => a + d | "sub" => a - d | "mul" => a * d | "div" => a / d
      | "mod" => a % d | _ => -a)
  else
    let a := realPart x
    let d := realPart y
    -- Godot 6b1d992, core/math/color.h:381-387.
    if let ("neg", .float u) := (op, x) then
      if b == .color then calculated [x] (1 - a).toFloat else negated u
    else calculated [x, y] (match op with
      | "add" => a + d | "sub" => a - d | "mul" => a * d | "div" => a / d
      | _ => -a).toFloat

def arithmetic (op : String) (b : Builtin) (x y : V) : V :=
  let n := (Front.storedMembers b).length
  let expand (v : V) := match v with
    | .parts _ xs => xs
    | _ => List.replicate n v
  .parts b ((expand x).zipWith (component op b) (expand y))

def nonzero : V → Bool
  | .parts _ xs => xs.all fun v => intPart v != 0
  | .int n => Ops.divisorOk n
  | _ => true

/-- Godot 6b1d992, core/math/color.cpp:136-233 and core/math/color.h:232-243. -/
def hsv (r g b : Float32) : Float32 × Float32 × Float32 :=
  let v := max (max r g) b
  let d := v - min (min r g) b
  let h := if d == 0 then 0 else
    (if r == v then (g - b) / d else if g == v then 2 + (b - r) / d else 4 + (r - g) / d) / 6
  (if h < 0 then h + 1 else h, if v == 0 then 0 else d / v, v)

def rgb (h s v : Float32) (alpha : V) : V :=
  let color (r g b : Float32) := ConstVal.parts .color [single r, single g, single b, alpha]
  if s == 0 then color v v v else
  let x := h * 6
  let x := x - (if x < 0 then (x / 6).ceil else (x / 6).floor) * 6
  let f := x - x.floor
  let p := v * (1 - s)
  let q := v * (1 - s * f)
  let t := v * (1 - s * (1 - f))
  match x.floor.toInt32.toInt with
  | 0 => color v t p | 1 => color q v p | 2 => color p v t
  | 3 => color p q v | 4 => color t p v | _ => color v p q

namespace OkHsl

/- Color.ok_hsl_* and their setters. Godot 6b1d992, core/math/color.cpp:236-247,498-533,
   core/math/color.h:244-246. Adapted from thirdparty/misc/ok_color.h:55-268,401-592.

Copyright(c) 2021 Björn Ottosson

Permission is hereby granted, free of charge, to any person obtaining a copy of
this software and associated documentation files (the "Software"), to deal in
the Software without restriction, including without limitation the rights to
use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
of the Software, and to permit persons to whom the Software is furnished to do
so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE. -/

abbrev F := Float32
abbrev Triple := F × F × F

def linear (x : F) : F :=
  if 0.04045 < x then ((x + 0.055) / 1.055).pow 2.4 else x / 12.92

def srgb (x : F) : F :=
  if x ≤ 0.0031308 then 12.92 * x else 1.055 * x.pow 0.41666667 - 0.055

def lab (r g b : F) : Triple :=
  let l := (0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b).cbrt
  let m := (0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b).cbrt
  let s := (0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b).cbrt
  (0.2104542553 * l + 0.7936177850 * m - 0.0040720468 * s,
   1.9779984951 * l - 2.4285922050 * m + 0.4505937099 * s,
   0.0259040371 * l + 0.7827717662 * m - 0.8086757660 * s)

def channels (l m s : F) : Triple :=
  (4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s,
   -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s,
   -0.0041960863 * l - 0.7034186147 * m + 1.7076147010 * s)

def cube (x : F) := x * x * x

def linearRgb (light a b : F) : Triple :=
  channels (cube (light + 0.3963377774 * a + 0.2158037573 * b))
    (cube (light - 0.1055613458 * a - 0.0638541728 * b))
    (cube (light - 0.0894841775 * a - 1.2914855480 * b))

/-- Channel values and their first two derivatives along a ray of constant lightness. -/
def derivatives (a b light c : F) : Triple × Triple × Triple :=
  let u := 0.3963377774 * a + 0.2158037573 * b
  let v := -0.1055613458 * a - 0.0638541728 * b
  let w := -0.0894841775 * a - 1.2914855480 * b
  let l := light + c * u
  let m := light + c * v
  let s := light + c * w
  (channels (cube l) (cube m) (cube s),
   channels (3*u*l*l) (3*v*m*m) (3*w*s*s),
   channels (6*u*u*l) (6*v*v*m) (6*w*w*s))

def cusp (a b : F) : F × F :=
  let (sat, select) : F × (Triple → F) :=
    if -1.88170328*a - 0.80936493*b > 1 then
      (1.19086277 + 1.76576728*a + 0.59662641*b + 0.75515197*a*a + 0.56771245*a*b, (·.1))
    else if 1.81444104*a - 1.19445276*b > 1 then
      (0.73956515 - 0.45954404*a + 0.08285427*b + 0.12541070*a*a + 0.14503204*a*b, (·.2.1))
    else
      (1.35733652 - 0.00915799*a - 1.15130210*b - 0.50559606*a*a + 0.00692167*a*b, (·.2.2))
  let (x, y, z) := derivatives a b 1 sat
  let f := select x
  let d := select y
  let sat := sat - f*d / (d*d - 0.5*f*select z)
  let (r, g, blue) := linearRgb 1 (sat*a) (sat*b)
  let light := (1 / max (max r g) blue).cbrt
  (light, light * sat)

def upperStep (x d dd : F) : F :=
  let f := x - 1
  let u := d / (d*d - 0.5*f*dd)
  if u ≥ 0 then -f*u else Float32.ofBits 0x7f7fffff

def boundary (a b light l c : F) : F :=
  if light ≤ l then c * light / l else
  let t := c*(light - 1) / (l - 1)
  let ((r,g,z),(dr,dg,dz),(rr,gg,zz)) := derivatives a b (light*(1-t) + t*light) t
  t + min (upperStep r dr rr) (min (upperStep g dg gg) (upperStep z dz zz))

def chromas (light a b : F) : Triple :=
  let (l,c) := cusp a b
  let high := boundary a b light l c
  let k := high / min (light*(c/l)) ((1-light)*(c/(1-l)))
  let s := 0.11516993 + 1 / (7.44778970 + 4.15901240*b + a*(-2.19557347 + 1.75198401*b
    + a*(-2.13704948 - 10.02301043*b + a*(-4.24894561 + 5.38770819*b + 4.69891013*a))))
  let t := 0.11239642 + 1 / (1.61320320 - 0.68124379*b + a*(0.40370612 + 0.90148123*b
    + a*(-0.27087943 + 0.61223990*b + a*(0.00299215 - 0.45399568*b - 0.14661872*a))))
  let x := light*s
  let y := (1-light)*t
  let mid := 0.9*k*(1 / (1/(x*x*x*x) + 1/(y*y*y*y))).sqrt.sqrt
  let p := light*0.4
  let q := (1-light)*0.8
  ((1 / (1/(p*p) + 1/(q*q))).sqrt, mid, high)

def curve (low mid high : F) (first : Bool) : Triple :=
  if first then
    let k := 0.8 * low
    (0, k, 1 - k/mid)
  else
    let k := (1-0.8)*mid*mid*1.25*1.25/low
    (mid, k, 1 - k/(high-mid))

def pi : F := Float32.ofBits 0x40490fdb
def toeScale : F := (1+0.206)/(1+0.03)
def clean (x : F) := if x.isNaN then (0 : F) else x

def get (r g b : F) : Triple :=
  if r == 0 && g == 0 && b == 0 then (0,0,0) else
  let (l,u,v) := lab (linear r) (linear g) (linear b)
  let c := (u*u + v*v).sqrt
  let (low,mid,high) := chromas l (u/c) (v/c)
  let (base,k,d) := curve low mid high (c < mid)
  let t := (c-base)/(k + d*(c-base))
  let p := toeScale*l - 0.206
  (clean (0.5 + 0.5 * Float32.atan2 (-v) (-u) / pi),
   clean (if c < mid then t*0.8 else 0.8 + (1-0.8)*t),
   clean (0.5 * (p + (p*p + 4*0.03*toeScale*l).sqrt)))

def set (h s light alpha : F) : V :=
  let clamp (x : F) := single (min 1 (max 0 x))
  let color (r g b : F) := ConstVal.parts .color [clamp r, clamp g, clamp b, clamp alpha]
  if light == 1 || light == 0 then color light light light else
  let l := (light*light + 0.206*light) / (toeScale*(light+0.03))
  let a := (2*pi*h).cos
  let b := (2*pi*h).sin
  let (low,mid,high) := chromas l a b
  let (base,k,d) := curve low mid high (s < 0.8)
  let t := if s < 0.8 then 1.25*s else (s-0.8)/(1-0.8)
  let c := base + t*k/(1-d*t)
  let (r,g,blue) := linearRgb l (c*a) (c*b)
  color (srgb r) (srgb g) (srgb blue)

end OkHsl

def colorMember (op : String) (xs : Values) (val : V) : Answer :=
  let write := op.startsWith "with_"
  let field := if write then (op.drop 5).toString else op
  if field.startsWith "ok_hsl_" then
    let (h, s, l) := OkHsl.get (realPart (arg xs 0)) (realPart (arg xs 1)) (realPart (arg xs 2))
    if write then
      give (OkHsl.set (if field == "ok_hsl_h" then realPart val else h) (if field == "ok_hsl_s" then realPart val else s)
        (if field == "ok_hsl_l" then realPart val else l) (realPart (arg xs 3)))
    else give (single (if field == "ok_hsl_h" then h else if field == "ok_hsl_s" then s else l))
  else if field.endsWith "8" then
    let i := (Front.storedMembers .color).idxOf (field.take 1).toString
    if write then
      let n := min 255 (max 0 (intPart val).toInt32)
      give (.parts .color (xs.set i (single (n.toFloat32 / 255))))
    else give (.int (min 255 (max 0 (realPart (arg xs i) * 255).round.toInt64)))
  else
    let (h, s, v) := hsv (realPart (arg xs 0)) (realPart (arg xs 1)) (realPart (arg xs 2))
    if write then
      give (rgb (if field == "h" then realPart val else h) (if field == "s" then realPart val else s)
        (if field == "v" then realPart val else v) (arg xs 3))
    else give (single (if field == "h" then h else if field == "s" then s else v))

namespace MathValue

abbrev Vec := List Float32
abbrev Matrix := List Vec

def vec (x : V) := (items x).map realPart
def point (t : Builtin) (v : Vec) := ConstVal.parts t (v.map single)
def column (m : Matrix) (i : Nat) := m[i]?.getD []
def coord (v : Vec) (i : Nat) := v[i]?.getD 0

def add (x y : Vec) := x.zipWith (· + ·) y
def sub (x y : Vec) := x.zipWith (· - ·) y
def scale (x : Vec) (s : Float32) := x.map (· * s)
def dot (x y : Vec) : Float32 :=
  match x.zipWith (· * ·) y with
  | [] => 0
  | a :: rest => rest.foldl (· + ·) a

def cross (x y : Vec) : Vec :=
  [0,1,2].map fun i =>
    let j := (i+1)%3
    let k := (i+2)%3
    coord x j * coord y k - coord x k * coord y j

def unit (x : Vec) : Vec :=
  let n := (dot x x).sqrt
  if n == 0 || !x.all (·.isFinite) then x.map fun _ => 0 else x.map (· / n)

def transpose (m : Matrix) : Matrix := (List.range m.length).map fun i => m.map (coord · i)
def apply (m : Matrix) (v : Vec) : Vec := (transpose m).map (dot · v)

/-- Basis::invert checks for this singularity only with MATH_CHECKS
(6b1d992 core/math/basis.cpp:39-53). -/
def inverse (m : Matrix) : Except Stop Matrix := do
  let rows := transpose m
  let x := column rows 0
  let y := column rows 1
  let z := column rows 2
  let a := cross y z
  let d := dot x a
  if d == 0 then throw .later
  return [a, cross z x, cross x y].map (scale · (1 / d))

def quat (x y : Vec) : Vec :=
  let a := coord x 3
  let b := coord y 3
  let xyz := [0,1,2].map fun i =>
    let j := (i+1)%3
    let k := (i+2)%3
    a * coord y i + coord x i * b + coord x j * coord y k - coord x k * coord y j
  xyz ++ [(x.take 3 |>.zipWith (· * ·) y).foldl (· - ·) (a*b)]

/-- MATH_CHECKS changes both the result and the diagnostics. Let the target decide
outside the rotation domain (6b1d992 core/math/quaternion.h:97-108,
quaternion.cpp:78-85,132-136, basis.cpp:113-119,130-132,715-717). -/
def nearUnit (n : Float32) : Bool := (n - 1).abs < 0.001

def determinant (m : Matrix) := dot (column m 0) (cross (column m 1) (column m 2))

def isRotation (m : Matrix) : Bool :=
  let x := column m 0
  let y := column m 1
  let z := column m 2
  let n := dot x x
  let eps : Float32 := 0.00001
  let same (v : Vec) := (n - dot v v).abs < max eps (eps * n)
  nearUnit (determinant m) && same y && same z &&
    (dot x y).abs < eps && (dot x z).abs < eps && (dot y z).abs < eps

def rotate (q v : Vec) (back : Bool) : Except Stop Vec := do
  unless nearUnit (dot q q) do throw .later
  let u := if back then (q.take 3).map (-·) else q.take 3
  let uv := cross u v
  return add v (scale (add (scale uv (coord q 3)) (cross u uv)) 2)

def slerp (x y : Vec) (w : Float32) : Except Stop Vec := do
  unless nearUnit (dot x x) && nearUnit (dot y y) do throw .later
  let c := dot x y
  let y := if c < 0 then y.map (-·) else y
  let (a,b) := if 1 - c.abs > 0.00001 then
      let angle := c.abs.acos
      ((((1 - w.toFloat) * angle.toFloat).sin / angle.sin.toFloat).toFloat32, (w * angle).sin / angle.sin)
    else (1-w, w)
  return add (scale x a) (scale y b)

def axes (x : V) : Matrix × Vec :=
  match x with
  | .parts .transform3D [m,o] => ((items m).map vec, vec o)
  | .parts .transform2D [a,b,o] => ([vec a, vec b], vec o)
  | _ => ((items x).map vec, [])

def matrix (t : Builtin) (m : Matrix) (o : Vec) : V :=
  let basis := ConstVal.parts .basis (m.map (point .vector3))
  match t with
  | .transform3D => .parts t [basis, point .vector3 o]
  | .transform2D => .parts t ((m ++ [o]).map (point .vector2))
  | .projection => .parts t (m.map (point .vector4))
  | _ => basis

/-- Godot 6b1d992, core/math/basis.cpp:56-72,400-411,715-747,829-838,911-921. -/
def rotation (q : Vec) : Matrix :=
  let x := coord q 0
  let y := coord q 1
  let z := coord q 2
  let w := coord q 3
  let s := 2 / dot q q
  let a := x*s
  let b := y*s
  let c := z*s
  [[1-(y*b + z*c), x*b + w*c, x*c - w*b],
   [x*b - w*c, 1-(x*a + z*c), y*c + w*a],
   [x*c + w*b, y*c - w*a, 1-(x*a + y*b)]]

def quaternion (m : Matrix) : Except Stop Vec := do
  unless isRotation m do throw .later
  let a (i j : Nat) := coord (column m j) i
  let trace := a 0 0 + a 1 1 + a 2 2
  if trace > 0 then
    let root := (trace+1).sqrt
    let s := 0.5/root
    return [(a 2 1-a 1 2)*s, (a 0 2-a 2 0)*s, (a 1 0-a 0 1)*s, root*0.5]
  else
    let i := [1,2].foldl (fun i j => if a i i < a j j then j else i) 0
    let j := (i+1)%3
    let k := (i+2)%3
    let root := (a i i - a j j - a k k + 1).sqrt
    let s := 0.5/root
    let q := [0,0,0,(a k j - a j k)*s]
    return ((q.set i (root*0.5)).set j ((a j i + a i j)*s)).set k ((a k i + a i k)*s)

def sign (x : Float32) : Float32 := if x < 0 then -1 else if x > 0 then 1 else 0
def length (v : Vec) := (dot v v).sqrt
def orientation (m : Matrix) := sign (determinant m)

def frame (m : Matrix) : Except Stop (Vec × Vec) := do
  let x := unit (column m 0)
  let v := column m 1
  let y := unit (sub v (scale x (dot x v)))
  let v := column m 2
  let z := unit (sub (sub v (scale x (dot x v))) (scale y (dot y v)))
  let axes := [x,y,z]
  let axes := if orientation axes < 0 then axes.map (scale · (-1)) else axes
  return (← quaternion axes, scale (m.map length) (orientation m))

def flat (m : Matrix) : Float32 × Float32 × Vec :=
  let x := column m 0
  let y := column m 1
  let det := sign (coord x 0 * coord y 1 - coord x 1 * coord y 0)
  let cos := dot (unit x) (scale (unit y) det)
  (Float32.atan2 (coord x 1) (coord x 0), (min 1 (max (-1) cos)).acos - OkHsl.pi*0.5, [length x, det * length y])

/-- The angles returned by atan2 span at most one turn (math_funcs.h:509-518). -/
def angle (x y w : Float32) : Float32 :=
  let tau := 2 * OkHsl.pi
  let reduce (x : Float32) := if x.abs < tau then x else x - sign x * tau
  let d := reduce (y-x)
  x + (reduce (2*d) - d)*w

def interpolate (x y : V) (w : Float32) : Except Stop V := do
  let mix (x y : Vec) := add x (scale (sub y x) w)
  let (a,p) := axes x
  let (b,q) := axes y
  match seqType x with
  | .quaternion => return point .quaternion (← slerp (vec x) (vec y) w)
  | .basis =>
    let m := rotation (← slerp (← quaternion a) (← quaternion b) w)
    let lengths (v : Matrix) := (transpose v).map length
    let scales := mix (lengths a) (lengths b)
    return matrix .basis (m.map (fun col => col.zipWith (· * ·) scales)) []
  | .transform2D =>
    let (r,k,s) := flat a
    let (u,h,t) := flat b
    let rot := angle r u w
    let skew := rot + angle k h w
    let size := mix s t
    return matrix .transform2D [scale [rot.cos, rot.sin] (coord size 0), scale [-skew.sin, skew.cos] (coord size 1)] (mix p q)
  | _ =>
    let (r,s) ← frame a
    let (u,t) ← frame b
    let rot ← slerp r u w
    let m := rotation (scale rot (1/length rot))
    let diagonal := (mix s t).zipIdx.map fun (v,i) => ([0,0,0] : Vec).set i v
    return matrix .transform3D (diagonal.map (apply m)) (mix p q)

def move (m : Matrix) (o : Vec) (back : Bool) (x : Vec) : Vec :=
  if back then m.map (dot · (if o.isEmpty then x else sub x o))
  else if o.isEmpty then apply m x else add (apply m x) o

def plane (m : Matrix) (o : Vec) (back : Bool) (n : Vec) (d : Float32) : Except Stop V := do
  let inv ← inverse m
  let v := unit (apply (transpose (if back then m else inv)) n)
  let p := scale n d
  let p := if back then add (apply inv p) (apply inv (o.map (-·))) else move m o false p
  return .parts .plane [point .vector3 v, single (dot v p)]

/-- The forward box uses intervals in 3D and the four translated corners in 2D.
Godot 6b1d992, core/math/transform_3d.h:177-309, transform_2d.h:214-270. -/
def box (b : Builtin) (m : Matrix) (o : Vec) (back : Bool) (p s : Vec) : V :=
  let make (pos size : Vec) := ConstVal.parts b [point (pointType b) pos, point (pointType b) size]
  let high := add p s
  if !back && b == .aabb then
    let (lo,hi) := (List.range 3).foldl (init := (o,o)) fun (lo,hi) i =>
      let x := scale (column m i) (coord p i)
      let y := scale (column m i) (coord high i)
      (add lo (x.zipWith (fun e f => if e < f then e else f) y), add hi (x.zipWith (fun e f => if e < f then f else e) y))
    make lo (sub hi lo)
  else
    let corners := if back then
        let masks := if b == .rect2 then [0,2,3,1] else [7,3,5,1,6,2,4,0]
        masks.map fun k => move m o true (p.zipIdx.map fun (a,i) => if k.testBit i then coord high i else a)
      else
        let a := move m o false p
        let x := scale (column m 0) (coord s 0)
        let y := scale (column m 1) (coord s 1)
        [a, add a x, add a y, add (add a x) y]
    let (lo,size) := corners.drop 1 |>.foldl (init := (column corners 0, o.map fun _ => 0)) fun (lo,size) x =>
      let hi := (add lo size).zipWith (fun a b => if b > a then b else a) x
      let lo := lo.zipWith (fun a b => if b < a then b else a) x
      (lo, sub hi lo)
    make lo size

def linear (t : Builtin) : Bool := [.transform2D, .transform3D, .basis, .projection].contains t

/-- A chain of host operations can create and propagate NaNs of either sign.
Lean's Float32.toBits cannot distinguish them (§4.4.1). -/
def checkedParts (v : V) : Answer :=
  if hasNaN v then .error .later else give v
where
  hasNaN : V → Bool
    | .float u => (Float.ofBits u).isNaN
    | .parts _ xs => xs.any hasNaN
    | _ => false

def product (name : Lean.Name) (op : String) (t : Builtin) (x y : V) : Answer := do
  let a := seqType x
  let b := seqType y
  if op == "neg" && t == .plane then
    let [n,d] := items x | throw (.missing name)
    checkedParts (.parts t [point .vector3 ((vec n).map (-·)), single (-realPart d)])
  else if linear a || linear b then
    let back := !linear a
    let (m,o) := axes (if back then y else x)
    let v := if back then x else y
    match v with
    | .int _ | .float _ =>
      let f (x : Vec) := if op == "mul" then scale x (realPart v) else x.map (· / realPart v)
      checkedParts (matrix t (m.map f) (f o))
    | .parts .plane [n,d] => checkedParts (← plane m o back (vec n) (realPart d))
    | .parts .aabb [p,s] | .parts .rect2 [p,s] => checkedParts (box t m o back (vec p) (vec s))
    | .parts k vs =>
      if linear k then
        let (n,p) := axes v
        checkedParts (matrix t (n.map (apply m)) (move m o false p))
      else if let some item := k.elem? then
        checkedParts (.parts k (vs.map fun v => point item (move m o back (vec v))))
      else checkedParts (point t (move m o back (vec v)))
    | _ => throw (.missing name)
  else if a == .quaternion && b == .quaternion && op == "mul" then checkedParts (point t (quat (vec x) (vec y)))
  else if a == .quaternion && b == .vector3 then checkedParts (point t (← rotate (vec x) (vec y) false))
  else if b == .quaternion && a == .vector3 then checkedParts (point t (← rotate (vec y) (vec x) true))
  else if a == .quaternion && op == "div" then checkedParts (point t (scale (vec x) (1 / realPart y)))
  else give (arithmetic op t x y)

end MathValue

/-- Godot 6b1d992, core/math/math_funcs.h:359-364,655-681 and core/typedefs.h:155-172. -/
def numeric (name : Lean.Name) (op : String) (vs : Values) : Answer := do
  let x := arg vs 0
  let y := arg vs 1
  let z := arg vs 2
  let real (v : V) := match v with | .float bits => Float.ofBits bits | .int n => n.toFloat | _ => 0
  let a := real x
  let b := real y
  let c := real z
  match op with
  | "mini" => give (if intPart x < intPart y then x else y)
  | "maxi" => give (if intPart x > intPart y then x else y)
  | "minf" => give (if a < b then x else y)
  | "maxf" => give (if a > b then x else y)
  | "clampi" => give (if intPart x < intPart y then y else if intPart x > intPart z then z else x)
  | "clampf" => give (if a < b then y else if a > c then z else x)
  | "absi" => give (.int (if intPart x < 0 then -intPart x else intPart x))
  | "absf" => give (calculated vs a.abs)
  | "signi" => give (num (if a < 0 then -1 else if a > 0 then 1 else 0))
  | "signf" => give (flt (if a < 0 then -1 else if a > 0 then 1 else 0))
  | "floorf" => give (calculated vs a.floor)
  | "ceilf" => give (calculated vs a.ceil)
  | "roundf" => give (calculated vs a.round)
  | "slerp" | "interpolate_with" => MathValue.checkedParts (← MathValue.interpolate x y (realPart z))
  | "lerpf" => give (calculated vs (a + (b - a) * c))
  | "wrapi" =>
    let lo := intPart y
    let d := intPart z - lo
    give (.int (if d == 0 then lo else lo + (((intPart x - lo) % d + d) % d)))
  | "wrapf" =>
    let d := c - b
    let v := a - d * ((a - b) / d).floor
    let eps := (0.00001 : Float)
    if d.abs < eps || v == c || (v - c).abs < max eps (eps * v.abs) then give y
    else give (calculated vs v)
  | _ =>
    let .parts t xs := x | throw (.missing name)
    unless vector t || t == .color do throw (.missing name)
    let parts ← xs.zipIdx.mapM fun (p, i) => do
      let q := arg (items y) i
      let upper := arg (items z) i
      let v := real p
      match op with
      | "abs" => return if vecInt t then narrow (if intPart p < 0 then -intPart p else intPart p) else calculated [p] v.abs
      | "sign" =>
        let n : Int64 := if v < 0 then -1 else if v > 0 then 1 else 0
        return if vecInt t then .int n else flt n.toFloat
      | "floor" => return calculated [p] v.floor
      | "ceil" => return calculated [p] v.ceil
      | "round" => return calculated [p] v.round
      | "clamp" => return if v < real q then q else if v > real upper then upper else p
      | "snapped" =>
        let r := snap v (real q)
        return if vecInt t then narrow r.toInt64 else calculated [p,q] r.toFloat32.toFloat
      | "lerp" => return calculated [p,q,z] (realPart p + (realPart q - realPart p) * realPart z).toFloat
      | _ => throw (.missing name)
    give (.parts t parts)

def math (name : Lean.Name) (op : String) (r : Ty) (vs : Values) : Answer := do
  let x := arg vs 0
  let y := arg vs 1
  match op with
  | "new" =>
    let .builtin b := r | throw .later
    give (← makeMath b vs)
  | "x" | "y" | "z" => give (arg (items (arg (items x) 0)) (["x","y","z"].idxOf op))
  | "divisorOk" => give (.bool (nonzero x))
  | "end" | "with_end" =>
    let b := seqType x
    let pos := arg (items x) 0
    if op == "end" then give (arithmetic "add" (pointType b) pos (arg (items x) 1))
    else give (.parts b [pos, arithmetic "sub" (pointType b) y pos])
  | "neg" | "add" | "sub" | "mul" | "div" | "mod" =>
    let .builtin b := r | throw .later
    if vecInt b && Builtin.Host.needsDivisor op && !nonzero y then throw (.fails "IntDivByZero")
    MathValue.product name op b x y
  | _ =>
    if seqType x == .color && !["lerp","clamp"].contains op then colorMember op (items x) y
    else numeric name op vs

/-! ## Text (§6.4.2) -/

def scalarChar (n : Int64) : Option Char :=
  if n < 0 || n > 0x10ffff || (n ≥ 0xd800 && n ≤ 0xdfff) then none
  else some (Char.ofNat n.toInt.toNat)

/-- Godot 6b1d992, core/string/ustring.cpp:4489-4503. -/
def quote (s : String) : String :=
  let escape (c : Char) := match c.toNat with
    | 7 => "\\a" | 8 => "\\b" | 12 => "\\f" | 10 => "\\n" | 13 => "\\r"
    | 9 => "\\t" | 11 => "\\v" | 39 => "\\'" | 34 => "\\\"" | 92 => "\\\\"
    | _ => String.singleton c
  s.foldl (fun a c => a ++ escape c) "\"" ++ "\""

def checkedText (_name : Lean.Name) (s : String) : Except Stop String :=
  if s.length > limit then .error .later else .ok s

/-- Godot 6b1d992, core/string/ustring.cpp:2268-2311,2365-2578. -/
def readInt (s : String) : Int64 := Id.run do
  let mut n := 0
  let mut negative := false
  let mut digits := 0
  for c in s.toList do
    if c == '.' then break
    if c.isDigit then
      n := 10*n + (c.toNat - 48)
      digits := digits + 1
      if digits > 19 && n > (if negative then 2^63 else 2^63 - 1 : Nat) then
        return if negative then -9223372036854775808 else 9223372036854775807
    else if n == 0 && c == '-' then negative := !negative
  return if negative then -n.toUInt64.toInt64 else n.toUInt64.toInt64

def readFloat (s : String) : Float :=
  let sign : List Char → Bool × List Char
    | '-' :: rest => (true,rest)
    | '+' :: rest => (false,rest)
    | rest => (false,rest)
  let digits (cs : List Char) := cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  let (negative, cs) := sign (s.toList.dropWhile fun c => [' ', '\t', '\n'].contains c)
  let before := cs.takeWhile Char.isDigit
  let tail := cs.drop before.length
  let (after,tail) := match tail with
    | '.' :: rest => let ds := rest.takeWhile Char.isDigit; (ds, rest.drop ds.length)
    | _ => ([],tail)
  let ds := (before ++ after).take 18
  let frac := (digits ds).toUInt64.toFloat
  let shift : Int := (before.length : Int) - ds.length
  let exp : Int := match tail with
    | 'e' :: rest | 'E' :: rest =>
      let (neg,rest) := sign rest
      let ns := rest.takeWhile Char.isDigit
      let n : Int := digits ((ns.dropWhile (· == '0')).take 9)
      if ns.isEmpty then 0 else if neg then shift - n else shift + n
    | _ => shift
  let powers : List Float := [10,100,1e4,1e8,1e16,1e32,1e64,1e128,1e256]
  let factor := powers.zipIdx.foldl (fun n (p,i) => if (min 511 exp.natAbs).testBit i then n*p else n) 1
  let x := if ds.isEmpty then 0 else if exp < 0 then frac / factor else frac * factor
  if negative then -x else x

def nodePath (s : String) : String :=
  let parts := s.splitOn ":"
  let path := parts.headD ""
  let names := (path.splitOn "/").filter (!·.isEmpty)
  let root := if path.startsWith "/" then "/" else ""
  let props := if s.endsWith ":" then parts.tail.dropLast else parts.tail
  if props.any (·.isEmpty) then "" else ":".intercalate ((root ++ "/".intercalate names) :: props)

/-- Godot 6b1d992, core/string/ustring.cpp:1411-1503,1578-1622. Round the
binary fraction once at the requested decimal place, with ties to even. -/
def fixed (x : Float) (digits : Nat) : String :=
  let bits := x.abs.toBits.toNat
  let exp := bits / 2^52
  let mantissa := bits % 2^52 + if exp == 0 then 0 else 2^52
  let places := min 32 digits
  let unit : Int := (max 1 exp : Nat) - (1075 : Int)
  let num := mantissa * 10^places * 2^unit.toNat
  let den := 2^(-unit).toNat
  let whole := num / den
  let rest := 2 * (num % den)
  let rounded := if rest > den || (rest == den && whole % 2 == 1) then whole + 1 else whole
  let base := 10^places
  let high := toString (rounded / base)
  if digits == 0 then high else
  let low := ((toString (base + rounded % base)).drop 1).toString
  let printed := (low.take (323 - high.length)).toString
  high ++ "." ++ printed ++ String.ofList (List.replicate (digits - printed.length) '0')

def realText (x : Float) (single trailing : Bool) (color := false) : String := Id.run do
  if x.isNaN then return "nan"
  let sign := if x.toBits.toNat.testBit 63 then "-" else ""
  if x.isInf then return sign ++ "inf"
  if !color && fits x && x.toInt64.toFloat == x then
    return toString x.toInt64 ++ (if trailing then ".0" else "")
  let order := if x.abs > 10 then
      if single then x.abs.toFloat32.log10.floor.toUInt64.toNat else x.abs.log10.floor.toUInt64.toNat
    else 0
  let digits := if color then 4 else if single && order ≤ 6 then 6-order else if order ≤ 14 then 14-order else 6
  let s := fixed x digits
  if digits == 0 then return sign ++ s
  let s := (s.dropEndWhile (· == '0')).toString
  return sign ++ (if s.endsWith "." then s ++ "0" else s)

def mathText (b : Builtin) (xs : Values) : String :=
  let real (v : V) := realText (realPart v).toFloat true (b != .quaternion && b != .plane) (b == .color)
  let tuple (vs : Values) := "(" ++ String.intercalate ", " (vs.map fun v => match v with
    | .int n => toString n
    | _ => real v) ++ ")"
  let axis (v : V) := "(" ++ String.intercalate ", " ((items v).map fun x => match x with
    | .int n => toString n
    | _ => realText (realPart x).toFloat true true) ++ ")"
  let labels := match b with
    | .rect2 | .rect2i | .aabb => ["P","S"]
    | .transform2D => ["X","Y","O"]
    | .transform3D => ["X","Y","Z","O"]
    | .basis => ["X","Y","Z"]
    | .projection => ["X","Y","Z","W"]
    | .plane => ["N","D"]
    | _ => []
  if labels.isEmpty then tuple xs else
  let vs := if b == .transform3D then items (arg xs 0) ++ xs.drop 1 else xs
  let shown := labels.zipWith (fun label v => label ++ ": " ++ if label == "D" then real v else axis v) vs
  "[" ++ String.intercalate ", " shown ++ "]"

def display (domain : Domain) (name : Lean.Name) (t : Ty) (inside : Bool) (v : V) : Except Stop String :=
  showVal t inside v ""
where
  showVal (t : Ty) (inside : Bool) (v : V) (out : String) : Except Stop String := do
    if out.length > limit then throw .later
    match v with
    | .later => throw .later
    | .none => return out ++ (if t matches .option _ then "None" else "<null>")
    | .bool b => return out ++ toString b
    | .int n | .enum_ _ n => return out ++ toString n.toInt
    | .float u => return out ++ realText (.ofBits u) false true
    | .fields d xs =>
      let args := match t with | .struct_ _ args | .enum_ _ args => args | _ => []
      let (owner, tag, fs) := domain.layout d args
      let title := if tag.isEmpty then owner else owner ++ "." ++ tag
      if xs.isEmpty && (t matches .enum_ ..) then return out ++ title
      return (← showFields fs xs (out ++ title ++ "(")).push ')'
    | .string s => return out ++ (if inside then quote s else s)
    | .stringName s => return out ++ (if inside then "&" ++ quote s else s)
    | .nodePath s => return out ++ (if inside then "^" ++ quote s else s)
    | .some x =>
      let u := match t with | .option u => u | _ => TyN.variant
      return (← showVal u true x (out ++ "Some(")).push ')'
    | .ok x =>
      let u := match t with | .result u _ => u | _ => TyN.variant
      return (← showVal u true x (out ++ "Ok(")).push ')'
    | .err x =>
      let u := match t with | .result _ u => u | _ => TyN.variant
      return (← showVal u true x (out ++ "Err(")).push ')'
    | .array _ xs => return (← showItems (element t) xs (out.push '[')).push ']'
    | .dict _ ps =>
      let (k, u) := match t with | .dict k u => (k, u) | _ => (.variant, .variant)
      return (← showPairs k u ps (out ++ "{ ")) ++ " }"
    | .parts b xs =>
      -- Godot 6b1d992, core/variant/variant.cpp:1751-1762, core/variant/callable.cpp:351-357,518-529.
      if b == .rid then return out ++ "RID(0)"
      if b == .bareCallable then return out ++ "null::null"
      if b == .bareSignal then return out ++ "null::[signal]"
      if b.elem?.isSome then return (← showItems (element (.builtin b)) xs (out.push '[')).push ']'
      return out ++ mathText b xs
    | _ => throw (.missing name)
  showFields (fs : List (String × Ty)) (xs : Values) (out : String) : Except Stop String := do
    match fs, xs with
    | [], [] => return out
    | (x,t) :: fs, v :: xs =>
      let s ← showVal t true v (out ++ x ++ " = ")
      showFields fs xs (if xs.isEmpty then s else s ++ ", ")
    | _, _ => throw (.missing name)
  showItems (t : Ty) (xs : Values) (out : String) : Except Stop String := do
    match xs with
    | [] => return out
    | x :: xs =>
      let s ← showVal t true x out
      showItems t xs (if xs.isEmpty then s else s ++ ", ")
  showPairs (k t : Ty) (ps : Entries) (out : String) : Except Stop String := do
    match ps with
    | [] => return out
    | (x, y) :: ps =>
      let s ← showVal k true x out
      let s ← showVal t true y (s ++ ": ")
      showPairs k t ps (if ps.isEmpty then s else s ++ ", ")

/- Format directives follow Godot 6b1d992, core/string/ustring.cpp:5197-5618.
   Width and precision saturate one beyond the output bound before any padding is made. -/

structure Format where
  width : Nat := 0
  precision : Option Nat := none
  index : Option Nat := none
  left : Bool := false
  plus : Bool := false
  zeros : Bool := false
  unsigned : Bool := false

def formatError := Stop.fails "FormatArgs"

def pad (_name : Lean.Name) (f : Format) (s : String) (number neg : Bool) : Except Stop String := do
  if f.width > limit then throw .later
  let sign := if neg then "-" else if number && f.plus then "+" else ""
  let zeros := number && f.zeros
  let padding := String.ofList (List.replicate (f.width - s.length - sign.length) (if zeros then '0' else ' '))
  if f.left then return sign ++ s ++ padding
  if zeros then return sign ++ padding ++ s
  return padding ++ sign ++ s

def decimal (name : Lean.Name) (f : Format) (x : Float) (negative : Bool) : Except Stop String := do
  let prec := f.precision.getD 6
  if prec > limit then throw .later
  let s := if x.isNaN then "nan" else if x.isInf then "inf" else fixed x prec
  pad name { f with zeros := f.zeros && x.isFinite } s true negative

def formatInt : V → Except Stop Int64
  | .int n => .ok n
  | .float u => .ok (if fits (.ofBits u) then (Float.ofBits u).toInt64 else -9223372036854775808)
  | _ => .error formatError

def formatValue (domain : Domain) (name : Lean.Name) (f : Format) (c : Char) (v : V) : Except Stop String := do
  match c with
  | 'd' | 'o' | 'x' | 'X' =>
    let n ← formatInt v
    let base := if c == 'd' then 10 else if c == 'o' then 8 else 16
    let mag := if !f.unsigned then n.toInt.natAbs
      else if base == 16 && n < 0 && n ≥ -2147483648 then n.toUInt64.toUInt32.toNat else n.toUInt64.toNat
    let s := String.ofList (Nat.toDigits base mag)
    pad name f (if c == 'X' then s.toUpper else s.toLower) true (!f.unsigned && n < 0)
  | 's' => pad name f (← display domain name .variant false v) false false
  | 'c' =>
    let s ← match v with
      | .int _ | .float _ => do
        let some ch := scalarChar (← formatInt v).toInt32.toInt64 | throw formatError
        pure (String.singleton ch)
      | .string s => if s.length == 1 then pure s else throw formatError
      | _ => throw formatError
    pad name f s false false
  | 'f' =>
    match v with
    | .int n => decimal name f n.toFloat (n < 0)
    | .float u => decimal name f (.ofBits u) (u.toNat.testBit 63)
    | _ => throw formatError
  | 'v' =>
    let .parts b xs := v | throw formatError
    if !vector b then throw formatError
    let ss ← xs.mapM fun x => decimal name {f with plus := false} (realPart x).toFloat (realPart x < 0)
    return "(" ++ String.intercalate ", " ss ++ ")"
  | _ => throw formatError

def format (domain : Domain) (name : Lean.Name) (s : String) (args : Array V) : Except Stop String := do
  let mut used := Array.replicate args.size false
  let mut next := 0
  let mut out := ""
  let mut spec : Option Format := none
  for c in s.toList do
    if out.length > limit then throw .later
    match spec with
    | none => if c == '%' then spec := some {} else out := out.push c
    | some f =>
      match c with
      | '%' => out := out.push '%'; spec := none
      | '-' => spec := some {f with left := true}
      | '+' => spec := some {f with plus := true}
      | 'u' => spec := some {f with unsigned := true}
      | '.' =>
        if f.precision.isSome then throw formatError
        spec := some {f with precision := some 0}
      | '$' =>
        spec := some {f with width := 0, zeros := false, index := if f.width > 0 then some (f.width - 1) else f.index}
      | _ =>
        if c.isDigit then
          let more (n : Nat) := min (limit + 1) (10 * n + (c.toNat - 48))
          if let some p := f.precision then spec := some {f with precision := some (more p)}
          else if c == '0' && f.width == 0 then spec := some {f with zeros := !f.left}
          else spec := some {f with width := more f.width}
        else
          let idx := f.index.getD next
          let some v := args[idx]? | throw formatError
          if f.index.isNone then next := next + 1
          used := used.setIfInBounds idx true
          if c == '*' then
            let size := (← formatInt v).toInt32.toInt.toNat
            if f.precision.isSome then spec := some {f with precision := some size}
            else spec := some {f with width := size}
          else
            out := out ++ (← formatValue domain name f c v)
            spec := none
  if spec.isSome || !used.all id then throw formatError
  return out

def texts (domain : Domain) (name : Lean.Name) (t : Ty) (vs : Values) : Answer := do
  let text (s : String) : Answer := do give (.string (← checkedText name s))
  match name, vs with
  | `String.to_int, [.string s] => give (.int (readInt s))
  | `String.to_float, [.string s] => give (flt (readFloat s))
  | `String.new, [] => text ""
  | `StringName.new, [] => give (.stringName "")
  | `NodePath.new, [] => give (.nodePath "")
  | `String.new.String, [.string s] | `String.new.StringName, [.stringName s] | `String.new.NodePath, [.nodePath s] => text s
  | `StringName.new.String, [.string s] | `StringName.new.StringName, [.stringName s] => give (.stringName s)
  | `NodePath.new.String, [.string s] | `NodePath.new.NodePath, [.nodePath s] => give (.nodePath (nodePath s))
  | `text.length, [.string s] => give (num s.length)
  | `text.eq, [.string s, .string u] => give (.bool (s == u))
  | `text.less, [.string s, .string u] => give (.bool (s < u))
  | `text.concat, [.string s, .string u] =>
    if s.length + u.length > limit then throw .later
    give (.string (s ++ u))
  | `text.name, [.string s] => give (.stringName (← checkedText name s))
  | `text.path, [.string s] => give (.nodePath (nodePath (← checkedText name s)))
  | `text.of_name, [.stringName s] | `text.of_path, [.nodePath s] => text s
  | `text.char, [.int n] =>
    let some c := scalarChar n | throw (.fails "CharCode")
    text (String.singleton c)
  | `text.ord, [.string s] =>
    let [c] := s.toList | throw (.fails "OrdLength")
    give (num c.toNat)
  | `text.at, [.string s, .int i] =>
    let j := relative s.length i.toInt
    if j < 0 then throw (.fails "IndexOutOfRange")
    let some c := s.toList[j.toNat]? | throw (.fails "IndexOutOfRange")
    text (String.singleton c)
  | `text.format, [.string s, .array _ xs] => text (← format domain name s xs.toArray)
  -- Godot 6b1d992, core/string/ustring.cpp:3036-3045,3933-3946.
  | `String.contains, [.string s, .string q] => give (.bool (!q.isEmpty && s.contains q))
  | `String.repeat, [.string s, .int n] =>
    if s.isEmpty then text "" else do
      if s.length * n.toInt.toNat > limit then throw .later
      text (String.join (List.replicate n.toInt.toNat s))
  | `value.text, [x] => text (← display domain name t false x)
  | _, _ => throw .later

/-! ## Dictionary reads and writes

The search depends on keys alone. A match keeps the exact key (including the sign
of a zero) and its position, and a read can return a value with unknown parts. -/

/- Bare lookup (§4.4.4) uses the host comparator. Only a key position admits
   String/StringName interchange. Items inside an Array and dictionary values
   use hash_compare with semantic_comparison = false. A dictionary used as a
   key is hashed in enumeration order. Godot 6b1d992, core/variant/variant.cpp:
   3171-3175,3209-3229,3337-3366,3433-3444, core/variant/array.cpp:135-156,
   core/variant/dictionary.cpp:278-299,384-398. -/
mutual
def rawEqual (key : Bool) (x y : V) : Bool :=
  match x, y with
  | .array _ xs, .array _ ys => rawItems xs ys
  | .dict _ ps, .dict _ qs => rawPairs ps qs
  | .parts .., .parts .. => (cmp true x y).toOption == some .eq
  | .string _, .stringName _ | .stringName _, .string _ => key && atom true x y == .eq
  | _, _ => atom key x y == .eq

def rawItems : Values → Values → Bool
  | [], [] => true
  | x :: xs, y :: ys => rawEqual false x y && rawItems xs ys
  | _, _ => false

def rawPairs : Entries → Entries → Bool
  | [], [] => true
  | (k,v) :: xs, (l,w) :: ys => rawEqual true k l && rawEqual false v w && rawPairs xs ys
  | _, _ => false
end

def sameKey (raw : Bool) (x y : V) : Except Stop Bool := do
  if !raw then return (← cmp true x y) == .eq
  if ready x && ready y then return rawEqual true x y
  throw .later

def isRaw (name : Lean.Name) : Bool :=
  match name with
  | .str `dict.raw _ | `Dictionary.has_all => true
  | _ => false

def seek (raw : Bool) (k : V) (i : Nat) : Entries → Except Stop Nat
  | [] => .ok i
  | (l, _) :: ps => do
    if ← sameKey raw k l then return i
    else seek raw k (i + 1) ps

def pairAt (ps : Entries) (i : Nat) : V × V := ps[i]?.getD (.none, .none)

def store (_name : Lean.Name) (v : V) (ps : Entries) : Answer :=
  if ps.length > limit then .error .later else give v (.dict none ps)

/-- Values never participate in has_all. Index the keys once for all the probes. -/
def hasAll (name : Lean.Name) : Values → Answer
  | [.array _ keys, .array _ queries] =>
    let index := keys.foldl (fun (bs : Std.HashMap UInt64 Values) k =>
      let h := keyHash k
      bs.insert h (k :: bs.getD h [])) {}
    let raw := isRaw name
    give (.bool (queries.all fun q => (index.getD (keyHash q) []).any fun k =>
      (sameKey raw k q).toOption == some true))
  | _ => .error .later

inductive DictOp where
  | size | keys | values | copy | swap | find | lock | has | hasAll | get | read | set | put | erase | ensure | putIfAbsent

def found (domain : Domain) (name : Lean.Name) (op : DictOp) (t : Ty) (ps : Entries) (k v : V) (i : Nat) : Answer :=
  let p := pairAt ps i
  if i < ps.length then
    match op with
    | .find => give (.some p.1)
    | .lock => give p.1
    | .has => give (.bool true)
    | .get => give (.some p.2)
    | .read => give p.2
    | .set => store name .none (ps.set i (p.1, v))
    | .put => store name (.some p.2) (ps.set i (p.1, v))
    | .erase => store name (.bool true) (ps.eraseIdx i)
    | .ensure | .putIfAbsent => give p.2 (.dict none ps)
    | _ => .error .later
  else
    match op with
    | .find | .get => give .none
    | .has => give (.bool false)
    | .read | .lock => .error (.fails "KeyMissing")
    | .set | .put => store name .none (ps ++ [(k, v)])
    | .putIfAbsent => store name v (ps ++ [(k, v)])
    | .ensure => do
      let d ← defaultValue domain name t
      store name d (ps ++ [(k, d)])
    | .erase => give (.bool false) (.dict none ps)
    | _ => .error .later

/-! ## Conversion, bulk writes and ordering (§4.5.1) -/

def fieldsOf : Ty → Ty × Ty
  | .dict k v => (k, v)
  | _ => (.variant, .variant)

/-- Receive one item, including a value coming out of a bare container (§6.1.2).
A float must already be integral for reception as an int, unlike explicit int(f). -/
def receive (domain : Domain) (name : Lean.Name) (s t : Ty) (x : V) : Except Stop V := do
  if s == t then return x
  match t, x with
  | .variant, _ | .builtin .bareArray, .array .. | .builtin .bareDict, .dict .. => return nativeAs s x
  | .builtin .int, .float u =>
    let f := Float.ofBits u
    if fits f && f.toInt64.toFloat == f then return .int f.toInt64
    throw (.fails "ElementType")
  | .builtin .int, .enum_ _ n => return .int n
  | .builtin .float, .int n | .builtin .float, .enum_ _ n => return flt n.toFloat
  | .builtin .string, .stringName v | .builtin .string, .nodePath v => return .string v
  | .builtin .stringName, .string v => return .stringName v
  | .builtin .nodePath, .string v => return .nodePath v
  | .builtin b, .parts c _ =>
    if b == c then return x
    match b, c with
    | .vector2, .vector2i | .vector3, .vector3i | .vector4, .vector4i | .rect2, .rect2i =>
      makeMath b [x]
    | _, _ => throw (.fails "ElementType")
  | .builtin b, _ =>
    if kind x == kindId b then return x
    throw (.fails "ElementType")
  | .option u, _ =>
    if s.layerCount ≤ u.layerCount then return .some (← receive domain name s u x)
    if s == .variant then
      if x == .none then return .none
      return .some (← receive domain name s u x)
    match s, x with
    | .option _, .none => return .none
    | .option a, .some v => return .some (← receive domain name a u v)
    | _, _ => throw (.fails "ElementType")
  | .result a b, _ =>
    match s, x with
    | .result p _, .ok v => return .ok (← receive domain name p a v)
    | .result _ q, .err v => return .err (← receive domain name q b v)
    | _, _ => throw (.fails "ElementType")
  | .enum_ e [], .int i => checkedNumber domain e i "ElementType"
  | .enum_ e [], .float u =>
    let f := Float.ofBits u
    if fits f && f.toInt64.toFloat == f then checkedNumber domain e f.toInt64 "ElementType"
    else throw (.fails "ElementType")
  | .cls .., .object _ | .cls .., .resource _ | .iface .., .object _ | .packedScene _, .resource _ => return x
  | .array _, .array .. | .dict .., .dict .. => return x
  | _, _ => throw (.fails "ElementType")
termination_by structural t

def table (domain : Domain) (name : Lean.Name) (t : Ty) (op : DictOp) (vs : Values) : Answer := do
  let _ ← head (arg vs 0)
  let ps := entries (arg vs 0)
  let mut k := arg vs 1
  -- A bare view may retain a key tag. A successful reception is
  -- enough for lookup. Other host conversions are not folded.
  if isRaw name then
    if let .dict (some (key, _)) _ := arg vs 0 then
      let accept (x : V) : Except Stop V := (receive domain name .variant key.ty x).mapError fun _ => .missing name
      match op with
      | .has | .get | .read | .erase => k ← accept k
      | .hasAll =>
        let .array tag xs := k | throw .later
        k := .array tag (← xs.mapM accept)
      | _ => pure ()
  match op with
  | .size => give (num ps.length)
  | .keys => save name .bareArray (ps.map Prod.fst)
  | .hasAll => strict (hasAll name) [.array none (ps.map Prod.fst), k]
  | .values => save name .bareArray (ps.map Prod.snd)
  | .copy => bounded name (arg vs 0)
  | .swap =>
    let _ ← head k
    store name (.dict none ps) (entries k)
  | _ => found domain name op t ps k (arg vs 2) (← seek (isRaw name) k 0 ps)

inductive Transfer where
  | pack | append | assign

def transferItem (domain : Domain) (name : Lean.Name) (b : Builtin) (s t : Ty) (v : V) : Except Stop V :=
  if s == t then .ok (cut b v)
  else if ready v then (receive domain name s t v).map (cut b)
  else .error .later

def transferItems (domain : Domain) (name : Lean.Name) (b : Builtin) (s t : Ty) (write : Bool) (start xs : Values) : Answer := do
  if start.length + xs.length > limit then throw .later
  let more ← xs.mapM (transferItem domain name b s t)
  save name b (start ++ more) (if write then some .none else none)

/-- A bare source can fail on any item. Check in order, even when the next item
will only be known on load. -/
def transfer (domain : Domain) (name : Lean.Name) (op : Transfer) (ps : List Ty) (r : Ty) (vs : Values) : Answer := do
  let t := element (ps.headD .void)
  let a := vs.headD (.array none [])
  let _ ← head a
  match op with
  | .pack =>
    let b := match r with | .builtin b => b | _ => Builtin.bareArray
    transferItems domain name b t (element r) false [] (items a)
  | .assign | .append =>
    let v := arg vs 1
    let _ ← head v
    let s := element (ps[1]?.getD .void)
    let start := match op with | .append => items a | _ => []
    transferItems domain name .bareArray s t true start (items v)

/-- Select the same one-argument conversion for a Variant that holds a known value (§3.1.2). -/
def fromVariant (domain : Domain) (name : Lean.Name) (r : Ty) (x : V) : Answer := do
  let .builtin b := r | throw (.missing name)
  if kind x == kindId b then return ← give x
  match b, x with
  | .int, .float _ => scalars `intOfFloat [x]
  | .int, .bool v => give (num (if v then 1 else 0))
  | .float, .int n => give (flt n.toFloat)
  | .float, .bool v => give (flt (if v then 1 else 0))
  | .bool, .int n => give (.bool (n != 0))
  | .bool, .float u => give (.bool (Float.ofBits u != 0))
  | _, .string s | _, .stringName s | _, .nodePath s =>
    match b with
    | .int => give (.int (readInt s))
    | .float => give (flt (readFloat s))
    | .string => give (.string s)
    | .stringName => give (.stringName s)
    | .nodePath => give (.nodePath (nodePath s))
    | .color => throw .later
    | _ => throw (.fails "ConstructFailed")
  | .bareArray, .parts t xs => if t.elem?.isSome then give (.array none xs) else throw (.fails "ConstructFailed")
  | _, .array _ xs =>
    let some t := b.elem? | throw (.fails "ConstructFailed")
    transferItems domain name b .variant (.builtin t) false [] xs
  | .projection, .parts .basis _ => give (← makeMath b [.parts .transform3D [x, zero .vector3]])
  | .transform3D, .parts .basis _ => give (.parts .transform3D [x, zero .vector3])
  | .projection, .parts .transform2D [u,v,o] | .transform3D, .parts .transform2D [u,v,o] =>
    let up (v : V) := ConstVal.parts .vector3 (items v ++ [flt 0])
    let t := ConstVal.parts .transform3D [.parts .basis [up u, up v, .parts .vector3 [flt 0,flt 0,flt 1]], up o]
    give (← makeMath b [t])
  | .plane, .parts .vector3i xs => give (← makeMath b [makeVector .vector3 xs])
  | .plane, .parts .vector3 _ | .transform3D, .parts .projection _ | .projection, .parts .transform3D _
  | .rect2, .parts .rect2i _ | .rect2i, .parts .rect2 _ | .basis, .parts .quaternion _ | .quaternion, .parts .basis _ =>
    give (← makeMath b [x])
  | _, .parts t _ =>
    unless vector b && vector t && (Front.storedMembers b).length == (Front.storedMembers t).length do
      throw (.fails "ConstructFailed")
    give (← makeMath b [x])
  | _, _ => throw (.fails "ConstructFailed")

def less (a b : V) : Bool := (cmp false a b).toOption == some .lt

def bsearch (xs : Array V) (x : V) (before : Bool) (lo n : Nat) : Nat :=
  if n = 0 then lo else
    let m := n / 2
    let y := xs[lo + m]?.getD .none
    if (if before then less y x else !less x y) then
      bsearch xs x before (lo + m + 1) (n - m - 1)
    else bsearch xs x before lo m
termination_by n
decreasing_by all_goals omega

def arrays (name : Lean.Name) (op : String) (vs : Values) : Answer := do
  let a := arg vs 0
  let v := arg vs 1
  let xs := items a
  let b := seqType a
  match op with
  | "is_empty" => give (.bool xs.isEmpty)
  | "clear" => save name b [] (some .none)
  | "fill" => save name b (List.replicate xs.length (cut b v)) (some .none)
  | "sort" => save name b (xs.mergeSort fun x y => !less y x) (some .none)
  | "bsearch" =>
    let before := arg vs 2 != .bool false
    give (num (bsearch xs.toArray v before 0 xs.length))
  | "extreme" =>
    let x :: tail := xs | throw (.fails "EmptyContainer")
    let high := v == .bool true
    give (tail.foldl (fun best y => if (if high then less best y else less y best) then y else best) x)
  | _ => throw .later



/-- Entries in their order, which are found by the hash of the key. -/
structure Index where
  entries : Array (V × V) := #[]
  at_     : Std.HashMap UInt64 (List Nat) := {}

/-- An entry whose key is there keeps that key. -/
def Index.put (raw overwrite : Bool) (t : Index) (k v : V) : Index :=
  let h := keyHash k
  let bucket := t.at_.getD h []
  match bucket.find? fun i => (sameKey raw k (t.entries[i]?.getD (.none, .none)).1).toOption == some true with
  | some i => if overwrite then { t with entries := t.entries.modify i fun (l, _) => (l, v) } else t
  | none => { entries := t.entries.push (k, v), at_ := t.at_.insert h (t.entries.size :: bucket) }

def Index.of (raw : Bool) (ps : Entries) : Index := ps.foldl (fun t (k, v) => t.put raw true k v) {}

/-- The dictionary that is written out from `ps`. -/
def written (name : Lean.Name) (ps : Entries) : Answer := do
  if ps.length > 1 && !ps.all (ready ·.1) then throw .later
  store name .none (Index.of (isRaw name) ps).entries.toList

def mergeEntries (domain : Domain) (name : Lean.Name) (raw : Bool) (fromTy toTy : Ty) (initial incoming : Entries) (overwrite : Bool) :
    Except Stop Entries := do
  let (s, t) := fieldsOf fromTy
  let (k, v) := fieldsOf toTy
  let mut all := Index.of raw initial
  for (a, b) in incoming do
    all := all.put raw overwrite (← receive domain name s k a) (← receive domain name t v b)
    if all.entries.size > limit then throw .later
  return all.entries.toList

def dictBulk (domain : Domain) (name : Lean.Name) (ps : List Ty) (vs : Values) : Answer := do
  let t := ps.headD .void
  let s := ps[1]?.getD .void
  let a := arg vs 0
  let v := arg vs 1
  let es := entries a
  match name with
  | `dict.assign | `dict.merge =>
    let assign := name == `dict.assign
    let tag := match a with | .dict label _ => label | _ => none
    let dest := match tag with | some (k, v) => TyN.dict k.ty v.ty | none => t
    let ys ← mergeEntries domain name tag.isSome s dest (if assign then [] else es) (entries v) (assign || arg vs 2 == .bool true)
    give .none (.dict tag ys)
  | `dict.sort => store name .none (es.mergeSort fun x y => !less y.1 x.1)
  | _ => throw .later

/- Encoding of data carried directly in the row types (§6.4.1). -/
def tagged (tag field : String) (v : V) : V :=
  .dict none [(.string "$variant", .string tag), (.string field, v)]

mutual
def encode (domain : Domain) (name : Lean.Name) (t : Ty) (x : V) : Except Stop V := do
  -- Native containers cross unchanged, including the tags of an empty one.
  if (x matches .array .. | .dict ..) && domain.native t then return nativeAs t x
  match x with
  | .some a =>
    let .option u := t | throw .later
    let v ← encode domain name u a
    return if u matches .variant | .option _ then tagged "Some" "value" v else v
  | .ok a =>
    let .result u _ := t | throw .later
    return tagged "Ok" "value" (← encode domain name u a)
  | .err a =>
    let .result _ u := t | throw .later
    return tagged "Err" "error" (← encode domain name u a)
  | .fields d xs =>
    let args := match t with | .struct_ _ args | .enum_ _ args => args | _ => []
    let (_,tag,fs) := domain.layout d args
    let head := if tag.isEmpty then [] else [(ConstVal.string "$variant", ConstVal.string tag)]
    return .dict none (head ++ (← encodeFields domain name fs xs))
  | .array _ xs =>
    if xs.length > limit then throw .later
    return .array none (← encodeItems domain name (element t) xs [])
  | .dict _ ps =>
    if ps.length > limit then throw .later
    let (k,v) := fieldsOf t
    return .dict none (← encodePairs domain name k v ps {} [])
  | _ => return native x

def encodeFields (domain : Domain) (name : Lean.Name) : List (String × Ty) → Values → Except Stop Entries
  | [], [] => .ok []
  | (x,t) :: fs, v :: vs => do
    return (.string x, ← encode domain name t v) :: (← encodeFields domain name fs vs)
  | _, _ => .error (.missing name)

def encodeItems (domain : Domain) (name : Lean.Name) (t : Ty) : Values → Values → Except Stop Values
  | [], acc => .ok acc.reverse
  | x :: xs, acc => do encodeItems domain name t xs ((← encode domain name t x) :: acc)

def encodePairs (domain : Domain) (name : Lean.Name) (k v : Ty) : Entries → Buckets → Entries → Except Stop Entries
  | [], _, acc => .ok acc.reverse
  | (x, y) :: ps, seen, acc => do
    let a ← encode domain name k x
    let b ← encode domain name v y
    let h := keyHash a
    let bucket := seen.getD h []
    if (← seek true a 0 bucket) < bucket.length then throw (.fails "EncodeFailed")
    encodePairs domain name k v ps (seen.insert h ((a,b) :: bucket)) ((a,b) :: acc)
end

/-! ## Searches

Compare only the positions visited by the search. In particular, an unknown value
after the first match cannot keep that match from being returned. -/
inductive Search where
  | find | rfind | has | count | erase | findKey
  deriving DecidableEq

def matchesAt (t s : Ty) (x y : V) : Except Stop Bool := do
  if t == s && t.peel.2 != .variant then return (← cmp false x y) == .eq
  if ready x && ready y then equalAt t s x y else .error .later

def scan (t s : Ty) (needle : V) (count : Bool) (i : Nat) : Values → Except Stop Nat
  | [] => .ok i
  | x :: xs => do
    let hit ← matchesAt t s x needle
    if count then scan t s needle true (if hit then i + 1 else i) xs
    else if hit then return i
    else scan t s needle false (i + 1) xs

def fromIndex (op : Search) (n : Nat) (from_ : Int) : Nat :=
  if op == .rfind then
    let i := relative n from_
    if i < 0 || i ≥ n then 0 else n - 1 - i.toNat
  else if from_ < 0 then n else from_.toNat

def search (name : Lean.Name) (op : Search) (ts : List Ty) (vs : Values) : Answer := do
  let a := arg vs 0
  let _ ← head a
  let xs := if op == .findKey then (entries a).map Prod.snd else items a
  let t := if op == .findKey then (fieldsOf (ts.headD .void)).2 else element (ts.headD .void)
  let index : Except Stop Int := if op == .find || op == .rfind then intArg (arg vs 2) else pure 0
  let start ← index
  let start := if op == .find && (a matches .parts ..) then relative xs.length start else start
  let i := fromIndex op xs.length start
  let j ← scan t (ts[1]?.getD t) (arg vs 1) (op == .count) i
    ((if op == .rfind then xs.reverse else xs).drop i)
  let found := decide (j < xs.length)
  match op with
  | .count => give (num j)
  | .has => give (.bool found)
  | .erase => save name .bareArray (xs.take j ++ xs.drop (j + 1)) (some .none)
  | .findKey => give (if found then .some (pairAt (entries a) j).1 else .none)
  | .find | .rfind =>
    give (num (if found then (if op == .rfind then (xs.length - 1 - j : Nat) else j : Nat) else (-1 : Int)))

/-! ## Dispatch -/

inductive Rule where
  | effect | engine | intrinsic | unavailable | compute | make
  | build (op : Construct)
  | sequence (op : SeqOp)
  | table (op : DictOp)
  | search (op : Search)
  | transfer (op : Transfer)
  | compare (op : String)

def hostOp : Lean.Name → String
  | .str (.str .anonymous _) op => op
  | .str p _ => hostOp p
  | _ => ""

def owner : Lean.Name → String
  | .str .anonymous s => s
  | .str p _ => owner p
  | _ => ""

def packedRule (op : String) : Rule :=
  match op with
  | "size" => .sequence .size
  | "add" => .sequence .concat
  | "append_array" => .sequence .append
  | "append" | "push_back" => .sequence .push
  | "get" => .sequence (.atIdx .read)
  | "set" => .sequence (.atIdx .write)
  | "insert" => .sequence (.atIdx .insert)
  | "remove_at" => .sequence (.atIdx .remove)
  | "resize" => .sequence .resize
  | "reverse" => .sequence .reverse
  | "duplicate" => .sequence .copy
  | "slice" => .sequence .packedSlice
  | "eq" | "lt" | "le" => .compare op
  | "has" => .search .has
  | "find" => .search .find
  | "rfind" => .search .rfind
  | "count" => .search .count
  | "new" => .transfer .pack
  | "mul" => .compute
  | "bsearch" | "sort" | "is_empty" | "fill" | "clear" => .compute
  | "pick_random" => .effect
  | _ => .engine

def mathRule (op : String) : Rule :=
  let member (s : String) (write : Bool) : Rule :=
    match s with
    | "x" | "r" | "position" | "normal" | "basis" => .sequence (.member 0 write)
    | "y" | "g" | "size" | "origin" | "d" => .sequence (.member 1 write)
    | "z" | "b" => .sequence (.member 2 write)
    | "w" | "a" => .sequence (.member 3 write)
    | "axis" => .sequence (.atIdx (if write then .withAxis else .read))
    | "end" | "r8" | "g8" | "b8" | "a8" | "h" | "s" | "v" | "ok_hsl_h" | "ok_hsl_s" | "ok_hsl_l" => .compute
    | _ => .engine
  match op with
  | "eq" | "lt" | "le" => .compare op
  | "abs" | "sign" | "floor" | "ceil" | "round" | "clamp" | "lerp" | "snapped" | "slerp" | "interpolate_with" => .intrinsic
  | "add" | "sub" | "mul" | "div" | "mod" | "neg" | "new" | "divisorOk" => .compute
  | _ => if op.startsWith "with_" then member (op.drop 5).toString true else member op false

def hostRule (name : Lean.Name) : Rule :=
  let op := hostOp name
  match owner name with
  | "PackedByteArray" | "PackedInt32Array" | "PackedInt64Array" | "PackedFloat32Array" | "PackedFloat64Array"
  | "PackedStringArray" | "PackedVector2Array" | "PackedVector3Array" | "PackedVector4Array" | "PackedColorArray" => packedRule op
  | "Vector2" | "Vector2i" | "Vector3" | "Vector3i" | "Vector4" | "Vector4i" | "Rect2" | "Rect2i" | "Color"
  | "int" | "float" => mathRule op
  | "Plane" => if ["x", "y", "z"].contains op then .compute else mathRule op
  | "Transform2D" => if op == "origin" then .sequence (.member 2 false) else mathRule op
  | "Transform3D" | "Basis" | "AABB" | "Quaternion" | "Projection" => mathRule op
  | "String" | "StringName" | "NodePath" => if op == "new" then .compute else .engine
  | "RID" | "Dictionary" | "Array" => .engine
  | "util" => if Builtin.Host.stateful.contains op then .effect else match op with
    | "mini" | "maxi" | "minf" | "maxf" | "clampi" | "clampf"
    | "absi" | "absf" | "signi" | "signf" | "floorf" | "ceilf" | "roundf" | "wrapi" | "wrapf" | "lerpf" => .intrinsic
    | "instance_from_id" | "print" | "print_rich" | "printerr"
    | "printraw" | "print_verbose" | "push_error" | "push_warning" | "printt" | "prints" => .effect
    | _ => .engine
  | _ => .effect

def rule (name : Lean.Name) (ps : List Ty) (result : Ty) : Rule :=
  match name with
  | `Some => .build .some
  | `None => .build .none
  | `Ok => .build .ok
  | `Err => .build .err
  | `make | .str `make _ => .make
  | `view | `borrow | `value.copy => .build .identity
  | `value.freeze | `value.deep_copy | `value.deep_copy_resources => .build .copy
  | `variant.of | `variant.inspect | `container.bare | `array.raw => .build .native
  | `native.option | `native.inspect => .build .open_
  | `open.default => .effect
  | `resource.preloaded => .build (.preload result)
  | `variant.isNil => .build .isNil
  | `variant.kind => .build .kind
  | `variant.as => match result with
    | .option (.builtin b) => if b == .int || b == .float then .build (.asNumber b) else .effect
    | _ => .effect
  | `value.eq | `object.same | `handle.same => .compare "eq"
  | `value.less => .compare "lt"
  | `value.at_most => .compare "le"
  | `array.new | `array.of => .build .array
  | `array.size | `packed.size => .sequence .size
  | `array.writable | `dict.writable => .build .writable
  | `array.freeze | `dict.freeze => .build .freeze
  | .str `array "admit" => .build .admitted
  | `array.push | `packed.push => .sequence .push
  | `array.get => .sequence (.atIdx .get)
  | `array.item => .sequence (.atIdx .item)
  | `array.at | `array.variant | `packed.at | `packed.item => .sequence (.atIdx .read)
  | `array.insert | `packed.insert => .sequence (.atIdx .insert)
  | `array.remove | `packed.remove => .sequence (.atIdx .remove)
  | `array.pop => .sequence (.atIdx .pop)
  | `array.reverse => .sequence .reverse
  | `array.fill => .sequence .fill
  | `array.resize | `packed.resize => .sequence .resize
  | `array.swap_all => .sequence .swap
  | `array.concat => .sequence .concat
  | `array.append_array => .transfer .append
  | `array.assign => .transfer .assign
  | `packed.from_array | .str `Array.new _ => .transfer .pack
  | `packed.new => .compute
  | `array.duplicate | `packed.copy => .sequence .copy
  | `array.slice => .sequence .slice
  | `dict.new => .build .dict
  | `dict.size | `Dictionary.size => .table .size
  | `dict.keys | `Dictionary.keys => .table .keys
  | `dict.values | `dict.raw.values => .table .values
  | `dict.duplicate | `dict.raw.duplicate => .table .copy
  | `dict.swap_all => .table .swap
  | `dict.key => .table .find
  | `dict.lock => .table .lock
  | `dict.has | `dict.raw.has => .table .has
  | `dict.has_all | `dict.raw.has_all | `Dictionary.has_all => .table .hasAll
  | `dict.get | `dict.value | `dict.raw.get => .table .get
  | `dict.at => .table .read
  | `dict.set | `dict.raw.set => .table .set
  | `dict.put => .table .put
  | `dict.erase | `dict.raw.erase => .table .erase
  | `dict.get_or_add => .table .ensure
  | `dict.get_or_put => .table .putIfAbsent
  | `array.find | `packed.find => .search .find
  | `array.rfind | `packed.rfind => .search .rfind
  | `array.count | `packed.count => .search .count
  | `array.erase => .search .erase
  | `dict.find_key => .search .findKey
  | `array.extreme | `array.bsearch | `array.range
  | `array.sort | `dict.merge | `dict.assign | `dict.sort
  | `value.default
  | `value.text | `value.encode | `value.encode_array | `value.encode_dict => .compute
  | `String.to_int | `String.to_float | `text.length | `String.contains | `String.repeat => .intrinsic
  | `text.concat | `text.name | `text.path | `text.of_name | `text.of_path | `text.char
  | `text.ord | `text.at | `text.format | `text.eq | `text.less
  | `addInt | `subInt | `mulInt | `divInt | `modInt | `negInt | `eqInt | `ltInt | `leInt
  | `notBool | `eqBool | `divisorOk | `depthOk | `shiftOk | `powOk | `floatFitsInt | `inRange
  | `bitNot | `bitAnd | `bitOr | `bitXor | `shiftLeft | `shiftRight | `powInt
  | `addFloat | `subFloat | `mulFloat | `divFloat | `negFloat | `eqFloat | `ltFloat | `leFloat
  | `eqIntFloat | `ltIntFloat | `ltFloatInt | `leIntFloat | `leFloatInt | `posmodInt
  | `floatOfInt | `intOfFloat | `float32 | `wrapInt32 | `wrapUint8 | `fitsInt
  | `indexFrom | `rangeHas | `insertOk | `enum.int => .compute
  | `enum.of | `variant.construct => .compute
  | `powFloat | `snapFloat => .compute
  -- A hash is the same only within one run of the process (§4.4.3 point 3).
  | `value.hash => .engine
  | `enum.table | `dict.raw.key => .unavailable
  | `RID.new | `Callable.new | `Signal.new => if ps.isEmpty then .compute else .effect
  | _ => hostRule name

def compute (domain : Domain) (name : Lean.Name) (ps : List Ty) (r : Ty) (vs : Values) : Answer :=
  match name with
  | `enum.of => do
    let .enum_ e [] := r | throw (.missing name)
    let [.int n] := vs | throw (.missing name)
    give (← checkedNumber domain e n "EnumValue")
  | `variant.construct => fromVariant domain name r (arg vs 0)
  | `array.range => range name vs
  | .str `text _ | .str `String _ | .str `String.new _ | .str `StringName.new _ | .str `NodePath.new _
  | `NodePath.new | `StringName.new | `value.text => texts domain name (ps.headD .void) vs
  | `packed.new | `value.default | `RID.new | `Callable.new | `Signal.new => do give (← defaultValue domain name r)
  | `value.encode | `value.encode_array | `value.encode_dict => do
    bounded name (← encode domain name (ps.headD .variant) (arg vs 0))
  | .str `dict _ => dictBulk domain name ps vs
  | .str .anonymous _ | `enum.int => scalars name vs
  | _ =>
    if ((owner name).startsWith "Packed" && hostOp name != "mul") || owner name == "array" || owner name == "packed"
    then arrays name (hostOp name) vs
    else math name (hostOp name) r vs

def makeRule (ps : List Ty) (r : Ty) : Option Construct :=
  match r with
  | .struct_ d _ => some (.fields d)
  | .option _ => some (if ps.isEmpty then .none else .some)
  | .result a b => if a == b then none else some (if ps == [a] then .ok else .err)
  | .array _ => some .array
  | .builtin b => some (.parts b)
  | _ => none

def run (domain : Domain) (name : Lean.Name) (ps : List Ty) (r : Ty) (vs : Values) : Rule → Answer
  | .effect | .unavailable => .error (.missing name)
  | .engine => .error .later
  | .intrinsic => if domain.intrinsic then strict (compute domain name ps r) vs else .error .later
  | .compute =>
    if (name == `divInt || name == `modInt || name == `posmodInt ||
        (Builtin.Host.needsDivisor (hostOp name) && Builtin.ints.any fun b => r == .builtin b)) &&
        !nonzero (arg vs 1) then .error (.fails "IntDivByZero")
    else strict (compute domain name ps r) vs
  | .build op => construct name (ps.headD .void) op vs
  | .make => match makeRule ps r with
    | some op => construct name (ps.headD .void) op vs
    | none => .error (.missing name)
  | .sequence op => sequence domain name (ps.headD .void) op vs
  | .table op => table domain name r op vs
  | .search op => search name op ps vs
  | .transfer op => transfer domain name op ps r vs
  | .compare op => comparison op (arg vs 0) (arg vs 1)

end Folding

def Row.isPure {ps : List Ty} {t : Ty} (r : Row ps t) : Bool :=
  match Folding.rule r.name ps t with
  | .effect => false
  | _ => true

def Row.changes (name : Lean.Name) : Bool :=
  match name with
  | `array.push | `array.insert | `array.remove | `array.swap_all | `array.freeze | `array.append_array
  | `array.assign | `array.fill | `array.resize | `array.sort | `array.sort_custom | `array.shuffle
  | `array.reverse | `array.pop | `array.erase | `packed.push | `packed.insert | `packed.remove | `packed.resize
  | `dict.swap_all | `dict.freeze | `dict.put | `dict.take | `dict.raw.set | `dict.raw.erase | `dict.set
  | `dict.get_or_add | `dict.get_or_put | `dict.erase | `dict.merge | `dict.assign | `dict.sort => true
  | _ =>
    if !(Folding.owner name).startsWith "Packed" then false else
    match Folding.hostOp name with
    | "append" | "append_array" | "push_back" | "insert" | "remove_at" | "resize" | "set"
    | "reverse" | "sort" | "fill" | "clear" => true
    | _ => false

def Row.fold (domain : Folding.Domain) (name : Lean.Name) (ps : List Ty) (r : Ty) (vs : List ConstVal) : Except Stop (ConstVal × ConstVal) :=
  Folding.run domain name ps r vs (Folding.rule name ps r)

end Check
