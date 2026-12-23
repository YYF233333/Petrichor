import Types.Spec.Cap

/-
What the engine is asked. A question is data, and `Question.code` is the script
that tools/ask_godot.py runs for it, so a premise about an answer says what was
asked. The answers are in godot-4.8.json.
-/

namespace Basis
open Types (Builtin)

/-- The name of a type in GDScript. -/
def gd : Builtin → String
  | .bool => "bool" | .int => "int" | .float => "float" | .string => "String" | .stringName => "StringName"
  | .nodePath => "NodePath" | .rid => "RID" | .vector2 => "Vector2" | .vector2i => "Vector2i" | .vector3 => "Vector3"
  | .vector3i => "Vector3i" | .vector4 => "Vector4" | .vector4i => "Vector4i" | .rect2 => "Rect2" | .rect2i => "Rect2i"
  | .transform2D => "Transform2D" | .transform3D => "Transform3D" | .plane => "Plane" | .quaternion => "Quaternion"
  | .aabb => "AABB" | .basis => "Basis" | .projection => "Projection" | .color => "Color" | .bareArray => "Array"
  | .bareDict => "Dictionary" | .bareCallable => "Callable" | .bareSignal => "Signal"
  | .packedByteArray => "PackedByteArray" | .packedInt32Array => "PackedInt32Array" | .packedInt64Array => "PackedInt64Array"
  | .packedFloat32Array => "PackedFloat32Array" | .packedFloat64Array => "PackedFloat64Array"
  | .packedStringArray => "PackedStringArray" | .packedVector2Array => "PackedVector2Array"
  | .packedVector3Array => "PackedVector3Array" | .packedVector4Array => "PackedVector4Array"
  | .packedColorArray => "PackedColorArray"

def builtins : List Builtin :=
  [.bool, .int, .float, .string, .stringName, .nodePath, .rid, .vector2, .vector2i, .vector3, .vector3i, .vector4, .vector4i,
   .rect2, .rect2i, .transform2D, .transform3D, .plane, .quaternion, .aabb, .basis, .projection, .color, .bareArray, .bareDict,
   .bareCallable, .bareSignal, .packedByteArray, .packedInt32Array, .packedInt64Array, .packedFloat32Array, .packedFloat64Array,
   .packedStringArray, .packedVector2Array, .packedVector3Array, .packedVector4Array, .packedColorArray]

theorem mem_builtins (b : Builtin) : b ∈ builtins := by cases b <;> decide

def packed : List Builtin :=
  [.packedByteArray, .packedInt32Array, .packedInt64Array, .packedFloat32Array, .packedFloat64Array, .packedStringArray,
   .packedVector2Array, .packedVector3Array, .packedVector4Array, .packedColorArray]

/-! ## Values as data

A premise that speaks of all values must not take strings of code: with a line
break and `return true` in place of a value, the engine answers "true" to every
question. So a value is a `Lit`, and `Lit.code` writes it down. -/

inductive Lit where
  | truth (b : Bool)
  | int (n : Int)
  /-- `m` times ten to the `e`. -/
  | float (m e : Int)
  | text (s : String)
  /-- By the constructor of a type. -/
  | make (b : Builtin) (args : List Lit)
  /-- A new array of a type. -/
  | list (b : Builtin) (items : List Lit)
  /-- What Godot reads from these bytes. So a `Lit` is also a value that no script writes down and the host can hand over. -/
  | bytes (bs : List UInt8)
  deriving Inhabited

def hexDigits : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => hexDigits k (n / 16) ++ [Nat.digitChar (n % 16)]

/-- Letters, digits and a few signs stand for themselves, and every other
character is written by its number, so no text ends the literal it is in. -/
def charCode (c : Char) : String :=
  if c.isAlphanum || " /_.-:@".toList.contains c then c.toString
  else if c.toNat < 0x10000 then "\\u" ++ String.ofList (hexDigits 4 c.toNat)
  else "\\U" ++ String.ofList (hexDigits 6 c.toNat)

def textCode (s : String) : String := "\"" ++ String.join (s.toList.map charCode) ++ "\""

mutual
def Lit.code : Lit → String
  | .truth b => if b then "true" else "false"
  | .int n => toString n
  | .float m e => toString m ++ "e" ++ toString e
  | .text s => textCode s
  | .make b args => gd b ++ "(" ++ ", ".intercalate (Lit.codes args) ++ ")"
  | .list b items => (if b = .bareArray then "" else gd b ++ "(") ++ "[" ++ ", ".intercalate (Lit.codes items) ++ "]" ++
      if b = .bareArray then "" else ")"
  | .bytes bs => "bytes_to_var(PackedByteArray([" ++ ", ".intercalate (bs.map toString) ++ "]))"

def Lit.codes : List Lit → List String
  | [] => []
  | l :: ls => l.code :: Lit.codes ls
end

/-! ## Types in place of each other -/

/-- What is tried of the types that GDScript has: the engine's own, two enums, three typed containers and two classes. -/
inductive Tried where
  | own (b : Builtin) | variant | enum (second : Bool) | array (b : Builtin) | dict | node | node2D
  deriving DecidableEq

def Tried.code : Tried → String
  | .own b => gd b | .variant => "Variant" | .enum b => if b then "F" else "E" | .array b => "Array[" ++ gd b ++ "]"
  | .dict => "Dictionary[int, int]" | .node => "Node" | .node2D => "Node2D"

def samples : List Tried :=
  builtins.map .own ++ [.variant, .enum false, .enum true, .array .int, .array .float, .dict, .node, .node2D]

def triedPairs : List (Tried × Tried) := samples.flatMap fun s => samples.map (s, ·)

/-- Where Godot sees the same value under both, and every `s` is a `t`. -/
def Tried.same : Tried → Tried → Bool
  | _, .variant | .enum _, .own .int | .array _, .own .bareArray | .dict, .own .bareDict | .node2D, .node => true
  | s, t => s = t

/-- Where only a look at the value says whether it is a `t`. -/
def Tried.unproved : Tried → Tried → Bool
  | .own .int, .enum _ | .own .bareArray, .array _ | .own .bareDict, .dict => true
  | _, _ => false

/-! ## Questions -/

inductive Compare where
  | eq | lt
  deriving DecidableEq

def Compare.code : Compare → String
  | .eq => "==" | .lt => "<"

inductive Question where
  /-- A script. The number only tells the scripts apart where Lean compares questions. -/
  | script (id : Nat) (code : String)
  /-- Does GDScript take an `s` where a `t` is declared? -/
  | takes (s t : Builtin)
  /-- May one write `t(a)` for an `a: s`? -/
  | makes (s t : Builtin)
  /-- Are the values `a` and `b` of type `s` different, and the same as a `t`? -/
  | loses (s t : Builtin) (a b : Lit)
  /-- Does the array `a` of type `s` keep its length when the `t` that it became gets one item more? -/
  | copies (s t : Builtin) (a : Lit)
  /-- The same as `loses` for many values: how many pairs became one. -/
  | tries (s t : Builtin)
  /-- Does GDScript take the comparison of an `s` with a `t`? -/
  | compares (c : Compare) (s t : Builtin)
  /-- May a method below have `x: t` for `x: s` above, and `-> s` for `-> t`? Asked apart, Godot takes both or none for each pair. -/
  | stands (s t : Tried)
  /-- Is the text of the literal the text that was written down? -/
  | writes (s : String)
  deriving Inhabited

/-- The script of `tries`. Transforms: 100,000 values of random bits, and beside
each the value with one bit turned over. Texts: all of up to five characters out
of `a`, `/`, `:` and `.`, each result held against those before it. -/
def trial (s t : Builtin) : String :=
  let transform (kind numbers : Nat) :=
    "static func f():\n\tvar rng := RandomNumberGenerator.new()\n\trng.seed = 1\n\tvar lost := 0\n\tvar differ := 0\n" ++
    "\tfor i in 100000:\n\t\tvar bytes := PackedByteArray([" ++ toString kind ++ ", 0, 0, 0])\n" ++
    "\t\tfor j in " ++ toString (numbers * 4) ++ ":\n\t\t\tbytes.append(rng.randi() & 255)\n" ++
    "\t\tvar other := bytes.duplicate()\n\t\tvar bit := rng.randi() % " ++ toString (numbers * 32) ++ "\n" ++
    "\t\tother[4 + bit / 8] ^= 1 << (bit % 8)\n" ++
    "\t\tvar x: " ++ gd s ++ " = bytes_to_var(bytes)\n\t\tvar y: " ++ gd s ++ " = bytes_to_var(other)\n" ++
    "\t\tvar p: " ++ gd t ++ " = x\n\t\tvar q: " ++ gd t ++ " = y\n" ++
    "\t\tif x != y:\n\t\t\tdiffer += 1\n\t\t\tif p == q:\n\t\t\t\tlost += 1\n" ++
    "\treturn \"%d lost\" % lost if differ > 90000 else \"only %d differ\" % differ\n"
  match s with
  | .transform2D => transform 11 6
  | .basis => transform 17 9
  | .transform3D => transform 18 12
  | _ =>
    "static func f():\n\tvar texts: Array[String] = [\"\"]\n\tfor i in 1365:\n\t\tif texts[i].length() < 5:\n" ++
    "\t\t\tfor c: String in [\"a\", \"/\", \":\", \".\"]:\n\t\t\t\ttexts.append(texts[i] + c)\n" ++
    "\tvar lost := 0\n\tvar seen := {}\n\tfor text in texts:\n" ++
    "\t\tvar x: " ++ gd s ++ " = " ++ gd s ++ "(text)\n\t\tvar p: " ++ gd t ++ " = x\n" ++
    "\t\tif p in seen and seen[p] != x:\n\t\t\tlost += 1\n\t\tseen[p] = x\n" ++
    "\treturn \"%d lost\" % lost if texts.size() == 1365 else \"only %d texts\" % texts.size()\n"

def Question.code : Question → String
  | .stands s t =>
    "enum E { A, B }\nenum F { A, B }\nclass C:\n\tfunc m(x: " ++ s.code ++ "): pass\n\tfunc n() -> " ++ t.code ++ ":\n\t\tvar r: " ++ t.code ++
      "\n\t\treturn r\nclass D extends C:\n\tfunc m(x: " ++ t.code ++ "): pass\n\tfunc n() -> " ++ s.code ++ ":\n\t\tvar r: " ++ s.code ++ "\n\t\treturn r\n"
  | .script _ code => code
  | .makes s t => "static func g(a: " ++ gd s ++ "): return " ++ gd t ++ "(a)\n"
  | .takes s t => "static func g(a: " ++ gd s ++ "):\n\tvar b: " ++ gd t ++ " = a\n\treturn b\n"
  | .loses s t a b =>
    "static func f():\n\tvar x: " ++ gd s ++ " = " ++ a.code ++ "\n\tvar y: " ++ gd s ++ " = " ++ b.code ++
    "\n\tvar p: " ++ gd t ++ " = x\n\tvar q: " ++ gd t ++ " = y\n\treturn x != y and p == q\n"
  | .copies s t a =>
    "static func f():\n\tvar x: " ++ gd s ++ " = " ++ a.code ++ "\n\tvar n := x.size()\n\tvar y: " ++ gd t ++
    " = x\n\ty.append(y[0])\n\treturn y.size() == n + 1 and x.size() == n\n"
  | .tries s t => trial s t
  | .compares c s t => "static func g(a: " ++ gd s ++ ", b: " ++ gd t ++ "):\n\treturn a " ++ c.code ++ " b\n"
  | .writes s =>
    "static func f():\n\tvar x := " ++ textCode s ++ "\n\tvar codes := []\n\tfor c in x:\n\t\tcodes.append(c.unicode_at(0))\n" ++
    "\treturn codes == [" ++ ", ".intercalate (s.toList.map fun c => toString c.toNat) ++ "]\n"

end Basis
