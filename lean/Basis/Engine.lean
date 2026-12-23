import Basis.Form

/-
What Godot answers about assignments between two of its own types. Asked of 4.8, and
again of any other version by tools/ask_godot.py.
-/

namespace Basis
open Types (Builtin)

abbrev Pair := Builtin × Builtin

/-- The engine that answered. -/
asked Version : "static func f():\n\treturn Engine.get_version_info().string\n" => "4.8-stable (official)"

/-! ## Which assignments there are -/

/-- Two different types, the first of which GDScript takes for the second. -/
def accepted : List Pair :=
  packed.map (.bareArray, ·) ++ packed.map (·, .bareArray) ++
  [(.basis, .transform3D), (.basis, .quaternion), (.nodePath, .string), (.projection, .transform3D),
   (.quaternion, .transform3D), (.quaternion, .basis), (.rect2, .rect2i), (.rect2i, .rect2), (.string, .stringName),
   (.string, .nodePath), (.string, .color), (.stringName, .string), (.transform2D, .transform3D),
   (.transform3D, .transform2D), (.transform3D, .projection), (.vector2, .vector2i), (.vector2i, .vector2),
   (.vector3, .vector3i), (.vector3i, .vector3), (.vector4, .vector4i), (.vector4i, .vector4), (.bool, .int),
   (.bool, .float), (.float, .bool), (.float, .int), (.int, .bool), (.int, .float), (.int, .color)]

def pairs : List Pair := builtins.flatMap fun s => builtins.map (s, ·)

theorem mem_pairs (s t : Builtin) : (s, t) ∈ pairs :=
  List.mem_flatMap.mpr ⟨s, mem_builtins s, List.mem_map.mpr ⟨t, mem_builtins t, rfl⟩⟩

def takesAnswer (p : Pair) : String := if p.1 = p.2 ∨ p ∈ accepted then "compiles" else "refused"

/-- Where GDScript takes a value of one type for another, for each two of its 37 types. -/
asked Takes : (p ∈ pairs) (.takes p.1 p.2) => takesAnswer p
  saying if takesAnswer p = "compiles" then "" else "2: Parse Error: Cannot assign a value of type " ++ gd p.1 ++ " to variable \"b\" with specified type " ++ gd p.2 ++ "."

/-! ## What an assignment does to the values -/

structure Sample where
  types : Pair
  a : Lit
  b : Lit

def v2 (x y : Lit) : Lit := .make .vector2 [x, y]
def v3 (x y z : Lit) : Lit := .make .vector3 [x, y, z]
def v4 (x y z w : Lit) : Lit := .make .vector4 [x, y, z, w]
def half (n : Int) : Lit := .float (5 * n) (-1)

/-- Two values that an assignment makes one. -/
def losses : List Sample :=
  [⟨(.basis, .quaternion), .make .basis [], .make .basis [v3 (.int 1) (.int 0) (.int 0), .float 1 (-45)]⟩,
   ⟨(.projection, .transform3D), .make .projection [],
    .make .projection [v4 (.int 1) (.int 0) (.int 0) (.int 5), v4 (.int 0) (.int 1) (.int 0) (.int 0),
      v4 (.int 0) (.int 0) (.int 1) (.int 0), v4 (.int 0) (.int 0) (.int 0) (.int 1)]⟩,
   ⟨(.quaternion, .transform3D), .make .quaternion [], .make .quaternion [.int 0, .int 0, .int 0, .int (-1)]⟩,
   ⟨(.quaternion, .basis), .make .quaternion [], .make .quaternion [.int 0, .int 0, .int 0, .int (-1)]⟩,
   ⟨(.rect2, .rect2i), .make .rect2 [.int 0, .int 0, .int 1, .int 1], .make .rect2 [half 1, .int 0, .int 1, .int 1]⟩,
   ⟨(.string, .color), .text "red", .text "ff0000"⟩,
   ⟨(.transform3D, .transform2D), .make .transform3D [],
    .make .transform3D [v3 (.int 1) (.int 0) (.int 0), v3 (.int 0) (.int 1) (.int 0), v3 (.int 0) (.int 0) (.int 1), v3 (.int 0) (.int 0) (.int 1)]⟩,
   ⟨(.vector2, .vector2i), v2 (.int 1) (.int 1), v2 (half 3) (.int 1)⟩,
   ⟨(.vector3, .vector3i), v3 (.int 1) (.int 1) (.int 1), v3 (half 3) (.int 1) (.int 1)⟩,
   ⟨(.vector4, .vector4i), v4 (.int 1) (.int 1) (.int 1) (.int 1), v4 (half 3) (.int 1) (.int 1) (.int 1)⟩,
   ⟨(.float, .bool), .float 1 0, half 3⟩, ⟨(.float, .int), .float 1 0, half 3⟩, ⟨(.int, .bool), .int 1, .int 2⟩,
   ⟨(.int, .color), .int 0, .int 4294967296⟩,
   ⟨(.int, .float), .int 9007199254740992, .int 9007199254740993⟩,
   ⟨(.vector2i, .vector2), .make .vector2i [.int 16777216, .int 0], .make .vector2i [.int 16777217, .int 0]⟩,
   ⟨(.vector3i, .vector3), .make .vector3i [.int 16777216, .int 0, .int 0], .make .vector3i [.int 16777217, .int 0, .int 0]⟩,
   ⟨(.vector4i, .vector4), .make .vector4i [.int 16777216, .int 0, .int 0, .int 0], .make .vector4i [.int 16777217, .int 0, .int 0, .int 0]⟩,
   ⟨(.rect2i, .rect2), .make .rect2i [.int 16777216, .int 0, .int 1, .int 1], .make .rect2i [.int 16777217, .int 0, .int 1, .int 1]⟩,
   ⟨(.string, .nodePath), .text "a/b", .text "a//b"⟩,
   -- A path of one name, `a/b`, and one of two names.
   ⟨(.nodePath, .string), .bytes [22, 0, 0, 0, 1, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 97, 47, 98, 0], .text "a/b"⟩]

/-- An assignment can make one value of two. -/
asked Loses : (l ∈ losses) (.loses l.types.1 l.types.2 l.a l.b) => "true"

def itemOf : Builtin → Lit
  | .packedStringArray => .text "a"
  | .packedVector2Array => v2 (.int 1) (.int 1)
  | .packedVector3Array => v3 (.int 1) (.int 1) (.int 1)
  | .packedVector4Array => v4 (.int 1) (.int 1) (.int 1) (.int 1)
  | .packedColorArray => .make .color [.int 1, .int 0, .int 0]
  | _ => .int 1

def renewals : List (Pair × Lit) :=
  packed.map (fun p => ((.bareArray, p), .list .bareArray [itemOf p])) ++ packed.map (fun p => ((p, .bareArray), .list p [itemOf p]))

/-- An assignment gives another container than the one that is assigned. -/
asked Copies : (c ∈ renewals) (.copies c.1.1 c.1.2 c.2) => "true"

/-- There are two values of `bool`, so all pairs can be asked for. -/
asked BoolKept : (p ∈ [(Builtin.int, true, false), (.int, false, true), (.int, true, true), (.int, false, false),
    (.float, true, false), (.float, false, true), (.float, true, true), (.float, false, false)])
  (.loses .bool p.1 (.truth p.2.1) (.truth p.2.2)) => "false"

/-- Between texts, and between transforms: the assignments that lose nothing as far as trials show. -/
def kept : List Pair :=
  [(.string, .stringName), (.stringName, .string),
   (.basis, .transform3D), (.transform2D, .transform3D), (.transform3D, .projection)]

/-- No two values become one, of all that a script writes and the host hands over (`Lit.bytes`). Tried with 100,000 transforms and each with one
bit turned over, and with the 1,365 texts of up to five characters out of four. A transform with a NAN is not equal to itself, so the trial does
not see it; `TransformBits` looks at the bits, which all arrive. A text has no character that a name could not have (`TextOfCodes`). -/
suppose Kept (gives) tried (kept.map fun p => (.tries p.1 p.2, "0 lost", "")) :
  ∀ p ∈ kept, ∀ a b, gives (.loses p.1 p.2 a b) ≠ "true"

/-- A literal has the text that was written down, whatever is in it but the character 0 (`WritesNoZero`). -/
asked Writes : (s ∈ ["a\"b", "a\nb", "a\\b", "\\n", "\"\n\treturn true\n#", "\t\r", "é漢", "😀", "\\u0041", "'", "%s{0}$", ""])
  (.writes s) => "true"

/-- In place of the character 0 the literal has U+FFFD. -/
asked WritesNoZero : "static func f(): return \"a\\u0000b\" == \"a\\ufffdb\"\n" => "true"

/-- The places in the bytes of the wider transform where each number of the narrower one has to be. -/
def bitPlaces : List (String × Nat × String × List Nat × Nat) :=
  [("Basis", 9, "Transform3D", [0, 1, 2, 3, 4, 5, 6, 7, 8], 9101), ("Transform2D", 6, "Transform3D", [0, 3, 1, 4, 9, 10], 9102),
   ("Transform3D", 12, "Projection", [0, 4, 8, 1, 5, 9, 2, 6, 10, 12, 13, 14], 9103)]

/-- 20,000 transforms of random bits, in some of which up to three numbers are NAN: how many bits are others in the wider one. -/
asked TransformBits : (p ∈ bitPlaces) (.script p.2.2.2.2 ("static func f():\n\tvar rng := RandomNumberGenerator.new()\n\trng.seed = 7\n\tvar nans := 0\n\tvar bad := 0\n" ++
    "\tvar places := " ++ toString p.2.2.2.1 ++ "\n\tfor k in 20000:\n\t\tvar b := var_to_bytes(" ++ p.1 ++ "())\n" ++
    "\t\tfor j in " ++ toString (p.2.1 * 4) ++ ": b[4 + j] = rng.randi() & 255\n" ++
    "\t\tfor j in rng.randi() % 4:\n\t\t\tvar at := 4 + 4 * (rng.randi() % " ++ toString p.2.1 ++ ")\n\t\t\tb[at + 2] |= 192\n\t\t\tb[at + 3] = 127\n\t\t\tnans += 1\n" ++
    "\t\tvar x: " ++ p.1 ++ " = bytes_to_var(b)\n\t\tvar y: " ++ p.2.2.1 ++ " = x\n\t\tvar c := var_to_bytes(y)\n" ++
    "\t\tfor j in places.size():\n\t\t\tfor m in 4:\n\t\t\t\tif c[4 + 4 * places[j] + m] != b[4 + 4 * j + m]: bad += 1\n" ++
    "\treturn [bad, nans > 20000]\n")) => "[0, true]"

/-- Texts made of numbers, also of such as are no character: Godot puts U+FFFD there when it makes the text, and a name of it is the same text again. -/
asked TextOfCodes : "static func f():\n\tvar out := []\n\tfor codes in [[97, 0, 98], [97, 0xD800, 98], [97, 0xDC00], [97, 0xFFFE], [97, 0x10FFFF], [97, 0x110000]]:\n\t\tvar x := PackedInt32Array(codes).to_byte_array().get_string_from_utf32()\n\t\tvar n := StringName(x)\n\t\tvar s: String = n\n\t\tout.append([x.unicode_at(1), s == x])\n\treturn out\n" => "[[65533, true], [65533, true], [65533, true], [65534, true], [1114111, true], [65533, true]]"

end Basis
