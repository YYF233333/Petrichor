/-
The bytes in which a syntax tree crosses from C++ to Lean, all numbers
little-endian. `src/compiler/syntax/tree_wire.cpp` writes them and `decode`
(Front.TreeDecode) reads them; what they are is said here alone.

A node is a head of 16 bytes (kind, attributes, slot mask, whether it is
damaged, id, first token, last token), then the data of its own tokens, then
its parts in order. The parts of a List kind end with the byte 255, which is no
kind. An operator of a `BinaryChain` is one byte between its operands. So the
bytes hold no count and no size that could disagree with the parts.
-/
import Front.Tree

namespace Syntax
open SyntaxKinds

/-- "PST1". -/
def magic : UInt32 := 0x31545350

def listEnd : UInt8 := 255

mutual

/-- The bytes of a node, then `rest`. -/
def Raw.put : Raw → (rest : Bytes) → Bytes
  | .node kind loc attrs slots data _ _ parts, rest =>
    kind.code :: attrs :: slots :: (if loc.damaged then 1 else 0) ::
      (u32 loc.id ++ (u32 loc.first ++ (u32 loc.stop ++ (data ++
        Raw.putAll parts (match kind.layout with | .slots => rest | .list => listEnd :: rest)))))
  | .op operator, rest => operator.code :: rest

def Raw.putAll : List Raw → (rest : Bytes) → Bytes
  | [], rest => rest
  | part :: parts, rest => part.put (Raw.putAll parts rest)

end

/-- `TreePart` in tree_wire.h. -/
def Root.code : Root → UInt8
  | .file .. => 0
  | .item _ => 1
  | .accessor _ => 2
  | .block _ => 3
  | .expr _ => 4
  | .type _ => 5

def Tree.bytes (tree : Tree) : Bytes :=
  u32 magic ++ (tree.root.code :: (if tree.errors then 1 else 0) :: tree.root.raw.put [])

def encode (tree : Tree) : ByteArray := ⟨tree.bytes.toArray⟩

/-! ## What a decoder owes

`decode` gives the tree, or the place of the byte at which it stopped. -/

/-- It reads back every tree. -/
def ReadsBack (decode : ByteArray → Except Nat Tree) : Prop :=
  ∀ tree, decode (encode tree) = .ok tree

/-- It accepts only what is the encoding of the tree it gives, so whatever no
tree encodes to is refused. -/
def RefusesTheRest (decode : ByteArray → Except Nat Tree) : Prop :=
  ∀ bytes tree, decode bytes = .ok tree → encode tree = bytes

end Syntax
