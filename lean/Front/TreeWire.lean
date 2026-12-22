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
open Types (NameId)

abbrev Bytes := List UInt8

def u32 (n : UInt32) : Bytes :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

def u64 (n : UInt64) : Bytes :=
  u32 n.toUInt32 ++ u32 (n >>> 32).toUInt32

/-- Its length in bytes, then its UTF-8. -/
def text (s : String) : Bytes :=
  u32 s.utf8ByteSize.toUInt32 ++ s.toUTF8.toList

/-- The token (`ValueToken`), then its value. -/
def Literal.bytes : Literal → Bytes
  | .int value => ValueToken.int.code :: 0 :: u64 value.toUInt64
  | .twoTo63 => [ValueToken.int.code, 1]
  | .float bits => ValueToken.float.code :: u64 bits
  | .string value => ValueToken.string.code :: text value
  | .stringName value => ValueToken.stringName.code :: text value
  | .nodePath value => ValueToken.nodePath.code :: text value
  | .bool value => [if value then ValueToken.true.code else ValueToken.false.code]
  | .null => [ValueToken.null.code]
  | .none => [ValueToken.identifier.code]

def Data.bytes : Data → Bytes
  | .nothing => []
  | .name (some ident) => u32 ident.name ++ u32 ident.token
  | .name none => u32 noIndex ++ u32 noIndex
  | .segment id => u32 id
  | .root (some id) => ValueToken.identifier.code :: u32 id
  | .root none => [ValueToken.super.code]
  | .value of => of.bytes
  | .path (some of) => 1 :: text of
  | .path none => [0]
  | .key of => text of
  | .unary op => [op.code]
  | .assign op => [op.code]

/-- "PST1". -/
def magic : UInt32 := 0x31545350

def listEnd : UInt8 := 255

def headBytes (kind : NodeKind) (attrs mask : UInt8) (loc : Loc) : Bytes :=
  kind.code :: attrs :: mask :: (if loc.damaged then 1 else 0) :: (u32 loc.id ++ u32 loc.first ++ u32 loc.stop)

/-- A bit for each part that is there, the first slot's the lowest. -/
def slotMask (parts : List (Option Raw)) : UInt8 :=
  parts.foldr (fun part rest => 2 * rest + if part.isSome then 1 else 0) 0

mutual

def Raw.bytes : Raw → Bytes
  | .slots kind _ loc attrs data a b c d e =>
    headBytes kind attrs (slotMask [a, b, c, d, e]) loc ++ data.bytes
      ++ Raw.slotBytes a ++ Raw.slotBytes b ++ Raw.slotBytes c ++ Raw.slotBytes d ++ Raw.slotBytes e
  | .list kind _ loc attrs data items =>
    headBytes kind attrs 0 loc ++ data.bytes ++ Raw.itemBytes items ++ [listEnd]
  | .chain loc first rest =>
    headBytes .binaryChain 0 0 loc ++ first.bytes ++ Raw.operandBytes rest ++ [listEnd]

def Raw.slotBytes : Option Raw → Bytes
  | some part => part.bytes
  | none => []

def Raw.itemBytes : List Raw → Bytes
  | [] => []
  | item :: rest => item.bytes ++ Raw.itemBytes rest

def Raw.operandBytes : List (BinaryOp × Raw) → Bytes
  | [] => []
  | (op, operand) :: rest => op.code :: operand.bytes ++ Raw.operandBytes rest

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
  u32 magic ++ (tree.root.code :: (if tree.errors then 1 else 0) :: tree.root.raw.bytes)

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
