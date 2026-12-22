import Front.TreeDecode

/-!
`syntax-check <file>` reads the trees that the C++ encoder wrote (each its
length in four bytes, then its bytes: tests/compiler/syntax/test_tree_wire.cpp)
and holds each to `Syntax.Tree` and `Syntax.encode`. It exits with the number of
trees that fail, at most 100.
-/

namespace SyntaxCheck
open Syntax

def problem (bytes : ByteArray) : Option String :=
  match readRaw bytes with
  | .error place => some s!"no nodes from byte {place} of {bytes.size}"
  | .ok (code, errors, r) =>
    match r.nodes.find? (fun node => !node.keeps || !(errors || node.isWhole)) with
    | some node => some s!"node {node.loc.id}, a {repr node.kind}, does not {if node.keeps then "stand without an error" else "keep the conditions"}"
    | none =>
      if !r.isValid errors then some "the ids do not count from 0 upwards" else
      match Root.ofRaw? code r with
      | none => some "a node is of no form"
      | some root =>
        let again : Bytes := u32 magic ++ (root.code :: (if errors then 1 else 0) :: root.raw.bytes)
        if (⟨again.toArray⟩ : ByteArray) != bytes then some "encodes to other bytes" else none

/-- What a run has seen: how many trees, how many of them fail, the bytes and the
nanoseconds of `readRoot`. -/
structure Seen where
  count : Nat := 0
  failed : Nat := 0
  bytes : Nat := 0
  time : Nat := 0

partial def run (file : IO.FS.Handle) (seen : Seen) : IO Seen := do
  let head ← file.read 4
  if head.size < 4 then return seen
  let size := (Read.join head[0]! head[1]! head[2]! head[3]!).toNat
  let mut bytes := ByteArray.emptyWithCapacity size
  while bytes.size < size do
    let more ← file.read (size - bytes.size).toUSize
    if more.isEmpty then throw (IO.userError "the file ends inside a tree")
    bytes := bytes ++ more
  let start ← IO.monoNanosNow
  let root ← IO.lazyPure fun _ => readRoot bytes
  let time := (← IO.monoNanosNow) - start
  if !root.isOk && seen.failed < 20 then IO.println s!"tree {seen.count}: refused"
  let seen := { seen with count := seen.count + 1, bytes := seen.bytes + size, time := seen.time + time }
  match problem bytes with
  | none => run file seen
  | some what =>
    if seen.failed < 20 then IO.println s!"tree {seen.count - 1}: {what}"
    run file { seen with failed := seen.failed + 1 }

end SyntaxCheck

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: syntax-check <file>")
  let seen ← IO.FS.withFile path .read fun file => SyntaxCheck.run file {}
  IO.println s!"{seen.count - seen.failed}/{seen.count} trees passed; {seen.bytes} bytes read in {seen.time / 1000000} ms"
  return min seen.failed 100 |>.toUInt32
