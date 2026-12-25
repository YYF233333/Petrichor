import Front.Codec
import Front.Build.Contract

/-
The bytes of `PETRICHOR_FRONT_BUILD` (src/admit/front.h), in 32-bit words, little-endian. Bytes
and texts stand behind the count of their bytes, a list behind the count of its items.
-/

namespace Front.Build
open Syntax (Read)

/-- What became of a script. The numbers are those of the answer. -/
inductive Status where
  | done
  /-- There is an error in the source. -/
  | invalid
  /-- The compiler does not support something in it yet. -/
  | unsupported

structure Built where
  path   : String
  status : Status
  /-- Empty unless `done`. -/
  program : Emitted
  /-- Empty if `done`. -/
  errors : List String

namespace Wire

def bytes : Read ByteArray := Read.word.bind fun size b i =>
  if i + size.toNat ≤ b.size then .ok (b.extract i (i + size.toNat)) (i + size.toNat) else .refused i

def text : Read String := bytes.bind fun b => Read.ofOption (String.fromUTF8? b)

/-- All of the bytes. None if they are something else. -/
def snapshot (input : ByteArray) : Option Snapshot :=
  let read : Read Snapshot := do
    let debug ← Codec.bool.get
    let scripts ← Codec.getList do return { path := ← text, bytes := ← bytes : Source }
    return { debug, scripts }
  match read input 0 with
  | .ok s next => if next = input.size then some s else none
  | .refused _ => none

def putBytes (b out : ByteArray) : ByteArray := Codec.putNat b.size out ++ b
def putText (s : String) : ByteArray → ByteArray := putBytes s.toUTF8

def Status.number : Status → UInt32
  | .done => 0
  | .invalid => 1
  | .unsupported => 2

def putList {α : Type} (put : α → ByteArray → ByteArray) (as : List α) (out : ByteArray) : ByteArray :=
  Codec.putMany put as (Codec.putNat as.length out)

def putBuilt (b : Built) (out : ByteArray) : ByteArray :=
  let out := Codec.putWord (Status.number b.status) (putText b.path out)
  putList putText b.errors (putBytes b.program.lines (putBytes b.program.artifact out))

def answer (bs : List Built) : ByteArray := putList putBuilt bs .empty

end Wire

end Front.Build
