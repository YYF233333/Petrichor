import Front.Build.Output
import Front.Scene.Wire

/-
The bytes of `PETRICHOR_FRONT_BUILD` (src/admit/front.h), in 32-bit words, little-endian. Bytes
and texts stand behind the count of their bytes, a list behind the count of its items.
-/

namespace Front.Build
open Front.Check.Program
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
  /-- Empty if `done`, and only then. -/
  errors : List String
  /-- These say nothing of the status, and any can have them. -/
  notices : List Told

namespace Wire

def bytes : Read ByteArray := Read.word.bind fun size b i =>
  if i + size.toNat ≤ b.size then .ok (b.extract i (i + size.toNat)) (i + size.toNat) else .refused i

def text : Read String := bytes.bind fun b => Read.ofOption (String.fromUTF8? b)

/-- All of the bytes. None if they are something else. -/
def snapshot (input : ByteArray) : Option Snapshot :=
  let read : Read Snapshot := do
    let debug ← Codec.bool.get
    let scripts ← Codec.getList do return { path := ← text, bytes := ← bytes : Source }
    let world ← (Codec.option Scene.Wire.world).get
    return { debug, scripts, world }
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

/-- 0 for a warning and 1 for a hint, its name, and its text. -/
def putTold (t : Told) (out : ByteArray) : ByteArray :=
  putText t.text (putText t.code (Codec.putWord (if t.hint then 1 else 0) out))

def putBuilt (b : Built) (out : ByteArray) : ByteArray :=
  let out := Codec.putWord (Status.number b.status) (putText b.path out)
  let out := putList putText b.errors (putBytes b.program.lines (putBytes b.program.artifact out))
  putList putTold b.notices out

def putFault (f : Fault) (out : ByteArray) : ByteArray := putText f.text (putText f.code out)

def putGap (g : Gap) (out : ByteArray) : ByteArray := putText g.text (Codec.bool.put g.unsupported out)

def putScene (s : SceneBuilt) (out : ByteArray) : ByteArray :=
  putList putGap s.gaps (putList putTold s.notices (putList putFault s.errors (putText s.path out)))

/-- `scenes` is none where they were not checked, which is not that nothing is wrong: one that was is in the list without
errors too. -/
def answer (bs : List Built) (scenes : Option (List SceneBuilt) := none) : ByteArray :=
  let out := putList putBuilt bs .empty
  match scenes with
  | none => Codec.putWord 0 out
  | some ss => putList putScene ss (Codec.putWord 1 out)

end Wire

end Front.Build
