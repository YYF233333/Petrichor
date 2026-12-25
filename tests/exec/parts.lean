import CoreK.Parts
import KArtifact.Codec

/-!
    lean --run parts.lean WHOLE.k PART.k=OUT.petk ...

Writes the artifacts of programs that the tests have in several files, with what vouches for them,
as the compiler does (lean/Front/Build/Link.lean): the whole may run, and these are its parts. One
that may run by itself says so. Nothing is written if `checkParts` finds that they are none.
-/

open CoreK

def program (path : String) : IO Program := do
  match parse (← IO.FS.readFile path) with
  | .ok p => return p
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  let whole :: parts := args | throw (IO.userError "parts.lean WHOLE.k PART.k=OUT.petk ...")
  let parts ← parts.mapM fun arg => match arg.splitOn "=" with
    | [path, out] => return (← program path, out)
    | _ => throw (IO.userError s!"{arg} is not PART.k=OUT.petk")
  if let .error e := (← program whole).checkParts (parts.map (·.1)).toArray then throw (IO.userError s!"{whole}: {e}")
  for (p, out) in parts do
    IO.FS.writeBinFile out (← IO.ofExcept (KArtifact.encode p (if (check p).isOk then .whole else .part)))
  return 0
