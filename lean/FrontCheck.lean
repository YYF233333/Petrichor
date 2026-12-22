import Front.Transcript

/-
Holds what C++ answers about projects to what the theorems of the front end expect
of it. Each argument is a transcript that a test of C++ wrote, or a folder of them.

A transcript in which this finds nothing meets `FactsOk` (`Transcript.facts_ok`), if
it has every fact that there is.
-/

open Front

/-- What is wrong with one transcript, or how much it held. -/
def checked (bytes : ByteArray) : Except (List String) String :=
  match Wire.transcript.get bytes 0 with
  | .refused place => .error [s!"the bytes from {place} on are not what Front.Wire writes"]
  | .ok t next =>
    if next ≠ bytes.size then .error [s!"{bytes.size - next} bytes follow it"]
    else if Wire.transcript.encode t ≠ bytes then .error ["Lean writes it with other bytes"]
    else match t.wrong with
      | [] => .ok s!"{t.facts.length} facts, {t.items.length} items, {t.calls.length} calls"
      | wrong => .error <| (wrong.take 20).map (fun w => s!"{w.condition}: {w.of}") ++
          if wrong.length > 20 then [s!"and {wrong.length - 20} more"] else []

def main (args : List String) : IO UInt32 := do
  let mut files : Array System.FilePath := #[]
  for a in args do
    if ← System.FilePath.isDir a then
      files := files ++ ((← System.FilePath.readDir a).map (·.path)).qsort (·.toString < ·.toString)
    else files := files.push a
  if files.isEmpty then
    IO.eprintln "front-check: no transcript to check"
    return 1
  let mut failed := 0
  for f in files do
    match checked (← IO.FS.readBinFile f) with
    | .ok held => IO.println s!"{f}: {held}"
    | .error wrong =>
      failed := failed + 1
      for w in wrong do IO.eprintln s!"{f}: {w}"
  IO.println s!"{files.size - failed}/{files.size} transcripts passed"
  return if failed = 0 then 0 else 1
