import Front.InputDecode
import Front.Transcript

/-
Holds what C++ answers about projects to what the theorems of the front end expect
of it. Each argument is a transcript that a test of C++ wrote, or a folder of them.

A transcript in which this finds nothing meets `FactsOk` (`Transcript.facts_ok`), if
it has every fact that there is.

Beside `deck.transcript` there can be a folder `deck` with the inputs of the calls for
its files. Each is held to the facts of the project (`FileInput.check`), which tell
which declarations and bodies it must have.
-/

open Front

/-- What is wrong with the input of a file, by the facts `v`. -/
def wrongInput (v : DeclView) (bytes : ByteArray) : Option String :=
  match InputWire.read InputWire.Get.file bytes with
  | .error place => some s!"the bytes from {place} on are not what Front.InputWire writes"
  | .ok (_, input) =>
    let missing := (v.fact (.members ⟨input.file, 0⟩)).filter fun d => !input.declIds.contains d
    if !missing.isEmpty then some s!"it lacks {reprStr missing}"
    else if input.check v then none
    else some "it has not the declarations and bodies of the file"

/-- What is wrong with one transcript and the inputs with it, or how much it held. -/
def checked (bytes : ByteArray) (inputs : Array (String × ByteArray)) : Except (List String) String :=
  match Wire.transcript.get bytes 0 with
  | .refused place => .error [s!"the bytes from {place} on are not what Front.Wire writes"]
  | .ok t next =>
    if next ≠ bytes.size then .error [s!"{bytes.size - next} bytes follow it"]
    else if Wire.transcript.encode t ≠ bytes then .error ["Lean writes it with other bytes"]
    else
      let v := t.project
      let wrong := t.wrong.map (fun w => s!"{w.condition}: {w.of}") ++
        inputs.toList.filterMap fun (name, bytes) => (wrongInput v bytes).map (s!"{name}: {·}")
      if wrong.isEmpty then
        .ok s!"{t.facts.length} facts, {t.items.length} items, {t.calls.length} calls, {inputs.size} inputs"
      else .error <| wrong.take 20 ++ if wrong.length > 20 then [s!"and {wrong.length - 20} more"] else []

def main (args : List String) : IO UInt32 := do
  let mut files : Array System.FilePath := #[]
  for a in args do
    if ← System.FilePath.isDir a then
      let found := (← System.FilePath.readDir a).map (·.path)
      files := files ++ (found.filter (·.extension == some "transcript")).qsort (·.toString < ·.toString)
    else files := files.push a
  if files.isEmpty then
    IO.eprintln "front-check: no transcript to check"
    return 1
  let mut failed := 0
  for f in files do
    let folder := f.withExtension ""
    let mut inputs := #[]
    if ← folder.isDir then
      for entry in ← folder.readDir do inputs := inputs.push (entry.fileName, ← IO.FS.readBinFile entry.path)
    match checked (← IO.FS.readBinFile f) inputs with
    | .ok held => IO.println s!"{f}: {held}"
    | .error wrong =>
      failed := failed + 1
      for w in wrong do IO.eprintln s!"{f}: {w}"
  IO.println s!"{files.size - failed}/{files.size} transcripts passed"
  return if failed = 0 then 0 else 1
