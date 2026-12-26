import CoreK.Text
import Front.InputDecode
import Front.DeclNames
import Front.Transcript

/-
Holds what C++ answers about projects to what the theorems of the front end expect
of it. Each argument is a transcript that a test of C++ wrote, or a folder of them.

A transcript in which this finds nothing meets `FactsOk` (`Transcript.facts_ok`), if
it has every fact that there is.

Beside `deck.transcript` there can be a folder `deck` with the inputs of the calls for
its files. Each is held to the facts of the project (`FileInput.check`), which tell
which declarations and bodies it must have.

`deck.pieces` has how C++ names the declarations and bodies in an artifact, by which it
finds their lines.
-/

open Front Types

/-- What is wrong with the input of a file, by the facts `v`. -/
def wrongInput (v : DeclView) (bytes : ByteArray) : Option String :=
  match InputWire.read InputWire.Get.file bytes with
  | .error place => some s!"the bytes from {place} on are not what Front.InputWire writes"
  | .ok (_, input) =>
    let missing := (v.fact (.members ⟨input.file, 0⟩)).filter fun d => !input.declIds.contains d
    if !missing.isEmpty then some s!"it lacks {reprStr missing}"
    else if input.check v then none
    else some "it has not the declarations and bodies of the file"

/-- Each declaration and body of the scripts: file, number and name in an artifact. -/
def pieces (t : Transcript) : List (UInt32 × String × String) :=
  let v := t.project
  t.seen.decls.flatMap fun d =>
    (Out.Piece.decl d :: ((v.decl? d).elim [] Decl.roles).map fun r => .body ⟨d, r⟩).map fun p =>
      let (decl, role) := v.pieceText p
      (d.file, toString d.path, s!"{decl}#{(role.map CoreK.Role.show).getD "decl"}")

/-- Where the names in C++ are others. Of two pieces with one name it has one. -/
def wrongPieces (t : Transcript) (text : String) : List String :=
  let lines := (text.splitOn "\n").filter (· != "")
  let there := Std.HashSet.ofList lines
  let named := Std.HashSet.ofList (lines.map fun l => " ".intercalate ((l.splitOn " ").eraseIdx 1))
  let wanted := pieces t
  let all := Std.HashSet.ofList (wanted.map fun (file, path, name) => s!"{file} {path} {name}")
  (there.toList.filter (!all.contains ·)).map (s!"C++ names a piece as Lean does not: {·}") ++
    ((wanted.map fun (file, _, name) => s!"{file} {name}").filter (!named.contains ·)).map (s!"C++ does not name the piece {·}")

/-- What is wrong with one transcript and what is with it, or how much it held. -/
def checked (bytes : ByteArray) (inputs : Array (String × ByteArray)) (names : Option String) : Except (List String) String :=
  match Transcript.ofFile bytes with
  | .error why => .error [why]
  | .ok t =>
    if t.toFile ≠ bytes then .error ["Lean writes it with other bytes"]
    else
      let v := t.project
      let wrong := t.wrong.map (fun w => s!"{w.condition}: {w.of}") ++
        inputs.toList.filterMap fun (name, bytes) => (wrongInput v bytes).map (s!"{name}: {·}")
      let wrong := wrong ++ names.elim [] (wrongPieces t)
      if wrong.isEmpty then
        .ok s!"{t.facts.length} facts, {t.items.length} items, {t.calls.length} calls, {inputs.size} inputs, {names.elim 0 fun _ => (pieces t).length} pieces"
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
  let tasks ← files.mapM fun f => IO.asTask do
    let folder := f.withExtension ""
    let mut inputs := #[]
    if ← folder.isDir then
      for entry in ← folder.readDir do inputs := inputs.push (entry.fileName, ← IO.FS.readBinFile entry.path)
    let named := f.withExtension "pieces"
    let names ← if ← named.pathExists then some <$> IO.FS.readFile named else pure none
    return checked (← IO.FS.readBinFile f) inputs names
  let mut failed := 0
  for f in files, task in tasks do
    match ← IO.ofExcept (← IO.wait task) with
    | .ok held => IO.println s!"{f}: {held}"
    | .error wrong =>
      failed := failed + 1
      for w in wrong do IO.eprintln s!"{f}: {w}"
  IO.println s!"{files.size - failed}/{files.size} transcripts passed"
  return if failed = 0 then 0 else 1
