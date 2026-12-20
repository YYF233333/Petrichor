import CoreK

open CoreK

/-- Fixtures live in `tests/core-k` at the repository root. -/
def fixtureDir : System.FilePath := ".." / "tests" / "core-k"

def roundTrip (path : System.FilePath) : IO Bool := do
  let text ← IO.FS.readFile path
  match parse text with
  | .error e =>
    IO.println s!"FAIL {path.fileName.getD ""}: {e}"
    return false
  | .ok p =>
    let out := p.print
    if out == text then
      IO.println s!"ok   {path.fileName.getD ""} round trip"
      return true
    IO.println s!"FAIL {path.fileName.getD ""}: printed text differs"
    IO.FS.writeFile (path.withExtension "printed") out
    return false

/-- `fmt <in> <out>` writes the canonical text of a program. -/
def format (src dst : String) : IO UInt32 := do
  match parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p => IO.FS.writeFile dst p.print; return 0

def main (args : List String) : IO UInt32 := do
  if let ["fmt", src, dst] := args then return ← format src dst
  let files ← (fixtureDir / "roundtrip").readDir
  let files := (files.map (·.path)).filter (·.extension == some "k") |>.qsort (·.toString < ·.toString)
  let mut failed := 0
  for f in files do
    unless ← roundTrip f do failed := failed + 1
  IO.println s!"{files.size - failed}/{files.size} passed"
  return if failed == 0 then 0 else 1
