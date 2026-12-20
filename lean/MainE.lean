import CoreE

open CoreK CoreE

/-- Fixtures live in `tests/core-e` at the repository root. -/
def fixtureDir : System.FilePath := ".." / "tests" / "core-e"

def eFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let files ← dir.readDir
  return (files.map (·.path)).filter (·.extension == some "e") |>.qsort (·.toString < ·.toString)

def name (path : System.FilePath) : String := path.fileName.getD ""

def report (ok : Bool) (path : System.FilePath) (what : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {name path}: {what}"
  return ok

def roundTrip (path : System.FilePath) : IO Bool := do
  let text ← IO.FS.readFile path
  match CoreE.parse text with
  | .error e => report false path e
  | .ok p =>
    let out := p.print
    if out == text then return true
    IO.FS.writeFile (path.withExtension "printed") out
    report false path "printed text differs"

/-- `fmt <in> <out>` writes the canonical text of a program. -/
def format (src dst : String) : IO UInt32 := do
  match CoreE.parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p => IO.FS.writeFile dst p.print; return 0

def main (args : List String) : IO UInt32 := do
  if let ["fmt", src, dst] := args then return ← format src dst
  let mut total := 0
  let mut failed := 0
  for f in ← eFiles fixtureDir do
    total := total + 1
    unless ← roundTrip f do failed := failed + 1
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
