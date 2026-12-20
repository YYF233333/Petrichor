import CoreK

open CoreK

/-- Fixtures live in `tests/core-k` at the repository root. -/
def fixtureDir : System.FilePath := ".." / "tests" / "core-k"

def kFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let files ← dir.readDir
  return (files.map (·.path)).filter (·.extension == some "k") |>.qsort (·.toString < ·.toString)

def name (path : System.FilePath) : String := path.fileName.getD ""

def report (ok : Bool) (path : System.FilePath) (what : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {name path}: {what}"
  return ok

def roundTrip (path : System.FilePath) : IO Bool := do
  let text ← IO.FS.readFile path
  match parse text with
  | .error e => report false path e
  | .ok p =>
    let out := p.print
    if out == text then return true
    IO.FS.writeFile (path.withExtension "printed") out
    report false path "printed text differs"

def accepts (path : System.FilePath) : IO Bool := do
  match parse (← IO.FS.readFile path) with
  | .error e => report false path e
  | .ok p =>
    match check p with
    | .ok () => report true path "accepted"
    | .error v => report false path v.show

/-- `<rule>.<code>[.<note>].k` must be rejected by that rule and check. -/
def rejects (path : System.FilePath) : IO Bool := do
  let parts := ((path.fileStem.getD "").splitOn ".")
  let (rule, code) := (parts.getD 0 "", parts.getD 1 "")
  match parse (← IO.FS.readFile path) with
  | .error e => report false path e
  | .ok p =>
    match check p with
    | .ok () => report false path "accepted"
    | .error v =>
      report (v.rule.name == rule && v.code == code) path v.show

/-- Rejections that the text form cannot express: a target block that does not
exist, and a recorded dominator tree that an edge leaves. -/
def internalRejects : IO Nat := do
  let path := fixtureDir / "check" / "accept" / "adopt.k"
  let .ok p := parse (← IO.FS.readFile path) | throw (IO.userError "adopt.k does not parse")
  let mut failed := 0
  -- An unreachable block of `sum` jumps to a block index past the end. (From a
  -- reachable block the dominator validation reports such an edge first.)
  let e := p.entries[0]!
  let bad : Block := { name := "dead", params := #[], stmts := #[], edge := .jump { block := 99, args := #[] } }
  let p1 := { p with entries := p.entries.set! 0 { e with blocks := e.blocks.push bad } }
  match check p1 with
  | .error v => if v.code != "no-block" then failed := failed + 1; IO.println s!"FAIL no-block: {v.show}"
  | .ok () => failed := failed + 1; IO.println "FAIL no-block: accepted"
  -- Claim that `done` of `sum` is dominated by `body`, which the edge from `loop` leaves.
  let cx := ctxOf p 0
  let dom := { cx.dom with idom := cx.dom.idom.set! 3 2, depth := cx.dom.depth.set! 3 3 }
  match validateDom { cx with dom } with
  | .error v => if v.code != "dominance" then failed := failed + 1; IO.println s!"FAIL dominance: {v.show}"
  | .ok () => failed := failed + 1; IO.println "FAIL dominance: accepted"
  return failed

/-- `check <file>` prints the first violation. -/
def checkFile (src : String) : IO UInt32 := do
  match parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p =>
    match check p with
    | .ok () => IO.println "accepted"; return 0
    | .error v => IO.println v.show; return 1

/-- `fmt <in> <out>` writes the canonical text of a program. -/
def format (src dst : String) : IO UInt32 := do
  match parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p => IO.FS.writeFile dst p.print; return 0

def main (args : List String) : IO UInt32 := do
  if let ["fmt", src, dst] := args then return ← format src dst
  if let ["check", src] := args then return ← checkFile src
  let mut total := 0
  let mut failed := 0
  let groups : List (System.FilePath × (System.FilePath → IO Bool)) :=
    [(fixtureDir / "roundtrip", roundTrip), (fixtureDir / "check" / "accept", accepts),
     (fixtureDir / "check" / "reject", rejects)]
  for (dir, run) in groups do
    for f in ← kFiles dir do
      total := total + 1
      unless (← roundTrip f) && (← run f) do failed := failed + 1
  total := total + 2
  failed := failed + (← internalRejects)
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
