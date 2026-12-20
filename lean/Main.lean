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

/-! ## Runs -/

def CoreK.Value.show : Value → String
  | .int v => toString v.toInt
  | .bool b => toString b
  | .obj o => s!"obj{o}"
  | .fault n => s!"fault{n}"
  | .reason n => s!"reason{n}"
  | .site => "site"
  | .ticket n => s!"ticket{n}"
  | .empty => "Empty"
  | .full v => s!"Full({v.show})"

def showStatus : Status → String
  | .run => "running"
  | .done k vs given => s!"{k.tag}({", ".intercalate (vs.map Value.show)}) gives {given}"
  | .stuck why => s!"stuck {repr why}"

/-- Steps until the run ends, answering each request with the next scripted input. -/
def runScript (p : Program) : Nat → State → List Input → State
  | 0, st, _ => st
  | fuel + 1, st, script =>
    match st.status with
    | .run =>
      match awaits p st, script with
      | .nothing, _ => runScript p fuel (step p st .none) script
      | _, i :: rest => runScript p fuel (step p st i) rest
      | _, [] => st
    | _ => st

structure RunCase where
  file : String
  entry : String
  args : List Value
  store : List ((String × List Value) × Value) := []
  script : List Input := []
  expect : String

def storeOf (p : Program) (xs : List ((String × List Value) × Value)) : Store :=
  xs.foldl (init := {}) fun m ((name, loc), v) =>
    m.insert (UInt32.ofNat ((p.storages.findIdx? (·.name == name)).getD 0), loc) v

def runCase (c : RunCase) : IO Bool := do
  let path := fixtureDir / "check" / c.file
  let .ok p := parse (← IO.FS.readFile path) | report false path "does not parse"
  let some eid := p.entries.findIdx? (·.name == c.entry) | report false path s!"no entry {c.entry}"
  let st := runScript p 10000 (start p eid c.args (storeOf p c.store)) c.script
  let got := showStatus st.status
  report (got == c.expect) path s!"run {c.entry}: {got}"

def reply (idx : Nat) (vs : List Value) : Input := .reply idx vs {}

/-- Accepted programs run to their exits; rejected ones show the stuck state
their rejection stands for. -/
def runCases : List RunCase := [
  { file := "accept/adopt.k", entry := "sum", args := [.int 5], expect := "ok(10) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [.obj 1, .int 3]
    script := [reply 0 [.obj 2], reply 0 [.ticket 7], .resume (.int 4) {}, reply 0 []]
    expect := "ok(6) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [.obj 1, .int 3]
    script := [reply 0 [.obj 2], reply 0 [.ticket 7], .stop (.reason 1) {}, reply 0 []]
    expect := "stop(reason1) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [.obj 1, .int 3]
    script := [reply 1 [.fault 5], reply 0 []]
    expect := "fault(fault5) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [.obj 1, .int 3]
    store := [(("child", [.obj 1]), .obj 9)], script := [reply 0 []]
    expect := "ok(3) gives []" },
  { file := "accept/clear.k", entry := "clear", args := [.obj 1]
    store := [(("child", [.obj 1]), .obj 5)], script := [reply 0 [], reply 0 []]
    expect := "ok(true) gives []" },
  { file := "reject/inv1.operand.dominance.k", entry := "sum", args := [.int 0]
    expect := "stuck CoreK.Stuck.undefined" },
  { file := "reject/inv2.leak.ok.k", entry := "adopt", args := [.obj 1, .int 3]
    store := [(("child", [.obj 1]), .obj 9)], expect := "stuck CoreK.Stuck.leak" },
  { file := "reject/inv2.edge-holds.double-release.k", entry := "adopt", args := [.obj 1, .int 3]
    store := [(("child", [.obj 1]), .obj 9)], script := [reply 0 [], reply 0 []]
    expect := "stuck CoreK.Stuck.unheld" },
  { file := "reject/inv2.take-unheld.k", entry := "adopt", args := [.obj 1, .int 3]
    store := [(("child", [.obj 1]), .obj 9)], script := [reply 0 []]
    expect := "stuck CoreK.Stuck.unheld" },
  { file := "reject/inv2.store-unheld.k", entry := "adopt", args := [.obj 1, .int 3]
    script := [reply 0 [.obj 2]]
    expect := "stuck CoreK.Stuck.unheld" }
]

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
  for c in runCases do
    total := total + 1
    unless ← runCase c do failed := failed + 1
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
