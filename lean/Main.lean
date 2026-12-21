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

def expect (what : String) (ok : Bool) (detail : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {what}: {detail}"
  return ok

/-- `check` rejects `p` by check `code`. -/
def expectReject (what code : String) (p : Program) : IO Bool :=
  match check p with
  | .error v => expect what (v.code == code) v.show
  | .ok () => expect what false "accepted"

/-- What the text form cannot express, by count of checks and of failures:
an edge of an unreachable block to a block that does not exist (the soundness
theorem does not cover unreachable blocks); a type table that lists a type
twice (the parser hash-conses types); tables too large for a 32-bit word,
tried with a smaller bound; and that the builtin primitives have distinct
names. -/
def internalRejects : IO (Nat × Nat) := do
  let path := fixtureDir / "check" / "accept" / "adopt.k"
  let .ok p := parse (← IO.FS.readFile path) | throw (IO.userError "adopt.k does not parse")
  let e := p.entries[0]!
  let bad : Block := { name := "dead", params := #[], stmts := #[], edge := .jump { block := 99, args := #[] } }
  let empty : Program := default
  let stores : Program := { empty with storages := #["a", "b", "c"].map fun n => { (default : Storage) with name := n } }
  let one : Program := { empty with entries := #[e] }
  let results := [
    -- An unreachable block of `sum` jumps to a block index past the end.
    ← expectReject "no-block" "no-block" { p with entries := p.entries.set! 0 { e with blocks := e.blocks.push bad } },
    ← expectReject "type listed twice" "unique" { p with types := p.types.push p.types[0]! },
    ← expect "three storage families, bound 3" (stores.oversized 3 == some "Σ③") s!"{stores.oversized 3}",
    ← expect "three storage families, bound 4" (stores.oversized 4 == none) s!"{stores.oversized 4}",
    ← expect s!"{e.vars.size} variables, bound {e.vars.size}"
      (one.oversized e.vars.size == some s!"the variables of {e.name}") s!"{one.oversized e.vars.size}",
    ← expect "builtin primitive names" (firstDup (Prim.all.toList.map Prim.name) == none) "distinct"]
  return (results.length, (results.filter (!·)).length)

/-! ## Runs -/

def CoreK.Value.show : Value → String
  | .int v => toString v.toInt
  | .bool b => toString b
  | .obj o => s!"obj{o}"
  | .bound o b => s!"obj{o}@{b}"
  | .fault n => s!"fault{n}"
  | .reason n => s!"reason{n}"
  | .site => "site"
  | .ticket n => s!"ticket{n}"
  | .ctx c n => s!"{match c with | .sync => "sync" | .run => "run"}{n}"
  | .unit => "()"
  | .empty => "Empty"
  | .full v => s!"Full({v.show})"

def showStatus : Status → String
  | .run => "running"
  | .done k vs given handed =>
    s!"{k.tag}({", ".intercalate (vs.map Value.show)}) gives {given}" ++
      (if handed.isEmpty then "" else s!" hands {handed}")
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

/-- Accepted programs run to their exits. Four rejected programs reach the
stuck states the semantics defines, which shows that the soundness theorem is
not about a semantics that never gets stuck. -/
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
  -- The stop self-check: sync(i) never stops; run(t) stops once a stop is planned.
  { file := "accept/stop-check.k", entry := "helper", args := [.ctx .sync 0], expect := "ok(5) gives []" },
  { file := "accept/stop-check.k", entry := "helper", args := [.ctx .run 7], expect := "ok(6) gives []" },
  { file := "accept/stop-check.k", entry := "helper", args := [.ctx .run 7]
    store := [(("rt.task_plan", [.obj 7]), .reason 3)], expect := "stop(reason3) gives []" },
  { file := "accept/stop-check.k", entry := "body", args := [.ctx .run 7]
    store := [(("rt.task_plan", [.obj 7]), .reason 3)], expect := "stop(reason3) gives []" },
  { file := "accept/stop-check.k", entry := "host", args := [.ctx .sync 0]
    store := [(("rt.task_plan", [.obj 7]), .reason 3)], expect := "ok(5) gives []" },
  { file := "accept/clear.k", entry := "clear", args := [.obj 1]
    store := [(("child", [.obj 1]), .obj 5)], script := [reply 0 [], reply 0 []]
    expect := "ok(true) gives []" },
  -- The counterexample to CoreK.soundness found under the checker before 445a8a9b: a run(t)
  -- context inside an Empty+Ctx reaches a sync-only caller's call, which has no stop arm.
  { file := "reject/sigma.ctx.nested.k", entry := "main", args := [.full (.ctx .run 0), .reason 0]
    expect := "stuck CoreK.Stuck.noArm" },
  { file := "reject/inv1.carried.sibling.k", entry := "sum", args := [.int 0]
    expect := "stuck CoreK.Stuck.undefined" },
  { file := "reject/inv2.leak.ok.k", entry := "adopt", args := [.obj 1, .int 3]
    store := [(("child", [.obj 1]), .obj 9)], expect := "stuck CoreK.Stuck.leak" },
  { file := "reject/inv2.edge-holds.double-release.k", entry := "adopt", args := [.obj 1, .int 3]
    store := [(("child", [.obj 1]), .obj 9)], script := [reply 0 [], reply 0 []]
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
  let (ran, bad) ← internalRejects
  total := total + ran
  failed := failed + bad
  for c in runCases do
    total := total + 1
    unless ← runCase c do failed := failed + 1
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
