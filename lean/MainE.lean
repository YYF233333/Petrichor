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

/-- `lower <file>` prints the Core-K lowering and its admission result. -/
def lowerFile (src : String) : IO UInt32 := do
  match CoreE.parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p =>
    match lowerChecked p with
    | .error e => IO.println s!"rejected: {e}"; return 1
    | .ok k =>
      IO.println k.print
      match check k with
      | .ok () => IO.println "-- admitted"; return 0
      | .error v => IO.println s!"-- check: {v.show}"; return 1

/-! ## Runs -/

def showV : Value → String
  | .int v => toString v.toInt
  | .bool b => toString b
  | .obj o => s!"obj{o}"
  | .fault n => s!"fault{n}"
  | .reason n => s!"reason{n}"
  | .site => "site"
  | .ticket n => s!"ticket{n}"
  | .empty => "Empty"
  | .full v => s!"Full({showV v})"

def showVs (vs : List Value) : String := ", ".intercalate (vs.map showV)

def showStatus : Status → String
  | .run => "running"
  | .done k vs given => s!"{k.tag}({showVs vs}) gives {given}"
  | .stuck why => s!"stuck {repr why}"

def showEvent (p : EProgram) : Event → String
  | .load s key got => s!"load {(p.sigma.storages[s.toNat]?.map (·.name)).getD "?"}[{showVs key}]={showV got}"
  | .swap s key new old =>
    s!"swap {(p.sigma.storages[s.toNat]?.map (·.name)).getD "?"}[{showVs key}]:{(new.map showV).getD "Empty"}<-{showV old}"
  | .ask r args => s!"{(p.sigma.requests[r.toNat]?.map (·.name)).getD "?"}({showVs args})"
  | .park t => s!"await {showV t}"

def showRun (p : EProgram) (st : Status) (tr : List Event) : String :=
  "; ".intercalate (tr.map (showEvent p)) ++ " => " ++ showStatus st

/-- Answers the n-th request or wait of the trace with the n-th input. -/
def scripted (script : List Input) : THost := fun tr =>
  let n := (tr.filter fun | .ask .. | .park _ => true | _ => false).length
  (script[n - 1]?).getD .none

structure RunCase where
  file : String
  entry : String
  args : List Value
  store : List ((String × List Value) × Value) := []
  script : List Input := []
  expect : String

def storeOf (p : EProgram) (xs : List ((String × List Value) × Value)) : Store :=
  xs.foldl (init := {}) fun m ((n, loc), v) =>
    m.insert (UInt32.ofNat ((p.sigma.storages.findIdx? (·.name == n)).getD 0), loc) v

def reply (idx : Nat) (vs : List Value) : Input := .reply idx vs {}

def rel : Input := reply 0 []

def obj (n : UInt64) : Value := .obj n

def runE (c : RunCase) : IO Bool := do
  let path := fixtureDir / c.file
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  let some e := p.entries.find? (·.name == c.entry) | report false path s!"no entry {c.entry}"
  let (st, tr) := CoreE.runE p e (scripted c.script) 10000 (startE p e c.args (storeOf p c.store))
  let got := showRun p st.status tr
  report (got == c.expect) path s!"E {c.entry}: {got}"

/-- Runs of the fixtures, with the outcome the spec gives (§8.2.1, §4.3.1). -/
def runCases : List RunCase := [
  { file := "scopes.e", entry := "nest", args := [obj 1, .int 5, .fault 9]
    script := [reply 0 [obj 10], reply 0 [obj 11], reply 0 [.int 7], rel, reply 0 [.int 3], rel, rel]
    expect := "make(5); make(6); use(obj11); release(obj11); use(obj10); release(obj10); release(obj1) => ok(3) gives []" },
  { file := "scopes.e", entry := "nest", args := [obj 1, .int (-1), .fault 9]
    script := [reply 0 [obj 10], reply 0 [obj 11], rel, rel, rel]
    expect := "make(-1); make(0); release(obj11); release(obj10); release(obj1) => ok(-1) gives []" },
  { file := "scopes.e", entry := "nest", args := [obj 1, .int 5, .fault 9]
    script := [reply 0 [obj 10], reply 0 [obj 11], reply 0 [.int 0], rel, rel, rel]
    expect := "make(5); make(6); use(obj11); release(obj11); release(obj10); release(obj1) => fault(fault9) gives []" },
  { file := "scopes.e", entry := "nest", args := [obj 1, .int 5, .fault 9]
    script := [reply 1 [.fault 4], rel]
    expect := "make(5); release(obj1) => fault(fault4) gives []" },
  { file := "scopes.e", entry := "nest", args := [obj 1, .int 5, .fault 9]
    script := [reply 0 [obj 10], reply 0 [obj 11], reply 1 [.fault 4], rel, rel, rel]
    expect := "make(5); make(6); use(obj11); release(obj11); release(obj10); release(obj1) => fault(fault4) gives []" },
  { file := "loop.e", entry := "count", args := [obj 1, .int 2]
    script := [reply 0 [obj 20], reply 0 [.int 5], rel, reply 0 [obj 21], reply 0 [.int 0], rel, rel]
    expect := "make(0); use(obj20); release(obj20); make(1); use(obj21); release(obj21); release(obj1) => ok(5) gives []" },
  { file := "loop.e", entry := "count", args := [obj 1, .int 0], script := [rel]
    expect := "release(obj1) => ok(0) gives []" },
  { file := "await.e", entry := "task", args := [obj 1, .int 3]
    script := [reply 0 [obj 30], reply 0 [.ticket 7], reply 0 [obj 31], .stop (.reason 2) {}, rel, rel, rel]
    expect := "make(3); wait(obj30); make(3); await ticket7; release(obj31); release(obj30); release(obj1) => stop(reason2) gives []" },
  { file := "await.e", entry := "task", args := [obj 1, .int 3]
    script := [reply 0 [obj 30], reply 0 [.ticket 7], reply 0 [obj 31], .resume (.int 4) {}, reply 0 [.int 6], rel, rel, rel]
    expect := "make(3); wait(obj30); make(3); await ticket7; use(obj31); release(obj31); release(obj30); release(obj1) => ok(10) gives []" },
  { file := "swap.e", entry := "replace", args := [obj 1, obj 2], store := [(("child", [obj 1]), obj 9)]
    script := [reply 0 [], rel]
    expect := "swap child[obj1]:obj2<-Full(obj9); consume(obj9); release(obj1) => ok(true) gives []" },
  { file := "swap.e", entry := "replace", args := [obj 1, obj 2], script := [rel]
    expect := "swap child[obj1]:obj2<-Empty; release(obj1) => ok(false) gives []" },
  { file := "swap.e", entry := "clear", args := [obj 1], store := [(("child", [obj 1]), obj 5)], script := [rel]
    expect := "swap child[obj1]:Empty<-Full(obj5); release(obj5) => ok(true) gives []" },
  { file := "swap.e", entry := "clear", args := [obj 1]
    expect := "swap child[obj1]:Empty<-Empty => ok(true) gives []" }
]

/-- Programs the Core-E check rejects, with the rule they break. -/
def rejectCases : List (String × String) := [
  ("reject/await.e", "await outside a task body"),
  ("reject/jump.e", "a jump argument carries a holding"),
  ("reject/merge.e", "paths merge with other results or holdings"),
  ("reject/shadow.e", "k shadows a variable in scope"),
  ("reject/take.e", "consume takes a holding not held")
]

def rejects (file msg : String) : IO Bool := do
  let path := fixtureDir / file
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  match checkE p with
  | .ok () => report false path "accepted"
  | .error e => report (e == msg) path e

def main (args : List String) : IO UInt32 := do
  if let ["fmt", src, dst] := args then return ← format src dst
  if let ["lower", src] := args then return ← lowerFile src
  let mut total := 0
  let mut failed := 0
  for f in ← eFiles fixtureDir do
    total := total + 1
    unless ← roundTrip f do failed := failed + 1
  for f in ← eFiles (fixtureDir / "reject") do
    total := total + 1
    unless ← roundTrip f do failed := failed + 1
  for (f, msg) in rejectCases do
    total := total + 1
    unless ← rejects f msg do failed := failed + 1
  for c in runCases do
    total := total + 1
    unless ← runE c do failed := failed + 1
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
