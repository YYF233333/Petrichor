import CoreK
import TestKit

open CoreK TestKit

/-- Fixtures live in `tests/core-k` at the repository root. -/
def fixtureDir : System.FilePath := ".." / "tests" / "core-k"

def accepts (path : System.FilePath) : IO Bool := do
  match parse (← IO.FS.readFile path) with
  | .error e => report false path e
  | .ok p =>
    match Invoke.checkDelivered p with
    | .ok () => report true path "accepted"
    | .error v => report false path v.show

/-- `<rule>.<code>[.<note>].k` must be rejected by that rule and check. -/
def rejects (path : System.FilePath) : IO Bool := do
  let parts := ((path.fileStem.getD "").splitOn ".")
  let (rule, code) := (parts.getD 0 "", parts.getD 1 "")
  match parse (← IO.FS.readFile path) with
  | .error e => report false path e
  | .ok p =>
    match Invoke.checkDelivered p with
    | .ok () => report false path "accepted"
    | .error v =>
      report (v.rule.name == rule && v.code == code) path v.show

def expect (what : String) (ok : Bool) (detail : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {what}: {detail}"
  return ok

/-- `check` rejects `p` by check `code`. -/
def expectReject (what code : String) (p : Program) : IO Bool :=
  match Invoke.checkDelivered p with
  | .error v => expect what (v.code == code) v.show
  | .ok () => expect what false "accepted"

/-- What may not follow the `#` of a place. -/
def badSpots : List String :=
  ["func", "func_", "func_x", "func_1_", "func_1_2_3", "func_1_names", "func_4294967296", "func0_1", "default_1",
    "default0", "decl0_1", "body_1", "_1", ""]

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
  -- Context arms are implicit in text. The run arm may only lend a Task.
  let wrongCtx : Program := { empty with
    typeDecls := #[.cls "Task" none #["R"] false #[] #[]]
    types := #[.named "int" #[], .named "Task" #[], .borrow 1, .context 0 1] }
  let functions := fixtureDir / "check" / "accept" / "function.k"
  let .ok wire := parse (← IO.FS.readFile functions) | throw (IO.userError "function.k does not parse")
  let .ok calls := Invoke.expand wire | throw (IO.userError "function.k has no call signature")
  let altered := { calls with requests := calls.requests.map fun r =>
    if r.name == Invoke.name then { r with pres := r.pres.take 1 } else r }
  let mixedPath := fixtureDir / "check" / "accept" / "function_mixed.k"
  let .ok wireMixed := parse (← IO.FS.readFile mixedPath) | throw (IO.userError "function_mixed.k does not parse")
  let .ok callsMixed := Invoke.expand wireMixed | throw (IO.userError "function_mixed.k has no call signature")
  let alteredMixed := { callsMixed with requests := callsMixed.requests.map fun r =>
    if r.name == Invoke.runName then { r with pres := r.pres.take 1 } else r }
  let mixedEntry := wireMixed.entries[0]!
  let swappedMixed := { wireMixed with entries := wireMixed.entries.set! 0 { mixedEntry with
    blocks := mixedEntry.blocks.set! 0 { mixedEntry.blocks[0]! with
      edge := match mixedEntry.blocks[0]!.edge with
        | .case a arms => .case a (arms.map fun arm =>
            if arm.tag == ExecCtx.run.tag then { arm with target := { block := 1, args := #[] } } else arm)
        | other => other } } }
  let syncStopMixed := { wireMixed with entries := wireMixed.entries.set! 0 { mixedEntry with
    blocks := mixedEntry.blocks.map fun blk =>
      if blk.name == "halted" then { blk with contract := { blk.contract with facts := #[] } } else blk } }
  let results := [
    ← expect "function call" ((Invoke.deliver calls).toOption == some wire) "same after delivery",
    ← expect "call without its depth check" (Invoke.deliver altered).toOption.isNone "refused at delivery",
    ← expect "mixed function call" ((Invoke.deliver callsMixed).toOption == some wireMixed) "same after delivery",
    ← expect "mixed run call without its depth check" (Invoke.deliver alteredMixed).toOption.isNone "refused at delivery",
    ← expectReject "missing closure body" "no-entry" { wire with entries := #[] },
    ← expectReject "function called outside sync" "call-value" { wire with
      contracts := wire.contracts.map fun c => { c with ctxs := [.sync, .run] } },
    ← expectReject "mixed call without stop reachable from run" "call-value" swappedMixed,
    ← expectReject "mixed call end stop without isRun" "sync" syncStopMixed,
    -- An unreachable block of `sum` jumps to a block index past the end.
    ← expectReject "no-block" "no-block" { p with entries := p.entries.set! 0 { e with blocks := e.blocks.push bad } },
    ← expectReject "context with an owned task" "ctx" wrongCtx,
    ← expectReject "type listed twice" "unique" { p with types := p.types.push p.types[0]! },
    ← expect "three storage families, bound 3" (stores.oversized 3 == some "Σ③") s!"{stores.oversized 3}",
    ← expect "three storage families, bound 4" (stores.oversized 4 == none) s!"{stores.oversized 4}",
    ← expect s!"{e.vars.size} variables, bound {e.vars.size}"
      (one.oversized e.vars.size == some s!"the variables of {e.name}") s!"{one.oversized e.vars.size}",
    ← expect "texts of no place" (badSpots.all (spotOf? · |>.isNone)) s!"{badSpots}",
    ← expect "builtin primitive names" (firstDup (Prim.all.toList.map Prim.name) == none) "distinct"]
  return (results.length, (results.filter (!·)).length)

/-! ## Runs -/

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

def runCase (c : RunCase) : IO Bool := do
  let path := fixtureDir / "check" / c.file
  let .ok p := parse (← IO.FS.readFile path) | report false path "does not parse"
  let some eid := p.entries.findIdx? (·.name == c.entry) | report false path s!"no entry {c.entry}"
  let st := runScript p 10000 (start p eid c.args (storeOf p c.store)) c.script
  let got := showStatus st.status
  report (got == c.expect) path s!"run {c.entry}: {got}"

/-- Accepted programs run to their exits. Rejected programs reach the
stuck states the semantics defines, which shows that the soundness theorem is
not about a semantics that never gets stuck. -/
def runCases : List RunCase := [
  { file := "accept/adopt.k", entry := "sum", args := [.int 5], expect := "ok(10) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [item 1, .int 3]
    script := [reply 0 [item 2], reply 0 [.ticket 7], .resume (.int 4) {}, reply 0 []]
    expect := "ok(6) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [item 1, .int 3]
    script := [reply 0 [item 2], reply 0 [.ticket 7], .stop (.reason 1) {}, reply 0 []]
    expect := "stop(reason1) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [item 1, .int 3]
    script := [reply 1 [.fault 5], reply 0 []]
    expect := "fault(fault5) gives []" },
  { file := "accept/adopt.k", entry := "adopt", args := [item 1, .int 3]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []]
    expect := "ok(3) gives []" },
  -- The stop self-check: sync(i) never stops; run(t) stops once a stop is planned.
  { file := "accept/stop-check.k", entry := "helper", args := [.ctx .sync 0], expect := "ok(5) gives []" },
  { file := "accept/stop-check.k", entry := "helper", args := [.ctx .run 7], expect := "ok(6) gives []" },
  { file := "accept/stop-check.k", entry := "helper", args := [.ctx .run 7]
    store := [(("rt.task_plan", [.handle 7]), .reason 3)], expect := "stop(reason3) gives []" },
  { file := "accept/stop-check.k", entry := "body", args := [.ctx .run 7]
    store := [(("rt.task_plan", [.handle 7]), .reason 3)], expect := "stop(reason3) gives []" },
  { file := "accept/stop-check.k", entry := "host", args := [.ctx .sync 0]
    store := [(("rt.task_plan", [.handle 7]), .reason 3)], expect := "ok(5) gives []" },
  { file := "accept/clear.k", entry := "clear", args := [item 1]
    store := [(("child", [item 1]), item 5)], script := [reply 0 [], reply 0 []]
    expect := "ok(true) gives []" },
  -- The counterexample to CoreK.soundness found under the checker before 445a8a9b: a run(t)
  -- context inside an Empty+Ctx reaches a sync-only caller's call, which has no stop arm.
  { file := "reject/sigma.ctx.nested.k", entry := "main", args := [.full (.ctx .run 0), .reason 0]
    expect := "stuck CoreK.Stuck.noArm" },
  { file := "reject/inv1.carried.sibling.k", entry := "sum", args := [.int 0]
    expect := "stuck CoreK.Stuck.undefined" },
  { file := "reject/inv2.leak.node.k", entry := "f", args := [], expect := "stuck CoreK.Stuck.leak" },
  { file := "reject/inv2.edge-holds.node.k", entry := "f", args := [], script := [reply 0 []]
    expect := "stuck CoreK.Stuck.unheld" },
  { file := "reject/inv2.leak.ok.k", entry := "adopt", args := [item 1, .int 3]
    store := [(("child", [item 1]), item 9)], expect := "stuck CoreK.Stuck.leak" },
  { file := "reject/inv2.edge-holds.double-release.k", entry := "adopt", args := [item 1, .int 3]
    store := [(("child", [item 1]), item 9)], script := [reply 0 [], reply 0 []]
    expect := "stuck CoreK.Stuck.unheld" },
  { file := "accept/loan-slot-use.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []], expect := "ok(1) gives []" },
  { file := "accept/loan-slot-carried.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []], expect := "ok(1) gives []" },
  { file := "accept/loan-case-held.k", entry := "get", args := [.arm "Give" (.product [item 2, .int 5])]
    script := [reply 0 [], reply 0 []], expect := "ok(1) gives []" },
  { file := "accept/loan-case-caller.k", entry := "get", args := [.arm "Give" (.product [item 2, .int 5])]
    script := [reply 0 [], reply 0 []], expect := "ok(1) gives []" },
  -- A loan used after what it rests on may have gone: past a request, a `swap` or a release,
  -- or lent to code that runs before it is read.
  { file := "reject/inv3.escape.slot-unnamed.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv3.yield.slot-lent.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv3.yield.slot-call.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv3.yield.slot-swapped.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv3.escape.slot-carried.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 [], reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv3.escape.slot-over-ask.k", entry := "get", args := [item 1]
    store := [(("child", [item 1]), item 9)], script := [reply 0 [], reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv3.escape.case-held.k", entry := "get", args := [.arm "Give" (.product [item 2, .int 5])]
    script := [reply 0 [], reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv2.moved.case-held.k", entry := "get", args := [.arm "Give" (.product [item 2, .int 5])]
    script := [reply 0 [], reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv2.moved.field-held.k", entry := "get", args := [.product [item 2, .int 5]]
    script := [reply 0 [], reply 0 []], expect := "stuck CoreK.Stuck.dead" },
  { file := "reject/inv2.moved.borrow-held.k", entry := "get", args := [item 2]
    script := [reply 0 [], reply 0 []], expect := "stuck CoreK.Stuck.dead" }
]

/-- `check <file>` prints the first violation. -/
def checkFile (src : String) : IO UInt32 := do
  match parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p =>
    match Invoke.checkDelivered p with
    | .ok () => IO.println "accepted"; return 0
    | .error v => IO.println v.show; return 1

def main (args : List String) : IO UInt32 := do
  if let ["fmt", src, dst] := args then return ← format parse print src dst
  if let ["check", src] := args then return ← checkFile src
  let mut total := 0
  let mut failed := 0
  let trips := roundTrip parse print (·.types)
  let groups : List (System.FilePath × (System.FilePath → IO Bool)) :=
    [(fixtureDir / "roundtrip", fun _ => pure true), (fixtureDir / "check" / "accept", accepts),
     (fixtureDir / "check" / "reject", rejects)]
  for (dir, run) in groups do
    for f in ← files dir "k" do
      total := total + 1
      unless (← trips f) && (← run f) do failed := failed + 1
  let (ran, bad) ← internalRejects
  total := total + ran
  failed := failed + bad
  for c in runCases do
    total := total + 1
    unless ← runCase c do failed := failed + 1
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
