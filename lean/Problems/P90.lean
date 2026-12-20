import CoreE.Trace

/-!
Problem P90: `corek-trace`, the runs of tests/exec/runs.txt on Lean's Core-K
semantics. The manifest (P90.json) states the task and its acceptance.
-/

namespace KTrace
open CoreK CoreE

/-- One case of runs.txt. -/
structure Case where
  /-- The program's path under tests/, as `exec/k/lowered/scopes.k`. -/
  program : String
  entry : String
  args : List Value
  /-- The store the run starts with. -/
  store : List ((String × List Value) × Value)
  /-- The answers to the run's asks and parks, in turn. -/
  answers : List Input
  /-- `expect` (events and exit) or `exit` (the exit alone). -/
  events : Bool
  /-- The text after `expect` or `exit`, without surrounding spaces. -/
  expect : String
  /-- The line of `case`, from 1. -/
  line : Nat

/-- The cases of a runs file, or the first line that does not read. -/
def parseCases (text : String) : Except String (List Case) :=
  sorry

/-- What the run of `c` on `p` shows: `EVENT; EVENT => EXIT` when `c.events`,
else `EXIT`, as lean/MainE.lean's `showRun` and `showStatus` write them. -/
def runCase (p : Program) (c : Case) : Except String String :=
  sorry

end KTrace

/-- `corek-trace <runs> <tests dir>` and `corek-trace --print <runs> <tests dir>`. -/
def main (args : List String) : IO UInt32 :=
  sorry
