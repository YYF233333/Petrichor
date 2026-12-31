import Meaning.CasesMain
import TestKit.Candidate
import SpecAudit.Builtins

open Meaning

structure Mark where
  code : String
  first : Nat
  stop : Nat
  rules : List String
  deriving Lean.FromJson

structure Request where
  path : String
  text : String
  cases : List Cases.Input
  marks : List Mark
  deriving Lean.FromJson

abbrev Verdict := String × String

def number : Syntax.Expr → Option Types.Ty
  | .literal _ (.int _) => some (.builtin .int)
  | .literal _ (.float _) => some (.builtin .float)
  | _ => none

def operator (code : String) : Syntax.Expr → Option (String × Bool)
  | .binary _ a [(op, b)] => do
    guard (code == "no_operator" && !(op matches .and | .or | .in_ | .notIn))
    return (operandsRule op, (row SpecAudit.Builtins.H op (← number a) (← number b)).isSome)
  | .unary _ op a => do
    guard (code == "no_unary")
    return unaryRule op (← number a)
  | _ => none

def refusal (raw : Grammar.Source) (m : Mark) : Verdict :=
  let result := raw.root.raw.nodes.findSome? fun r => do
    let a ← raw.words[r.loc.first.toNat]?
    let b ← raw.words[r.loc.stop.toNat - 1]?
    guard (a.place == m.first && b.stop == m.stop)
    operator m.code (← Syntax.Expr.ofRaw? r)
  match result with
  | none => ("skip", "no independent decision for this expression")
  | some (rule, allowed) =>
    if !m.rules.contains rule then ("fail", s!"the rule is {rule}, expected one of {m.rules}")
    else if allowed then ("fail", s!"{rule} permits the marked operation")
    else ("refused", rule)

def functionIssues (p : Program) (source : Node) (case_ : Cases.Case) : Except String (List Breach) := do
  let some cls := p.classes.head? | throw "no class"
  let some H := p.hier | throw "no hierarchy"
  let ctx : Ctx := { P := p, H, cls, file := 0 }
  let calls := (case_.steps.filterMap fun s => s.call.map Prod.fst).eraseDups
  if calls.isEmpty then throw "no function to check"
  let issues ← calls.mapM fun name => do
    let some f := cls.funcs.find? (p.text ·.head.name == name) | throw "unavailable function"
    let some original := source.item (placed 0 f.head.loc) | throw "missing declaration"
    return (original.differ (f.node p.text)).map (fun (rule, node) => (⟨rule, 0, node⟩ : Breach)) ++ ctx.function f
  return issues.flatten

def positive (text : String) (source : Node) (q : TestKit.Candidate.Proposal) : Cases.Input → Verdict :=
  let p := q.program
  let report := if q.whole then some (p.reportOf [source]) else none
  let inside (loc : CoreK.Loc) (piece : String) := match q.byte loc, Cases.find text piece with
    | some b, some (a, stop) => a ≤ b && b < stop
    | _, _ => false
  let quote (loc : CoreK.Loc) := match q.byte loc with
    | some b => s!"byte {b}"
    | none => reprStr loc
  fun input =>
    let c := input.read
    let checked : Except String (List Breach) := match report with
      | some r => if r.breaches.isEmpty && !r.accepted then .error "outside Meaning" else .ok r.breaches
      | none => functionIssues p source c
    match checked with
    | .error why => ("skip", why)
    | .ok bs =>
      let wrong := bs.filter (·.rule != "outside")
      if !wrong.isEmpty then ("fail", s!"candidate violates {wrong.map fun b => s!"{b.rule} at node {b.node}"}")
      else if !bs.isEmpty then ("skip", "outside Meaning")
      else match c.run p inside quote with
        | .same => (if q.whole then "same" else "partial", "")
        | .differs want got => ("fail", s!"expected {repr want}, got {repr got}")
        | .notRun why => ("skip", why)

def check (r : Request) : List Verdict := Id.run do
  let bytes := r.text.toUTF8
  let .ok raw := Grammar.read bytes | return List.replicate (r.cases.length + r.marks.length) ("fail", "syntax")
  if !r.marks.isEmpty then return r.marks.map (refusal raw)
  let source : Source := { root := raw.root, text := fun n => raw.names[n.toNat]?.getD "" }
  match TestKit.Candidate.propose r.path bytes raw with
  | .error why => return r.cases.map fun _ => ("skip", why)
  | .ok q => return r.cases.map (positive r.text source.node q)

def main (args : List String) : IO UInt32 := do
  if let [trees, dir] := args then return ← Cases.compare trees dir
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let request ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse line)))
    IO.println (Lean.toJson (check request)).compress
  return 0
