import Basis.Model
import Basis.Determined

/- What the whole has to keep to, beside what `Basis.Form` refuses line by line. -/

namespace Basis
open Lean Elab Command Term Meta

def ofSection (address section_ : String) : Bool :=
  match address.dropPrefix? section_ with
  | some rest => rest.toString.toList.head?.all (!·.isDigit)
  | none => false

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Each address of tests/cases/rules.txt, which index.py holds to docs/spec, with the fingerprint of its text. -/
def rules : CommandElabM (Array (String × String)) := do
  let text ← textOf (← needed "spec_rules")
  return (text.splitOn "\n").toArray.filterMap fun line =>
    match line.splitOn " " with
    | address :: print :: _ => if address.startsWith "#" then none else some (address, print)
    | _ => none

def constantsOf (env : Environment) : Array (Name × ConstantInfo) :=
  env.constants.fold (init := #[]) fun found n info => found.push (n, info)

def reasonNames : Reason → Array Name
  | .follows ts _ => ts
  | _ => #[]

/-- A theorem that a rule is determined, with the choices that it lists. -/
structure Shown where
  theorem_ : Name
  rule : Name
  choices : Array Name

/-- What is shown of rules, and each registered choice with the rules that it bears on. -/
def determined : MetaM (Array Shown × Array (Name × List Name)) := do
  let env ← getEnv
  let mut shown := #[]
  let mut choices := #[]
  for (n, info) in constantsOf env do
    let some i := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[i.toNat]!.getRoot == `Basis && !(`Basis.Refuses).isPrefixOf n && !n.isInternal do continue
    let isChoice (c : Name) : MetaM Bool := do
      let some info := env.find? c | return false
      return info.type.getForallBody.getAppFn.isConstOf ``Choice
    let result := info.type.getForallBody
    if info matches .thmInfo _ then
      if result.isAppOfArity ``Determined 4 then
        let args := result.getAppArgs
        let names ← args[2]!.getUsedConstants.filterM fun c => isChoice c
        let rule := (args[3]!.getUsedConstants.filter (env.getModuleIdxFor? · |>.any fun i => env.header.moduleNames[i.toNat]!.getRoot != `Init))[0]?
        shown := shown.push ⟨n, args[3]!.getAppFn.constName?.getD (rule.getD .anonymous), names⟩
    else if ← isChoice n then
      let some value := info.value? | continue
      let bears? ← lambdaTelescope value fun _ body => do
        let made ← whnf body
        -- Not the field of an `Entry`.
        unless made.isAppOf ``Choice.mk do return none
        return some (← unsafe evalExpr (List Name) (mkApp (mkConst ``List [.zero]) (mkConst ``Name)) made.appArg!)
      let some bears := bears? | continue
      choices := choices.push (n, bears)
  return (shown, choices)

/-- `#choices`: each choice, the rules that it bears on, and the theorems that show it to be needed. -/
elab "#choices" : command => liftTermElabM do
  let (shown, choices) ← determined
  logInfo <| MessageData.joinSep (choices.toList.map fun (c, bears) =>
    m!"{c} bears on {bears}: needed by {(shown.filter (·.choices.contains c)).toList.map (·.theorem_)}") "\n"

/-- The premises that a claim takes from the engine, and those that it names as other than ours. -/
def takes (c : Claim) : MetaM (Array Name × Array Name) := do
  let of (n : Name) : MetaM (Array Name) := return (← asksOf (← getConstInfo n).type).premises.map (·.name)
  let own ← match c.reason with
    | .fact ps | .supposed ps => pure ps
    | .follows ts _ => ts.flatMapM of
    | .choice cs => cs.flatMapM of
    | _ => pure #[]
  return (own, c.differs)

/-- `#behaviors`: the rules of Godot that the claims rest on, as lines of JSON for tools/claims.py. -/
elab "#behaviors" : command => liftTermElabM do
  let env ← getEnv
  let mut uses : Array (String × Array Name × Array Name) := #[]
  for c in clauses.getState env do
    for claim in c.claims do
      let (own, differs) ← takes claim
      uses := uses.push (c.address, own, differs)
  for b in behaviors.getState env do
    let clausesOf (part : String × Array Name × Array Name → Array Name) : List String :=
      ((uses.filter fun u => (part u).any b.shownBy.contains).map (·.1)).toList.eraseDups
    let line := Json.mkObj [("name", b.name.toString), ("law", b.law), ("shown", toJson (b.shownBy.map fun n => n.getString!)), ("open", b.left),
      ("upstream", b.upstream), ("clauses", toJson (clausesOf (·.2.1))), ("unlike", toJson (clausesOf (·.2.2)))]
    IO.println line.compress

/-- `#audit "2.6" "3.1"`: every clause of these sections has its reasons, for the text as it is; no axiom but Lean's three stands in
this library or in what it speaks of; every premise is one that `asked` or `suppose` made and stands in the model; and what a theorem
asks for beside can be met; and every choice is needed for each rule that it bears on. -/
elab "#audit " parts:str* : command => do
  let env ← getEnv
  let mut wrong : Array MessageData := #[]
  -- The clauses.
  let all := clauses.getState env
  let done := parts.toList.map (·.getString)
  for (address, print) in ← rules do
    if done.any (ofSection address ·) then
      match all.find? (·.address == address) with
      | none => wrong := wrong.push m!"{address} has no reasons"
      | some c => unless c.print == print do
          wrong := wrong.push m!"{address} reads differently since its reasons were given: {c.print} there, {print} now"
  let known := (← rules).map (·.1)
  for c in all do
    unless known.contains c.address do wrong := wrong.push m!"the spec has no {c.address}"
    if c.claims.isEmpty then wrong := wrong.push m!"{c.address} has no claims"
  -- Axioms, in every module here and in those of the relations.
  let mine (m : Name) := m.getRoot == `Basis || m.getRoot == `Types || m.getRoot == `SpecAudit
  for (n, info) in constantsOf env do
    if info matches .axiomInfo _ then
      if let some i := env.getModuleIdxFor? n then
        if mine env.header.moduleNames[i.toNat]! then wrong := wrong.push m!"{n} is an axiom"
  let theorems := (all.flatMap (·.claims.flatMap (reasonNames ·.reason))).toList.eraseDups
  let registered := premises.getState env
  liftTermElabM do
    for t in theorems do
      for a in ← collectAxioms t do
        unless standard.contains a do throwError "{t} rests on the axiom {a}"
  -- The model.
  let inModel := ((← liftTermElabM (getConstInfo `Basis.premises_together)).type.getUsedConstants)
  for p in registered do
    unless inModel.contains p.name do wrong := wrong.push m!"{p.name} is not in the model"
  -- What the answers stand for.
  let laws := behaviors.getState env
  for p in registered do
    unless p.name.getRoot != `Basis || (`Basis.Refuses).isPrefixOf p.name || laws.any (·.shownBy.contains p.name) do
      wrong := wrong.push m!"no behavior says what {p.name} stands for"
  -- What a theorem asks for.
  let shown := mets.getState env
  for t in theorems do
    let asks ← liftTermElabM (do asksOf (← getConstInfo t).type)
    unless asks.byHand.isEmpty do wrong := wrong.push m!"{t} assumes something of the engine that nobody asked: {asks.byHand.toList}"
    unless asks.others.isEmpty || shown.any (·.theorem_ == t) do wrong := wrong.push m!"no example meets what {t} asks for: {asks.others.toList}"
  -- The choices: each is shown to be needed for every rule that it bears on, beside all others that bear on it.
  let (shown, choices) ← liftTermElabM determined
  for (c, bears) in choices do
    if bears.isEmpty then wrong := wrong.push m!"{c} names no rule that it bears on"
    for rule in bears do
      let theirs := shown.filter (·.rule == rule)
      if theirs.isEmpty then wrong := wrong.push m!"{c} bears on {rule}, and nothing shows that rule to be determined"
      for s in theirs do
        unless s.choices.contains c do wrong := wrong.push m!"{c} bears on {rule}, and {s.theorem_} does not list it"
  for s in shown do
    for c in s.choices do
      unless choices.any fun (d, bears) => d == c && bears.contains s.rule do
        wrong := wrong.push m!"{s.theorem_} lists {c}, which does not say that it bears on {s.rule}"
  -- The modules.
  for path in ← System.FilePath.walkDir (← needed "basis_modules") do
    if path.extension == some "lean" then
      let m := (path.withExtension "").components.foldl (fun n c => n.str c) .anonymous
      unless env.header.moduleNames.contains m do wrong := wrong.push m!"Basis.lean does not import {m}"
  unless wrong.isEmpty do throwError MessageData.joinSep wrong.toList "\n"

end Basis
