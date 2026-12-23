import Basis.Model

/- What the whole has to keep to, beside what `Basis.Form` refuses line by line. -/

namespace Basis
open Lean Elab Command Term Meta

def ofSection (address section_ : String) : Bool :=
  match address.dropPrefix? section_ with
  | some rest => rest.toString.toList.head?.all (!·.isDigit)
  | none => false

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Each address of tests/cases/rules.txt, which index.py holds to docs/spec, with the fingerprint of its text. -/
def rules : IO (Array (String × String)) := do
  let text ← IO.FS.readFile (".." / "tests" / "cases" / "rules.txt")
  return (text.splitOn "\n").toArray.filterMap fun line =>
    match line.splitOn " " with
    | address :: print :: _ => if address.startsWith "#" then none else some (address, print)
    | _ => none

def reasonNames : Reason → Array Name
  | .follows ts _ => ts
  | _ => #[]

/-- Whether a theorem speaks of something that might not be there: it has a hypothesis that is no answer of the engine, or a variable
of a type that is not known to have a value. -/
def asksFor (type : Expr) : MetaM (List MessageData) := do
  let (_, others) ← premisesOf type
  let bare ← forallTelescope type fun xs _ => do
    let mut bare := #[]
    for x in xs do
      let t ← inferType x
      unless ← isProp t do
        let some _ ← try synthInstance? (← mkAppM ``Nonempty #[t]) catch _ => pure none
          | bare := bare.push (← addMessageContextFull m!"{x} : {t}")
    return bare
  return (others ++ bare).toList

/-- `#audit "2.6" "3.1"`: every clause of these sections has its reasons, for the text as it is; no axiom but Lean's three stands in
this library or in what it speaks of; every premise is one that `asked` or `suppose` made and stands in the model; and what a theorem
asks for beside can be met. -/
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
  for (n, info) in env.constants.map₁.toList do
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
  -- What a theorem asks for.
  let shown := mets.getState env
  for t in theorems do
    let others ← liftTermElabM (do asksFor (← getConstInfo t).type)
    unless others.isEmpty || shown.any (·.theorem_ == t) do wrong := wrong.push m!"no example meets what {t} asks for: {others}"
  -- The modules.
  for path in ← System.FilePath.walkDir "Basis" do
    if path.extension == some "lean" then
      let m := (path.withExtension "").components.foldl (fun n c => n.str c) .anonymous
      unless env.header.moduleNames.contains m do wrong := wrong.push m!"Basis.lean does not import {m}"
  unless wrong.isEmpty do throwError MessageData.joinSep wrong.toList "\n"

end Basis
