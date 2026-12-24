/-
What a person still has to vouch for in the verifier: the files that say what is right, and each function of `Meaning.Judge` that is not
proved. The build counts both and refuses this table where it is wrong.

A function is proved by a theorem that ends in `Sound ok (the function ...)`, without a premise that leaves out forms of the source
(`Judge.covered` and the like), or where only proved functions use it: what they say of the whole leaves it no other choice.

`Sound` does not say that an answer is taken by the verifier. That counts only as `entry` holds each program against it and gives no other, so
the table asks for the theorems of `entry` too. They hold for any functions behind it, so nobody has to vouch for `Entry.lean` or
`Judge/Covered.lean`.
-/
import Lean.Elab.Command
import Meaning.Proof.Answer
import Meaning.Proof.Entered

namespace Meaning.Proof.Table
open Lean Elab Command

/-- The functions that are not proved without a premise. -/
def unproved : List Lean.Name := [
  -- `whole_file` has them: in a file of `Judge.coveredFile` their answer is the only one, and what they refuse has none. `entry` calls no other file
  -- illegal because of them.
  ``J.bind, ``J.map, ``J.both, ``J.all, ``J.toOption, ``J.or, ``Term.valued, ``Term.settled, ``Judge.at_, ``Judge.into, ``Judge.fit, ``Judge.unary,
  ``Judge.unaryTerm, ``Judge.binary, ``Judge.operands, ``Judge.operators, ``Judge.arguments, ``Judge.shown, ``Judge.print, ``Judge.ownCall,
  ``Judge.bareCall, ``Judge.chain, ``Judge.linkTerms, ``Judge.give, ``Judge.exprId, ``Judge.term, ``Judge.operandTerms, ``Judge.argTerms, ``Judge.numbered,
  ``Judge.local?, ``Judge.localValue, ``Judge.nameTerm, ``Judge.literalType, ``Judge.sources, ``Judge.array, ``Judge.terms, ``Judge.EntryTerm.into,
  ``Judge.EntryTerm.srcs, ``Judge.entrySources, ``Judge.dict, ``Judge.entryTerms, ``Judge.first, ``Judge.declare, ``Judge.assign, ``Judge.update,
  ``Judge.target, ``Judge.statement, ``Judge.body,
  ``Fill.name, ``Fill.meant, ``Judge.isLanguage, ``Judge.typeName, ``Judge.written, ``Judge.writtens, ``Judge.part, ``Judge.parts, ``Judge.typeId,
  ``Judge.typed, ``Judge.typed?, ``Fill.typeOf, ``Judge.param, ``Judge.result, ``Judge.annotations, ``Judge.header, ``Judge.declared,
  ``Judge.declared.itemId, ``Judge.isHead, ``Judge.filledBody, ``Judge.filledItem, ``Judge.based, ``Judge.baseIn, ``Judge.typeNames, ``Judge.lack,
  ``Judge.withItems, ``Judge.withAnswers, ``Judge.Names.of, ``Judge.Names.id, ``Judge.Names.table, ``Judge.rootItems, ``Judge.fillOf, ``Judge.shellsOf,
  ``Judge.fileShell, ``Judge.programOf, ``Judge.outline, ``Judge.fill, ``Input.source, ``Shell.class_,
  -- No theorem speaks of them. They are asked only where there is a reading, which never makes a source illegal, or they answer nothing.
  ``Judge.absent, ``Judge.along, ``Judge.storage, ``Judge.startOf, ``Judge.filledInit, ``Judge.shell, ``Judge.shells, ``StructShell.struct_]

def judging : List (Lean.Name × String) :=
  [(`Meaning.Judge.Answer, include_str "../Judge/Answer.lean"), (`Meaning.Judge.Rules, include_str "../Judge/Rules.lean"),
   (`Meaning.Judge.Body, include_str "../Judge/Body.lean"), (`Meaning.Judge.File, include_str "../Judge/File.lean")]

def read : List String := [include_str "../Verify.lean", include_str "../Rules.lean", include_str "../Slice.lean", include_str "../Source.lean"]

/-- The premises that leave out forms. -/
def narrow : List Lean.Name := [``Judge.covered, ``Judge.coveredOps, ``Judge.coveredArgs, ``Judge.coveredItems, ``Judge.coveredEntries, ``Judge.coveredStmt, ``Judge.coveredNote, ``Judge.coveredParam, ``Judge.coveredItem, ``Judge.coveredFile,
  ``Judge.coveredType, ``Judge.coveredTypes, ``Judge.coveredPart]

/-- What `entry` means where it accepts and where it refuses. -/
def ends : List Lean.Name := [``accepted_means, ``illegal_means]

def lines (s : String) : Nat := (s.splitOn "\n").length - 1

def check : CommandElabM Unit := do
  let env ← getEnv
  let modules := env.header.moduleNames.zip env.header.moduleData
  let mut functions : List (Lean.Name × List Lean.Name × Nat) := []
  let mut sound : List Lean.Name := []
  for (name, data) in modules do
    if (judging.lookup name).isSome then
      for n in data.constNames do
        if let some (.defnInfo d) := env.find? n then
          if let some r ← findDeclarationRanges? n then
            unless n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n || n.components.any (·.toString.startsWith "inst") do
              functions := (n, d.value.getUsedConstants.toList, r.range.endPos.line - r.range.pos.line + 1) :: functions
    if (`Meaning.Proof).isPrefixOf name then
      for n in data.constNames do
        if let some (.thmInfo t) := env.find? n then
          let end_ := t.type.getForallBody
          if end_.isAppOf ``Sound && !t.type.getUsedConstants.any narrow.contains then
            if let some f := end_.appArg!.getAppFn.constName? then
              let axioms ← liftCoreM (collectAxioms n)
              if axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains then sound := f :: sound
  for n in ends do
    let axioms ← liftCoreM (collectAxioms n)
    unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do logError m!"{n} is not proved"
  let names := functions.map (·.1)
  let mut proved := sound.filter names.contains
  -- What only proved functions use.
  for _ in functions do
    proved := proved ++ names.filter fun n =>
      let users := (functions.filter fun (m, uses, _) => m != n && uses.contains n).map (·.1)
      !proved.contains n && !users.isEmpty && users.all proved.contains
  let left := (names.filter (!proved.contains ·)).reverse
  let missing := left.filter (!unproved.contains ·)
  let done := unproved.filter (!left.contains ·)
  unless missing.isEmpty do logError m!"not proved, and not in `unproved`: {", ".intercalate (missing.map fun n => s!"``{n.replacePrefix `Meaning .anonymous}")}"
  unless done.isEmpty do logError m!"in `unproved`, but proved or gone: {done}"
  let whole := (read.map lines).sum
  let all := (judging.map fun (_, s) => lines s).sum
  let sure := (functions.filter fun (n, _) => proved.contains n).map (·.2.2) |>.sum
  logInfo m!"to vouch for: {whole + all - sure} lines, {whole} that say what is right and {all - sure} of {all} that work it out. {proved.length} of {functions.length} functions are proved"

run_cmd check

end Meaning.Proof.Table
