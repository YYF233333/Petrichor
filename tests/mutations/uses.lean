/-
What each constant of some modules names, for run.py: its file and the last line of its declaration, or nothing where Lean
made it for itself, as the parts of a recursion; its name; and the names. Of a theorem only what it says counts, and not its
proof.

    lake env lean --run uses.lean MODULE...
-/
import Lean.DeclarationRange
import Lean.Util.FoldConsts

open Lean

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map ({ module := ·.toName })) {}
  let out ← IO.getStdout
  for module in env.header.moduleNames, data in env.header.moduleData do
    if [`Init, `Std, `Lean].contains module.getRoot then continue
    for c in data.constants do
      let place := match declRangeExt.find? env c.name with
        | some r => s!"{module.toString.replace "." "/"}.lean:{r.range.endPos.line}"
        | none => ""
      let names := match c with
        | .thmInfo t => t.type.getUsedConstants.toList
        | c => c.getUsedConstantsAsSet.toList
      out.putStrLn ("\t".intercalate (place :: toString c.name :: names.map toString))
