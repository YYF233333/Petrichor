/-
The clauses of docs/spec by address, as tests/cases/index.py names and fingerprints them, and
`§"4.3.2.1"`: an address in the code, which the build refuses where there is no such clause.
-/
import Lean.Elab.Command
import Lean.Elab.Eval

namespace Meaning
open Lean Elab Term

/-- Address and fingerprint of every clause of chapters 1 to 7. -/
def rules : List (String × String) :=
  (include_str "../../tests/cases/rules.txt").splitOn "\n" |>.filterMap fun line =>
    match line.splitOn " " with
    | address :: print :: _ => if address.startsWith "#" then none else some (address, print)
    | _ => none

/-- The addresses that the code of each module names. -/
initialize named : SimplePersistentEnvExtension String (Array String) ← registerSimplePersistentEnvExtension {
  addEntryFn := Array.push
  addImportedFn := fun all => all.foldl (· ++ ·) #[] }

elab:max "§" address:str : term => do
  let a := address.getString
  if (rules.lookup a).isNone then throwErrorAt address "docs/spec has no clause {a}"
  modifyEnv (named.addEntry · a)
  return mkStrLit a

end Meaning
