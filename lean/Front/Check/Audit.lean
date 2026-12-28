import Front.Work
import Front.Check.Program
import Front.Check.ToyScene
import Front.Check.LookupSample
import Front.Check.Proof.Accessor
import Front.Check.Proof.Defaults
import Front.Check.Proof.Names
import Front.Check.Proof.Notes
import Front.Check.Proof.Parts
import Lean.Elab.Command
import Lean.Meta.Match.MatcherInfo

/-
What a reader would have to look for in every part of the checker, looked for by Lean.

The view of a function comes from `View.mkFunc`: of the parameters that a call may leave
out, the ones like the rest go into it, and only there do they share one list of names for
their signals from the start (03 §3.4.3). With the constructor the type is right and the
names are wrong, which no proof about types shows. To match on a function type stays
allowed: a compiled `match` does not name the constructor.
-/

namespace Check.Audit
open Lean

/-- Made by Lean from a definition that is looked at itself. What is `private` is not: its
name looks like one of these until it is read as it was written. Nor is `_unsafe_rec`: of a
recursive definition it alone has the body as it was written. -/
def generated (env : Environment) (n : Name) : Bool :=
  match (privateToUserName? n).getD n with
  | .str _ "_unsafe_rec" => false
  | .str m "splitter" => m.isInternalDetail
  | user => user.isInternalDetail || Meta.isMatcherCore env n

/-- Whether the definition `n` builds a function type itself. -/
def builds (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo d) => !generated env n && (d.value.getUsedConstants.contains ``Types.TyN.func)
  | _ => false

/-- The definitions of the modules below `root` for which `bad` holds. -/
def among (env : Environment) (root : Name) (bad : Name → Bool) : Array Name :=
  env.constants.fold (init := #[]) fun found n _ =>
    match env.getModuleIdxFor? n with
    | some i => if (env.header.moduleNames[i.toNat]?.any root.isPrefixOf) && bad n then found.push n else found
    | none => found

-- It finds those that build, and lets one pass that only matches.
private def wrong (t : Types.View) : Types.View := .func false [] [t] none t
private def wrongs (t : Types.View) : List Types.View → Types.View
  | [] => .func false [] [t] none t
  | _ :: ts => wrongs t ts
private def right : Types.View → Bool
  | .func a .. => a
  | _ => false

run_cmd do
  let env ← getEnv
  -- `View.mkFunc` is in a file with `module`, which hides its body from every other such file.
  unless builds env ``wrong && builds env (Compiler.mkUnsafeRecName ``wrongs) && builds env ``Types.View.mkFunc && !builds env ``right do
    throwError "The audit does not see what it looks for. This file must have no `module`."
  let mut lost := #[]
  for path in ← System.FilePath.walkDir ("Front" / "Check") do
    if path.extension == some "lean" then
      let m := (path.withExtension "").components.foldl .str .anonymous
      unless m == env.mainModule || env.header.moduleNames.contains m do lost := lost.push m
  unless lost.isEmpty do throwError "The audit sees nothing of {lost.toList}. Import them in Front/Check/Audit.lean."
  let found := among env `Front.Check (builds env)
  unless found.isEmpty do
    throwError "These build the view of a function by its constructor: {found.toList}. Use View.mkFunc. Lean also writes the constructor for `f@(.func ..)`, and where the type of another variable depends on what is matched: match on a plain `f` there."

end Check.Audit
