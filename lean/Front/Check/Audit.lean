import Front.Check.Conv
import Front.Check.Names
import Front.Check.Const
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
name looks like one of these until it is read as it was written. -/
def generated (env : Environment) (n : Name) : Bool :=
  ((privateToUserName? n).getD n).isInternalDetail || Meta.isMatcherCore env n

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

-- It finds one that builds, and lets one pass that only matches.
private def wrong (t : Types.View) : Types.View := .func false [] [t] none t
private def right : Types.View → Bool
  | .func a .. => a
  | _ => false

run_cmd do
  let env ← getEnv
  -- `View.mkFunc` is in a file with `module`, which hides its body from every other such file.
  unless builds env ``wrong && builds env ``Types.View.mkFunc && !builds env ``right do
    throwError "The audit does not see what it looks for. This file must have no `module`."
  let found := among env `Front.Check (builds env)
  unless found.isEmpty do
    throwError "These build the view of a function by its constructor. Use View.mkFunc: {found.toList}"

end Check.Audit
