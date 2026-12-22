import Front.Check.Fit
import CoreE.Text
import CoreE.Lower

/-
`Check.Fit` beside `checkE` on the programs of tests/core-e: what the invariant accepts,
`checkE` has to accept. The programs of `pending` have forms that `checkE` does not take
yet; the invariant has to accept them. The exceptions are listed, each with its reason,
and one that no longer is an exception fails.
-/

open CoreK CoreE Check.Fit

def dir : System.FilePath := ".." / "tests" / "core-e"

/-- Where the two differ on forms that `checkE` takes. -/
def differ : List (String × String) :=
  [("reassign.e", "`later` replaces an Empty+Node by a Node, where §8.2.1 wants the same type"),
   ("stale-drop.e", "a tuple with a value that has moved, which only its being dropped makes harmless"),
   ("jointy.e", "a parameter of a tuple type has no lowering yet, but breaks no rule")]

/-- Pending programs that break a rule of §8.2.1 on holdings. -/
def broken : List (String × String) :=
  [("bind.e", "the join is entered with `args`, which the jumps do not hold any more: `more_0 at args`"),
   ("regroup.e", "as bind.e"),
   ("default.e", "as bind.e: `into_0 at args`"),
   ("shared-copy.e", "one arm ends holding `pts_0`, the other nothing: `case` on a borrow"),
   ("upcast-mixed.e", "one arm ends with the holding that `view Object` makes: a scope in the arm")]

def files (d : System.FilePath) : IO (Array System.FilePath) := do
  return (((← d.readDir).map (·.path)).filter (·.extension == some "e")).qsort (·.toString < ·.toString)

def typeParams (p : Program) (e : EEntry) : List String :=
  ((p.contractOf e.name).map fun c => c.typeParams.toList.map (·.name)).getD []

def says : Except String Unit → String
  | .ok _ => "accepts"
  | .error e => s!"refuses: {e}"

/-- With the files to look at in place of all: what each of the two says. -/
def main (args : List String) : IO UInt32 := do
  let mut bad := 0
  let mut seen := 0
  let mut met : List String := []
  let all ← if args.isEmpty then do
      let now := (← files dir) ++ (← files (dir / "reject"))
      pure (now.map (·, false) ++ (← files (dir / "pending")).map (·, true))
    else pure (args.toArray.map fun a => (System.FilePath.mk a, true))
  for (f, pending) in all do
    let name := f.fileName.getD ""
    match CoreE.parse (← IO.FS.readFile f) with
    | .error e => IO.println s!"FAIL {name}: does not parse: {e}"; bad := bad + 1
    | .ok p =>
      seen := seen + 1
      -- `checkE` takes a class to carry a holding if Σ has a request that releases it.
      let fits := program p fun e => if pending then owns p.sigma (typeParams p.sigma e) 8 else p.sigma.owns
      let theirs := checkE p
      let agrees := if pending then fits.isOk else fits.isOk == theirs.isOk
      let known := ((if pending then broken else differ).lookup name).isSome && args.isEmpty
      if known then met := name :: met
      if agrees == known then
        bad := bad + 1
        IO.println s!"FAIL {name}{if known then " is no exception any more" else ""}\n  the invariant {says fits}\n  checkE {says theirs}"
  if args.isEmpty then
    for (name, _) in differ ++ broken do
      unless met.contains name do IO.println s!"FAIL {name}: listed, but not there"; bad := bad + 1
  IO.println s!"{seen} programs, {met.length} listed exceptions, {bad} failures"
  return if bad == 0 then 0 else 1
