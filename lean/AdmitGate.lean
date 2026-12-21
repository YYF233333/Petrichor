import Admit
import CheckTotal

/-
Default-build totality & axiom gate on the production admission entry point
(`PLAN.md` §5.1–§5.2):
- `CheckTotal.assertCleanClosure` walks the transitive kernel + `@[csimp]`
  closure of `admit` with **zero exemptions**.
- `#print axioms admit` enforces only standard Lean classical axioms
  `[propext, Classical.choice, Quot.sound]`.
-/

#eval CheckTotal.assertCleanClosure
  [``admit]
  [`CoreK, `CoreE, `KArtifact, `Admit, `Ops, `Types, `Migrate, `Front, `EndToEnd]

/-- info: 'admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit
