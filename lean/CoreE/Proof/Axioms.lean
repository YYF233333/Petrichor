/-
The axioms theorems 1 and 2 rest on: propext, Classical.choice and Quot.sound,
and nothing else. A proof that uses `sorry` (sorryAx) or a new `axiom` fails
the build here.
-/
import CoreK.Proof.Soundness
import CoreE.Proof.StepStmt
import CoreE.Proof.Preserves
import CoreE.Proof.Example

/-- info: 'CoreK.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreK.soundness

/-- info: 'CoreK.exits_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreK.exits_clean

/-- info: 'CoreE.step_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreE.step_prim

/-- info: 'CoreE.lowering_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreE.lowering_preserves

/-- info: 'CoreE.never_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreE.never_stuck

/-- info: 'CoreE.assumptions_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreE.assumptions_met

/-- info: 'CoreE.assumptions_met_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreE.assumptions_met_slot
