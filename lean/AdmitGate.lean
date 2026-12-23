import Admit
import Front.Entry
import Ops
import CheckTotal

/-
The gate on every `@[export]` entry of this package, built by default. An
export missing from the lists below, a reachable panic, loop, `partial` or
`unsafe`, or an axiom beyond Lean's three standard ones fails the build
(CheckTotal.lean says how each is found).
-/

#assert_all_exports_covered [
  admit,
  Front.front,
  Ops.addInt,
  Ops.subInt,
  Ops.mulInt,
  Ops.negInt,
  Ops.divInt,
  Ops.modInt,
  Ops.eqInt,
  Ops.ltInt,
  Ops.leInt,
  Ops.notBool,
  Ops.eqBool,
  Ops.divisorOk,
  Ops.depthOk,
  Ops.addFloat,
  Ops.subFloat,
  Ops.mulFloat,
  Ops.divFloat,
  Ops.negFloat,
  Ops.eqFloat,
  Ops.ltFloat,
  Ops.leFloat,
  Ops.eqIntFloat,
  Ops.ltIntFloat,
  Ops.ltFloatInt,
  Ops.leIntFloat,
  Ops.leFloatInt,
  Ops.floatOfInt,
  Ops.intOfFloat,
  Ops.float32,
  Ops.floatFitsInt
]

#eval CheckTotal.assertCleanClosure
  [``admit,
   ``Ops.addInt, ``Ops.subInt, ``Ops.mulInt, ``Ops.negInt,
   ``Ops.divInt, ``Ops.modInt, ``Ops.eqInt, ``Ops.ltInt, ``Ops.leInt,
   ``Ops.notBool, ``Ops.eqBool, ``Ops.divisorOk, ``Ops.depthOk,
   ``Ops.addFloat, ``Ops.subFloat, ``Ops.mulFloat, ``Ops.divFloat, ``Ops.negFloat,
   ``Ops.eqFloat, ``Ops.ltFloat, ``Ops.leFloat, ``Ops.eqIntFloat, ``Ops.ltIntFloat,
   ``Ops.ltFloatInt, ``Ops.leIntFloat, ``Ops.leFloatInt, ``Ops.floatOfInt, ``Ops.intOfFloat,
   ``Ops.float32, ``Ops.floatFitsInt]
  [`CoreK, `CoreE, `KArtifact, `Admit, `Ops]

-- Questions to the host are the one thing in it that is not Lean (Front/Ask.lean).
#eval CheckTotal.assertCleanClosure [``Front.front] [`Front, `Check, `Language, `Library, `Types, `SyntaxKinds, `CoreK, `CoreE] [``Front.askHost]

/-- info: 'admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admit

/-- info: 'Front.front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Front.front

/-- info: 'Ops.addInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.addInt

/-- info: 'Ops.subInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.subInt

/-- info: 'Ops.mulInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.mulInt

/-- info: 'Ops.negInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.negInt

/-- info: 'Ops.divInt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Ops.divInt

/-- info: 'Ops.modInt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Ops.modInt

/-- info: 'Ops.eqInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.eqInt

/-- info: 'Ops.ltInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.ltInt

/-- info: 'Ops.leInt' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.leInt

/-- info: 'Ops.notBool' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.notBool

/-- info: 'Ops.eqBool' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.eqBool

/-- info: 'Ops.divisorOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.divisorOk

/-- info: 'Ops.depthOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Ops.depthOk

/-- info: 'Ops.addFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.addFloat

/-- info: 'Ops.subFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.subFloat

/-- info: 'Ops.mulFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.mulFloat

/-- info: 'Ops.divFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.divFloat

/-- info: 'Ops.negFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.negFloat

/-- info: 'Ops.eqFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.eqFloat

/-- info: 'Ops.ltFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.ltFloat

/-- info: 'Ops.leFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.leFloat

/-- info: 'Ops.eqIntFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.eqIntFloat

/-- info: 'Ops.ltIntFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.ltIntFloat

/-- info: 'Ops.ltFloatInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.ltFloatInt

/-- info: 'Ops.leIntFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.leIntFloat

/-- info: 'Ops.leFloatInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.leFloatInt

/-- info: 'Ops.floatOfInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Ops.floatOfInt

/-- info: 'Ops.intOfFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.intOfFloat

/-- info: 'Ops.float32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Ops.float32

/-- info: 'Ops.floatFitsInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ops.floatFitsInt
