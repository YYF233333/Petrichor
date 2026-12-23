import Problems.Goals
import Types.Proof.Dec.Conv

namespace Problems

theorem p44_conv : ConvGoal := fun _ => Types.conv_iff

theorem p44_eqable : EqableGoal := fun _ => Types.eqable_iff

theorem p44_orderable : OrderableGoal := fun _ => Types.orderable_iff

theorem p44_encodes : EncodesGoal := fun _ => Types.encodes_iff

theorem p44_castsTo : CastsToGoal :=
  fun _ wf Δ s t r _ => Types.castsTo_iff wf Δ s t r

theorem p44_conv_subst : ConvSubstGoal :=
  fun _ wf _ _ _ hσ fill _ _ _ _ => Types.Conv.subst wf hσ fill

end Problems
