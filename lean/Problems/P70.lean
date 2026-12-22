import Problems.NamesGoals
import Front.Check.Proof.Names

namespace Problems.P70

theorem p70_inherited : InheritedGoal := by
  intro v s n c args ok dc
  refine Check.inherited_iff ok.facts ok.items s n args dc fun c' h d e up hd k => ?_
  subst h
  exact ok.bases c' (.head _) d e up hd k

theorem p70_inherits_one : InheritsOneGoal := by
  sorry

theorem p70_mayUse : MayUseGoal := by
  sorry

theorem p70_finds_one : FindsOneGoal := by
  sorry

theorem p70_bare : BareGoal := by
  sorry

theorem p70_outside : OutsideGoal := by
  sorry

end Problems.P70
