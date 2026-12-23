import Problems.Goals
import Types.Proof.Dec.Order

namespace Problems

theorem p40_sub : SubGoal := fun _ wf => Types.sub_iff wf

theorem p40_keeps : KeepsGoal := fun _ wf => Types.keeps_iff wf

end Problems
