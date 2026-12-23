import Problems.Goals
import Types.Proof.Dec.Cap

namespace Problems

theorem p41_has : HasGoal := by
  intro H wf Δ P t w
  exact Types.has_iff wf w

end Problems
