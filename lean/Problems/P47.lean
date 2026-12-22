import Problems.Goals
import Migrate.SolveProof

namespace Problems

theorem p47_round : RoundGoal := by
  intro sub keeps has H wf P F facts a size sane
  exact Migrate.round_iff ⟨wf,sub H wf [],keeps H wf [],has H wf []⟩ facts size sane

end Problems
