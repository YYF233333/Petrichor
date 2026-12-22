import Problems.Goals
import Migrate.CheckProof

namespace Problems

theorem p48_factsOk : FactsOkGoal := by
  intro shape H P F
  exact Migrate.factsOk_iff shape H F

end Problems
