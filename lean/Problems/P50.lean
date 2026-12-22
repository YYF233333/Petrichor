import Problems.Goals
import Types.Proof.Dec.Cover

namespace Problems

theorem p50_cover : CoverGoal :=
  fun _ _ c _ _ h => (Types.Match.cover_iff c h).mp rfl

end Problems
