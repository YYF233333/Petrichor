import Problems.Goals
import CoreK.Proof.Soundness

namespace CoreE.Problems

theorem p03_soundness : SoundnessGoal := @CoreK.soundness

theorem p03_exits : ExitsCleanGoal := @CoreK.exits_clean

end CoreE.Problems
