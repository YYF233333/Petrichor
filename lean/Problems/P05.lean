import Problems.Goals
import CoreK.Proof.Soundness

namespace CoreE.Problems

theorem p05_soundness : SoundnessGoal := CoreK.soundness

theorem p05_exits : ExitsCleanGoal := CoreK.exits_clean

end CoreE.Problems
