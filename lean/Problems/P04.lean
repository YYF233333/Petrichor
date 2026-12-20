import Problems.Goals
import CoreK.Proof.Soundness

namespace CoreE.Problems

theorem p04_soundness : SoundnessGoal := CoreK.soundness

theorem p04_exits : ExitsCleanGoal := CoreK.exits_clean

end CoreE.Problems
