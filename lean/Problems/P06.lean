import Problems.Goals
import CoreK.Proof.Soundness

namespace CoreE.Problems
open CoreK

theorem p06_soundness : SoundnessGoal := CoreK.soundness

theorem p06_exits : ExitsCleanGoal := CoreK.exits_clean

end CoreE.Problems
