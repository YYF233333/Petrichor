import Problems.Goals
import Types.Proof.Dec.Wf

namespace Problems

theorem p49_wfTy : WfTyGoal := fun _ => Types.wfTy_iff

theorem p49_wfEnv : WfEnvGoal := fun _ => Types.wfEnv_iff

end Problems
