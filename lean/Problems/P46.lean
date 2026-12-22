import Problems.Goals
import Types.Proof.Dec.Shape

namespace Problems

theorem p46_shapedTy : ShapedTyGoal := Types.shapedTy_iff

theorem p46_shapedEnv : ShapedEnvGoal := Types.shapedEnv_iff

theorem p46_shapedClass : ShapedClassGoal := Types.shapedClass_iff

theorem p46_shapedIface : ShapedIfaceGoal := Types.shapedIface_iff

theorem p46_shapedStruct : ShapedStructGoal := Types.shapedStruct_iff

theorem p46_shapedEnum : ShapedEnumGoal := Types.shapedEnum_iff

end Problems
