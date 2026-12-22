import Problems.Goals
import Types.Proof.Dec.Meet

namespace Problems

theorem p43_satisfies : SatisfiesGoal := fun _ => Types.satisfies_iff

theorem p43_replaces : ReplacesGoal := fun _ => Types.replaces_iff

theorem p43_fulfils : FulfilsGoal := fun _ => Types.fulfils_iff

theorem p43_hasUpper : HasUpperGoal := fun _ => Types.hasUpper_iff

theorem p43_hasLower : HasLowerGoal := fun _ => Types.hasLower_iff

theorem p43_canMeet : CanMeetGoal := fun _ => Types.canMeet_iff

end Problems
