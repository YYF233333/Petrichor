import Problems.Goals
import Types.Proof.Dec.Common

namespace Problems

theorem p45_fits : FitsGoal := fun _ => Types.fits_iff

theorem p45_common : CommonGoal := fun _ => Types.common_iff

end Problems
