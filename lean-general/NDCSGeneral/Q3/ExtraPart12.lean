import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock96 : walk (segment 196608 2048) reg96 = reg97 := by decide +kernel
theorem extraBlock97 : walk (segment 198656 2048) reg97 = reg98 := by decide +kernel
theorem extraBlock98 : walk (segment 200704 2048) reg98 = reg99 := by decide +kernel
theorem extraBlock99 : walk (segment 202752 2048) reg99 = reg100 := by decide +kernel
theorem extraBlock100 : walk (segment 204800 2048) reg100 = reg101 := by decide +kernel
theorem extraBlock101 : walk (segment 206848 2048) reg101 = reg102 := by decide +kernel
theorem extraBlock102 : walk (segment 208896 2048) reg102 = reg103 := by decide +kernel
theorem extraBlock103 : walk (segment 210944 2048) reg103 = reg104 := by decide +kernel

end NDCSGeneral.Q3.Grid
