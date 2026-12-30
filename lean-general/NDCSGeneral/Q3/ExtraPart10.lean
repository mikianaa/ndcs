import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock80 : walk (segment 163840 2048) reg80 = reg81 := by decide +kernel
theorem extraBlock81 : walk (segment 165888 2048) reg81 = reg82 := by decide +kernel
theorem extraBlock82 : walk (segment 167936 2048) reg82 = reg83 := by decide +kernel
theorem extraBlock83 : walk (segment 169984 2048) reg83 = reg84 := by decide +kernel
theorem extraBlock84 : walk (segment 172032 2048) reg84 = reg85 := by decide +kernel
theorem extraBlock85 : walk (segment 174080 2048) reg85 = reg86 := by decide +kernel
theorem extraBlock86 : walk (segment 176128 2048) reg86 = reg87 := by decide +kernel
theorem extraBlock87 : walk (segment 178176 2048) reg87 = reg88 := by decide +kernel

end NDCSGeneral.Q3.Grid
