import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock64 : walk (segment 131072 2048) reg64 = reg65 := by decide +kernel
theorem extraBlock65 : walk (segment 133120 2048) reg65 = reg66 := by decide +kernel
theorem extraBlock66 : walk (segment 135168 2048) reg66 = reg67 := by decide +kernel
theorem extraBlock67 : walk (segment 137216 2048) reg67 = reg68 := by decide +kernel
theorem extraBlock68 : walk (segment 139264 2048) reg68 = reg69 := by decide +kernel
theorem extraBlock69 : walk (segment 141312 2048) reg69 = reg70 := by decide +kernel
theorem extraBlock70 : walk (segment 143360 2048) reg70 = reg71 := by decide +kernel
theorem extraBlock71 : walk (segment 145408 2048) reg71 = reg72 := by decide +kernel

end NDCSGeneral.Q3.Grid
