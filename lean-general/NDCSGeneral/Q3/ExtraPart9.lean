import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock72 : walk (segment 147456 2048) reg72 = reg73 := by decide +kernel
theorem extraBlock73 : walk (segment 149504 2048) reg73 = reg74 := by decide +kernel
theorem extraBlock74 : walk (segment 151552 2048) reg74 = reg75 := by decide +kernel
theorem extraBlock75 : walk (segment 153600 2048) reg75 = reg76 := by decide +kernel
theorem extraBlock76 : walk (segment 155648 2048) reg76 = reg77 := by decide +kernel
theorem extraBlock77 : walk (segment 157696 2048) reg77 = reg78 := by decide +kernel
theorem extraBlock78 : walk (segment 159744 2048) reg78 = reg79 := by decide +kernel
theorem extraBlock79 : walk (segment 161792 2048) reg79 = reg80 := by decide +kernel

end NDCSGeneral.Q3.Grid
