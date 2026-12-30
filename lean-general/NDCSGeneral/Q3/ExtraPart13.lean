import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock104 : walk (segment 212992 2048) reg104 = reg105 := by decide +kernel
theorem extraBlock105 : walk (segment 215040 2048) reg105 = reg106 := by decide +kernel
theorem extraBlock106 : walk (segment 217088 2048) reg106 = reg107 := by decide +kernel
theorem extraBlock107 : walk (segment 219136 2048) reg107 = reg108 := by decide +kernel
theorem extraBlock108 : walk (segment 221184 2048) reg108 = reg109 := by decide +kernel
theorem extraBlock109 : walk (segment 223232 2048) reg109 = reg110 := by decide +kernel
theorem extraBlock110 : walk (segment 225280 2048) reg110 = reg111 := by decide +kernel
theorem extraBlock111 : walk (segment 227328 2048) reg111 = reg112 := by decide +kernel

end NDCSGeneral.Q3.Grid
