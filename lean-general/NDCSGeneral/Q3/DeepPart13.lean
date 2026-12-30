import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock104 : scan (segment 212992 2048) meter104 = meter105 := by decide +kernel
theorem deepBlock105 : scan (segment 215040 2048) meter105 = meter106 := by decide +kernel
theorem deepBlock106 : scan (segment 217088 2048) meter106 = meter107 := by decide +kernel
theorem deepBlock107 : scan (segment 219136 2048) meter107 = meter108 := by decide +kernel
theorem deepBlock108 : scan (segment 221184 2048) meter108 = meter109 := by decide +kernel
theorem deepBlock109 : scan (segment 223232 2048) meter109 = meter110 := by decide +kernel
theorem deepBlock110 : scan (segment 225280 2048) meter110 = meter111 := by decide +kernel
theorem deepBlock111 : scan (segment 227328 2048) meter111 = meter112 := by decide +kernel

end NDCSGeneral.Q3.Blocked
