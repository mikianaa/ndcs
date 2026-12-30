import NDCSGeneral.Q3.AfterData

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

theorem lateBlock104 : scan (segment 212992 2048) meter104 = meter105 := by decide +kernel
theorem lateBlock105 : scan (segment 215040 2048) meter105 = meter106 := by decide +kernel
theorem lateBlock106 : scan (segment 217088 2048) meter106 = meter107 := by decide +kernel
theorem lateBlock107 : scan (segment 219136 2048) meter107 = meter108 := by decide +kernel
theorem lateBlock108 : scan (segment 221184 2048) meter108 = meter109 := by decide +kernel
theorem lateBlock109 : scan (segment 223232 2048) meter109 = meter110 := by decide +kernel
theorem lateBlock110 : scan (segment 225280 2048) meter110 = meter111 := by decide +kernel
theorem lateBlock111 : scan (segment 227328 2048) meter111 = meter112 := by decide +kernel

end NDCSGeneral.Q3.After
