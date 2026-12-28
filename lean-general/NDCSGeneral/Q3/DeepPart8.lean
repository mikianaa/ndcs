import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock64 : scan (segment 131072 2048) meter64 = meter65 := by decide +kernel
theorem deepBlock65 : scan (segment 133120 2048) meter65 = meter66 := by decide +kernel
theorem deepBlock66 : scan (segment 135168 2048) meter66 = meter67 := by decide +kernel
theorem deepBlock67 : scan (segment 137216 2048) meter67 = meter68 := by decide +kernel
theorem deepBlock68 : scan (segment 139264 2048) meter68 = meter69 := by decide +kernel
theorem deepBlock69 : scan (segment 141312 2048) meter69 = meter70 := by decide +kernel
theorem deepBlock70 : scan (segment 143360 2048) meter70 = meter71 := by decide +kernel
theorem deepBlock71 : scan (segment 145408 2048) meter71 = meter72 := by decide +kernel

end NDCSGeneral.Q3.Blocked
