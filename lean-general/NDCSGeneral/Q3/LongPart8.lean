import NDCSGeneral.Q3.LongData

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem longBlock64 : scan (segment 131072 2048) meter64 = meter65 := by decide +kernel
theorem longBlock65 : scan (segment 133120 2048) meter65 = meter66 := by decide +kernel
theorem longBlock66 : scan (segment 135168 2048) meter66 = meter67 := by decide +kernel
theorem longBlock67 : scan (segment 137216 2048) meter67 = meter68 := by decide +kernel
theorem longBlock68 : scan (segment 139264 2048) meter68 = meter69 := by decide +kernel
theorem longBlock69 : scan (segment 141312 2048) meter69 = meter70 := by decide +kernel
theorem longBlock70 : scan (segment 143360 2048) meter70 = meter71 := by decide +kernel
theorem longBlock71 : scan (segment 145408 2048) meter71 = meter72 := by decide +kernel

end NDCSGeneral.Q3.Wide
