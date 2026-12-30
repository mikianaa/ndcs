import NDCSGeneral.Q3.LongData

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem longBlock24 : scan (segment 49152 2048) meter24 = meter25 := by decide +kernel
theorem longBlock25 : scan (segment 51200 2048) meter25 = meter26 := by decide +kernel
theorem longBlock26 : scan (segment 53248 2048) meter26 = meter27 := by decide +kernel
theorem longBlock27 : scan (segment 55296 2048) meter27 = meter28 := by decide +kernel
theorem longBlock28 : scan (segment 57344 2048) meter28 = meter29 := by decide +kernel
theorem longBlock29 : scan (segment 59392 2048) meter29 = meter30 := by decide +kernel
theorem longBlock30 : scan (segment 61440 2048) meter30 = meter31 := by decide +kernel
theorem longBlock31 : scan (segment 63488 2048) meter31 = meter32 := by decide +kernel

end NDCSGeneral.Q3.Wide
