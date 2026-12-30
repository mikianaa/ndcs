import NDCSGeneral.Q3.LongData

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem longBlock120 : scan (segment 245760 2048) meter120 = meter121 := by decide +kernel
theorem longBlock121 : scan (segment 247808 2048) meter121 = meter122 := by decide +kernel
theorem longBlock122 : scan (segment 249856 2048) meter122 = meter123 := by decide +kernel
theorem longBlock123 : scan (segment 251904 2048) meter123 = meter124 := by decide +kernel
theorem longBlock124 : scan (segment 253952 2048) meter124 = meter125 := by decide +kernel
theorem longBlock125 : scan (segment 256000 2048) meter125 = meter126 := by decide +kernel
theorem longBlock126 : scan (segment 258048 2048) meter126 = meter127 := by decide +kernel
theorem longBlock127 : scan (segment 260096 2048) meter127 = meter128 := by decide +kernel

end NDCSGeneral.Q3.Wide
