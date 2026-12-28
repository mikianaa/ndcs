import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock120 : scan (segment 245760 2048) meter120 = meter121 := by decide +kernel
theorem deepBlock121 : scan (segment 247808 2048) meter121 = meter122 := by decide +kernel
theorem deepBlock122 : scan (segment 249856 2048) meter122 = meter123 := by decide +kernel
theorem deepBlock123 : scan (segment 251904 2048) meter123 = meter124 := by decide +kernel
theorem deepBlock124 : scan (segment 253952 2048) meter124 = meter125 := by decide +kernel
theorem deepBlock125 : scan (segment 256000 2048) meter125 = meter126 := by decide +kernel
theorem deepBlock126 : scan (segment 258048 2048) meter126 = meter127 := by decide +kernel
theorem deepBlock127 : scan (segment 260096 2048) meter127 = meter128 := by decide +kernel

end NDCSGeneral.Q3.Blocked
