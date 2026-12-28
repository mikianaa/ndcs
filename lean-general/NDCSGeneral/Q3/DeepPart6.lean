import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock48 : scan (segment 98304 2048) meter48 = meter49 := by decide +kernel
theorem deepBlock49 : scan (segment 100352 2048) meter49 = meter50 := by decide +kernel
theorem deepBlock50 : scan (segment 102400 2048) meter50 = meter51 := by decide +kernel
theorem deepBlock51 : scan (segment 104448 2048) meter51 = meter52 := by decide +kernel
theorem deepBlock52 : scan (segment 106496 2048) meter52 = meter53 := by decide +kernel
theorem deepBlock53 : scan (segment 108544 2048) meter53 = meter54 := by decide +kernel
theorem deepBlock54 : scan (segment 110592 2048) meter54 = meter55 := by decide +kernel
theorem deepBlock55 : scan (segment 112640 2048) meter55 = meter56 := by decide +kernel

end NDCSGeneral.Q3.Blocked
