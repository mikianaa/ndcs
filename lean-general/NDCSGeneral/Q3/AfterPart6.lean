import NDCSGeneral.Q3.AfterData

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

theorem lateBlock48 : scan (segment 98304 2048) meter48 = meter49 := by decide +kernel
theorem lateBlock49 : scan (segment 100352 2048) meter49 = meter50 := by decide +kernel
theorem lateBlock50 : scan (segment 102400 2048) meter50 = meter51 := by decide +kernel
theorem lateBlock51 : scan (segment 104448 2048) meter51 = meter52 := by decide +kernel
theorem lateBlock52 : scan (segment 106496 2048) meter52 = meter53 := by decide +kernel
theorem lateBlock53 : scan (segment 108544 2048) meter53 = meter54 := by decide +kernel
theorem lateBlock54 : scan (segment 110592 2048) meter54 = meter55 := by decide +kernel
theorem lateBlock55 : scan (segment 112640 2048) meter55 = meter56 := by decide +kernel

end NDCSGeneral.Q3.After
