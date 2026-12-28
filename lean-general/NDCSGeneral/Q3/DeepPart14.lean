import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock112 : scan (segment 229376 2048) meter112 = meter113 := by decide +kernel
theorem deepBlock113 : scan (segment 231424 2048) meter113 = meter114 := by decide +kernel
theorem deepBlock114 : scan (segment 233472 2048) meter114 = meter115 := by decide +kernel
theorem deepBlock115 : scan (segment 235520 2048) meter115 = meter116 := by decide +kernel
theorem deepBlock116 : scan (segment 237568 2048) meter116 = meter117 := by decide +kernel
theorem deepBlock117 : scan (segment 239616 2048) meter117 = meter118 := by decide +kernel
theorem deepBlock118 : scan (segment 241664 2048) meter118 = meter119 := by decide +kernel
theorem deepBlock119 : scan (segment 243712 2048) meter119 = meter120 := by decide +kernel

end NDCSGeneral.Q3.Blocked
