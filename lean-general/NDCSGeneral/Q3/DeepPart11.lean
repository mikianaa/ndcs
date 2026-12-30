import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock88 : scan (segment 180224 2048) meter88 = meter89 := by decide +kernel
theorem deepBlock89 : scan (segment 182272 2048) meter89 = meter90 := by decide +kernel
theorem deepBlock90 : scan (segment 184320 2048) meter90 = meter91 := by decide +kernel
theorem deepBlock91 : scan (segment 186368 2048) meter91 = meter92 := by decide +kernel
theorem deepBlock92 : scan (segment 188416 2048) meter92 = meter93 := by decide +kernel
theorem deepBlock93 : scan (segment 190464 2048) meter93 = meter94 := by decide +kernel
theorem deepBlock94 : scan (segment 192512 2048) meter94 = meter95 := by decide +kernel
theorem deepBlock95 : scan (segment 194560 2048) meter95 = meter96 := by decide +kernel

end NDCSGeneral.Q3.Blocked
