import NDCSGeneral.Q3.TwentyData

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem knotBlock88 : scan (segment 180224 2048) meter88 = meter89 := by decide +kernel
theorem knotBlock89 : scan (segment 182272 2048) meter89 = meter90 := by decide +kernel
theorem knotBlock90 : scan (segment 184320 2048) meter90 = meter91 := by decide +kernel
theorem knotBlock91 : scan (segment 186368 2048) meter91 = meter92 := by decide +kernel
theorem knotBlock92 : scan (segment 188416 2048) meter92 = meter93 := by decide +kernel
theorem knotBlock93 : scan (segment 190464 2048) meter93 = meter94 := by decide +kernel
theorem knotBlock94 : scan (segment 192512 2048) meter94 = meter95 := by decide +kernel
theorem knotBlock95 : scan (segment 194560 2048) meter95 = meter96 := by decide +kernel

end NDCSGeneral.Q3.Twenty
