import NDCSGeneral.Q3.AfterData

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

theorem lateBlock0 : scan (segment 13 2035) meter0 = meter1 := by decide +kernel
theorem lateBlock1 : scan (segment 2048 2048) meter1 = meter2 := by decide +kernel
theorem lateBlock2 : scan (segment 4096 2048) meter2 = meter3 := by decide +kernel
theorem lateBlock3 : scan (segment 6144 2048) meter3 = meter4 := by decide +kernel
theorem lateBlock4 : scan (segment 8192 2048) meter4 = meter5 := by decide +kernel
theorem lateBlock5 : scan (segment 10240 2048) meter5 = meter6 := by decide +kernel
theorem lateBlock6 : scan (segment 12288 2048) meter6 = meter7 := by decide +kernel
theorem lateBlock7 : scan (segment 14336 2048) meter7 = meter8 := by decide +kernel

end NDCSGeneral.Q3.After
