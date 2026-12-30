import NDCSGeneral.Q3.GridData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem gridBlock0 : scan (segment 7 2041) meter0 = meter1 := by decide +kernel
theorem gridBlock1 : scan (segment 2048 2048) meter1 = meter2 := by decide +kernel
theorem gridBlock2 : scan (segment 4096 2048) meter2 = meter3 := by decide +kernel
theorem gridBlock3 : scan (segment 6144 2048) meter3 = meter4 := by decide +kernel
theorem gridBlock4 : scan (segment 8192 2048) meter4 = meter5 := by decide +kernel
theorem gridBlock5 : scan (segment 10240 2048) meter5 = meter6 := by decide +kernel
theorem gridBlock6 : scan (segment 12288 2048) meter6 = meter7 := by decide +kernel
theorem gridBlock7 : scan (segment 14336 2048) meter7 = meter8 := by decide +kernel

end NDCSGeneral.Q3.Grid
