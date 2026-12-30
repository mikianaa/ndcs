import NDCSGeneral.Q3.GridData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem gridBlock8 : scan (segment 16384 2048) meter8 = meter9 := by decide +kernel
theorem gridBlock9 : scan (segment 18432 2048) meter9 = meter10 := by decide +kernel
theorem gridBlock10 : scan (segment 20480 2048) meter10 = meter11 := by decide +kernel
theorem gridBlock11 : scan (segment 22528 2048) meter11 = meter12 := by decide +kernel
theorem gridBlock12 : scan (segment 24576 2048) meter12 = meter13 := by decide +kernel
theorem gridBlock13 : scan (segment 26624 2048) meter13 = meter14 := by decide +kernel
theorem gridBlock14 : scan (segment 28672 2048) meter14 = meter15 := by decide +kernel
theorem gridBlock15 : scan (segment 30720 2048) meter15 = meter16 := by decide +kernel

end NDCSGeneral.Q3.Grid
