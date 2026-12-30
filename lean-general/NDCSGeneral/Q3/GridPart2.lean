import NDCSGeneral.Q3.GridData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem gridBlock16 : scan (segment 32768 2048) meter16 = meter17 := by decide +kernel
theorem gridBlock17 : scan (segment 34816 2048) meter17 = meter18 := by decide +kernel
theorem gridBlock18 : scan (segment 36864 2048) meter18 = meter19 := by decide +kernel
theorem gridBlock19 : scan (segment 38912 2048) meter19 = meter20 := by decide +kernel
theorem gridBlock20 : scan (segment 40960 2048) meter20 = meter21 := by decide +kernel
theorem gridBlock21 : scan (segment 43008 2048) meter21 = meter22 := by decide +kernel
theorem gridBlock22 : scan (segment 45056 2048) meter22 = meter23 := by decide +kernel
theorem gridBlock23 : scan (segment 47104 2048) meter23 = meter24 := by decide +kernel

end NDCSGeneral.Q3.Grid
