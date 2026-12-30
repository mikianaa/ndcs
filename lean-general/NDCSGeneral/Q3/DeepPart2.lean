import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock16 : scan (segment 32768 2048) meter16 = meter17 := by decide +kernel
theorem deepBlock17 : scan (segment 34816 2048) meter17 = meter18 := by decide +kernel
theorem deepBlock18 : scan (segment 36864 2048) meter18 = meter19 := by decide +kernel
theorem deepBlock19 : scan (segment 38912 2048) meter19 = meter20 := by decide +kernel
theorem deepBlock20 : scan (segment 40960 2048) meter20 = meter21 := by decide +kernel
theorem deepBlock21 : scan (segment 43008 2048) meter21 = meter22 := by decide +kernel
theorem deepBlock22 : scan (segment 45056 2048) meter22 = meter23 := by decide +kernel
theorem deepBlock23 : scan (segment 47104 2048) meter23 = meter24 := by decide +kernel

end NDCSGeneral.Q3.Blocked
