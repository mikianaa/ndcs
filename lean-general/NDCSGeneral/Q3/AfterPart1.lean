import NDCSGeneral.Q3.AfterData

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

theorem lateBlock8 : scan (segment 16384 2048) meter8 = meter9 := by decide +kernel
theorem lateBlock9 : scan (segment 18432 2048) meter9 = meter10 := by decide +kernel
theorem lateBlock10 : scan (segment 20480 2048) meter10 = meter11 := by decide +kernel
theorem lateBlock11 : scan (segment 22528 2048) meter11 = meter12 := by decide +kernel
theorem lateBlock12 : scan (segment 24576 2048) meter12 = meter13 := by decide +kernel
theorem lateBlock13 : scan (segment 26624 2048) meter13 = meter14 := by decide +kernel
theorem lateBlock14 : scan (segment 28672 2048) meter14 = meter15 := by decide +kernel
theorem lateBlock15 : scan (segment 30720 2048) meter15 = meter16 := by decide +kernel

end NDCSGeneral.Q3.After
