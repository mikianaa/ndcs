import NDCSGeneral.Q3.AfterData

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

theorem lateBlock32 : scan (segment 65536 2048) meter32 = meter33 := by decide +kernel
theorem lateBlock33 : scan (segment 67584 2048) meter33 = meter34 := by decide +kernel
theorem lateBlock34 : scan (segment 69632 2048) meter34 = meter35 := by decide +kernel
theorem lateBlock35 : scan (segment 71680 2048) meter35 = meter36 := by decide +kernel
theorem lateBlock36 : scan (segment 73728 2048) meter36 = meter37 := by decide +kernel
theorem lateBlock37 : scan (segment 75776 2048) meter37 = meter38 := by decide +kernel
theorem lateBlock38 : scan (segment 77824 2048) meter38 = meter39 := by decide +kernel
theorem lateBlock39 : scan (segment 79872 2048) meter39 = meter40 := by decide +kernel

end NDCSGeneral.Q3.After
