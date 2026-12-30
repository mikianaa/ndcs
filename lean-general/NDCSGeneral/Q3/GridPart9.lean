import NDCSGeneral.Q3.GridData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem gridBlock72 : scan (segment 147456 2048) meter72 = meter73 := by decide +kernel
theorem gridBlock73 : scan (segment 149504 2048) meter73 = meter74 := by decide +kernel
theorem gridBlock74 : scan (segment 151552 2048) meter74 = meter75 := by decide +kernel
theorem gridBlock75 : scan (segment 153600 2048) meter75 = meter76 := by decide +kernel
theorem gridBlock76 : scan (segment 155648 2048) meter76 = meter77 := by decide +kernel
theorem gridBlock77 : scan (segment 157696 2048) meter77 = meter78 := by decide +kernel
theorem gridBlock78 : scan (segment 159744 2048) meter78 = meter79 := by decide +kernel
theorem gridBlock79 : scan (segment 161792 2048) meter79 = meter80 := by decide +kernel

end NDCSGeneral.Q3.Grid
