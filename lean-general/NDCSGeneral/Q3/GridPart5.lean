import NDCSGeneral.Q3.GridData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem gridBlock40 : scan (segment 81920 2048) meter40 = meter41 := by decide +kernel
theorem gridBlock41 : scan (segment 83968 2048) meter41 = meter42 := by decide +kernel
theorem gridBlock42 : scan (segment 86016 2048) meter42 = meter43 := by decide +kernel
theorem gridBlock43 : scan (segment 88064 2048) meter43 = meter44 := by decide +kernel
theorem gridBlock44 : scan (segment 90112 2048) meter44 = meter45 := by decide +kernel
theorem gridBlock45 : scan (segment 92160 2048) meter45 = meter46 := by decide +kernel
theorem gridBlock46 : scan (segment 94208 2048) meter46 = meter47 := by decide +kernel
theorem gridBlock47 : scan (segment 96256 2048) meter47 = meter48 := by decide +kernel

end NDCSGeneral.Q3.Grid
