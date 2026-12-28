import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock120 : walk (segment 245760 2048) reg120 = reg121 := by decide +kernel
theorem extraBlock121 : walk (segment 247808 2048) reg121 = reg122 := by decide +kernel
theorem extraBlock122 : walk (segment 249856 2048) reg122 = reg123 := by decide +kernel
theorem extraBlock123 : walk (segment 251904 2048) reg123 = reg124 := by decide +kernel
theorem extraBlock124 : walk (segment 253952 2048) reg124 = reg125 := by decide +kernel
theorem extraBlock125 : walk (segment 256000 2048) reg125 = reg126 := by decide +kernel
theorem extraBlock126 : walk (segment 258048 2048) reg126 = reg127 := by decide +kernel
theorem extraBlock127 : walk (segment 260096 2048) reg127 = reg128 := by decide +kernel

end NDCSGeneral.Q3.Grid
