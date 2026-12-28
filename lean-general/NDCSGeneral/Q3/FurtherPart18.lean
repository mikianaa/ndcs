import NDCSGeneral.Q3.FurtherData18

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_144 : walk (span20 557056 2048) from18 = bank144 := by decide +kernel
theorem step20_145 : walk (span20 559104 2048) bank144 = bank145 := by decide +kernel
theorem step20_146 : walk (span20 561152 2048) bank145 = bank146 := by decide +kernel
theorem step20_147 : walk (span20 563200 2048) bank146 = bank147 := by decide +kernel
theorem step20_148 : walk (span20 565248 2048) bank147 = bank148 := by decide +kernel
theorem step20_149 : walk (span20 567296 2048) bank148 = bank149 := by decide +kernel
theorem step20_150 : walk (span20 569344 2048) bank149 = bank150 := by decide +kernel
theorem step20_151 : walk (span20 571392 2048) bank150 = bank151 := by decide +kernel

end NDCSGeneral.Q3.Further
