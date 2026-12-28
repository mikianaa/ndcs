import NDCSGeneral.Q3.FurtherData45

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_360 : walk (span20 999424 2048) from45 = bank360 := by decide +kernel
theorem step20_361 : walk (span20 1001472 2048) bank360 = bank361 := by decide +kernel
theorem step20_362 : walk (span20 1003520 2048) bank361 = bank362 := by decide +kernel
theorem step20_363 : walk (span20 1005568 2048) bank362 = bank363 := by decide +kernel
theorem step20_364 : walk (span20 1007616 2048) bank363 = bank364 := by decide +kernel
theorem step20_365 : walk (span20 1009664 2048) bank364 = bank365 := by decide +kernel
theorem step20_366 : walk (span20 1011712 2048) bank365 = bank366 := by decide +kernel
theorem step20_367 : walk (span20 1013760 2048) bank366 = bank367 := by decide +kernel

end NDCSGeneral.Q3.Further
