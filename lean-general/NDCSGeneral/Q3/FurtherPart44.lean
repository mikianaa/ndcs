import NDCSGeneral.Q3.FurtherData44

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_352 : walk (span20 983040 2048) from44 = bank352 := by decide +kernel
theorem step20_353 : walk (span20 985088 2048) bank352 = bank353 := by decide +kernel
theorem step20_354 : walk (span20 987136 2048) bank353 = bank354 := by decide +kernel
theorem step20_355 : walk (span20 989184 2048) bank354 = bank355 := by decide +kernel
theorem step20_356 : walk (span20 991232 2048) bank355 = bank356 := by decide +kernel
theorem step20_357 : walk (span20 993280 2048) bank356 = bank357 := by decide +kernel
theorem step20_358 : walk (span20 995328 2048) bank357 = bank358 := by decide +kernel
theorem step20_359 : walk (span20 997376 2048) bank358 = bank359 := by decide +kernel

end NDCSGeneral.Q3.Further
