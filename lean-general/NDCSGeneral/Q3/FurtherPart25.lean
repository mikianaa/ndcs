import NDCSGeneral.Q3.FurtherData25

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_200 : walk (span20 671744 2048) from25 = bank200 := by decide +kernel
theorem step20_201 : walk (span20 673792 2048) bank200 = bank201 := by decide +kernel
theorem step20_202 : walk (span20 675840 2048) bank201 = bank202 := by decide +kernel
theorem step20_203 : walk (span20 677888 2048) bank202 = bank203 := by decide +kernel
theorem step20_204 : walk (span20 679936 2048) bank203 = bank204 := by decide +kernel
theorem step20_205 : walk (span20 681984 2048) bank204 = bank205 := by decide +kernel
theorem step20_206 : walk (span20 684032 2048) bank205 = bank206 := by decide +kernel
theorem step20_207 : walk (span20 686080 2048) bank206 = bank207 := by decide +kernel

end NDCSGeneral.Q3.Further
