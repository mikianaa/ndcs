import NDCSGeneral.Q3.FurtherData40

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_320 : walk (span20 917504 2048) from40 = bank320 := by decide +kernel
theorem step20_321 : walk (span20 919552 2048) bank320 = bank321 := by decide +kernel
theorem step20_322 : walk (span20 921600 2048) bank321 = bank322 := by decide +kernel
theorem step20_323 : walk (span20 923648 2048) bank322 = bank323 := by decide +kernel
theorem step20_324 : walk (span20 925696 2048) bank323 = bank324 := by decide +kernel
theorem step20_325 : walk (span20 927744 2048) bank324 = bank325 := by decide +kernel
theorem step20_326 : walk (span20 929792 2048) bank325 = bank326 := by decide +kernel
theorem step20_327 : walk (span20 931840 2048) bank326 = bank327 := by decide +kernel

end NDCSGeneral.Q3.Further
