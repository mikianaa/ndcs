import NDCSGeneral.Q3.FurtherData31

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_248 : walk (span20 770048 2048) from31 = bank248 := by decide +kernel
theorem step20_249 : walk (span20 772096 2048) bank248 = bank249 := by decide +kernel
theorem step20_250 : walk (span20 774144 2048) bank249 = bank250 := by decide +kernel
theorem step20_251 : walk (span20 776192 2048) bank250 = bank251 := by decide +kernel
theorem step20_252 : walk (span20 778240 2048) bank251 = bank252 := by decide +kernel
theorem step20_253 : walk (span20 780288 2048) bank252 = bank253 := by decide +kernel
theorem step20_254 : walk (span20 782336 2048) bank253 = bank254 := by decide +kernel
theorem step20_255 : walk (span20 784384 2048) bank254 = bank255 := by decide +kernel

end NDCSGeneral.Q3.Further
