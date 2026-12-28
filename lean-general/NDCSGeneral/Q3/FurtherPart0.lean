import NDCSGeneral.Q3.FurtherData0

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_0 : walk (span20 262144 2048) from0 = bank0 := by decide +kernel
theorem step20_1 : walk (span20 264192 2048) bank0 = bank1 := by decide +kernel
theorem step20_2 : walk (span20 266240 2048) bank1 = bank2 := by decide +kernel
theorem step20_3 : walk (span20 268288 2048) bank2 = bank3 := by decide +kernel
theorem step20_4 : walk (span20 270336 2048) bank3 = bank4 := by decide +kernel
theorem step20_5 : walk (span20 272384 2048) bank4 = bank5 := by decide +kernel
theorem step20_6 : walk (span20 274432 2048) bank5 = bank6 := by decide +kernel
theorem step20_7 : walk (span20 276480 2048) bank6 = bank7 := by decide +kernel

end NDCSGeneral.Q3.Further
