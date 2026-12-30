import NDCSGeneral.Q3.FurtherData3

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_24 : walk (span20 311296 2048) from3 = bank24 := by decide +kernel
theorem step20_25 : walk (span20 313344 2048) bank24 = bank25 := by decide +kernel
theorem step20_26 : walk (span20 315392 2048) bank25 = bank26 := by decide +kernel
theorem step20_27 : walk (span20 317440 2048) bank26 = bank27 := by decide +kernel
theorem step20_28 : walk (span20 319488 2048) bank27 = bank28 := by decide +kernel
theorem step20_29 : walk (span20 321536 2048) bank28 = bank29 := by decide +kernel
theorem step20_30 : walk (span20 323584 2048) bank29 = bank30 := by decide +kernel
theorem step20_31 : walk (span20 325632 2048) bank30 = bank31 := by decide +kernel

end NDCSGeneral.Q3.Further
