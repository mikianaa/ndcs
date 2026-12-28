import NDCSGeneral.Q3.FurtherData1

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_8 : walk (span20 278528 2048) from1 = bank8 := by decide +kernel
theorem step20_9 : walk (span20 280576 2048) bank8 = bank9 := by decide +kernel
theorem step20_10 : walk (span20 282624 2048) bank9 = bank10 := by decide +kernel
theorem step20_11 : walk (span20 284672 2048) bank10 = bank11 := by decide +kernel
theorem step20_12 : walk (span20 286720 2048) bank11 = bank12 := by decide +kernel
theorem step20_13 : walk (span20 288768 2048) bank12 = bank13 := by decide +kernel
theorem step20_14 : walk (span20 290816 2048) bank13 = bank14 := by decide +kernel
theorem step20_15 : walk (span20 292864 2048) bank14 = bank15 := by decide +kernel

end NDCSGeneral.Q3.Further
