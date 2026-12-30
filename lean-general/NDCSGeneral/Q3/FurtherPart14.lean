import NDCSGeneral.Q3.FurtherData14

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_112 : walk (span20 491520 2048) from14 = bank112 := by decide +kernel
theorem step20_113 : walk (span20 493568 2048) bank112 = bank113 := by decide +kernel
theorem step20_114 : walk (span20 495616 2048) bank113 = bank114 := by decide +kernel
theorem step20_115 : walk (span20 497664 2048) bank114 = bank115 := by decide +kernel
theorem step20_116 : walk (span20 499712 2048) bank115 = bank116 := by decide +kernel
theorem step20_117 : walk (span20 501760 2048) bank116 = bank117 := by decide +kernel
theorem step20_118 : walk (span20 503808 2048) bank117 = bank118 := by decide +kernel
theorem step20_119 : walk (span20 505856 2048) bank118 = bank119 := by decide +kernel

end NDCSGeneral.Q3.Further
