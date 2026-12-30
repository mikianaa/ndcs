import NDCSGeneral.Q3.FurtherData15

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_120 : walk (span20 507904 2048) from15 = bank120 := by decide +kernel
theorem step20_121 : walk (span20 509952 2048) bank120 = bank121 := by decide +kernel
theorem step20_122 : walk (span20 512000 2048) bank121 = bank122 := by decide +kernel
theorem step20_123 : walk (span20 514048 2048) bank122 = bank123 := by decide +kernel
theorem step20_124 : walk (span20 516096 2048) bank123 = bank124 := by decide +kernel
theorem step20_125 : walk (span20 518144 2048) bank124 = bank125 := by decide +kernel
theorem step20_126 : walk (span20 520192 2048) bank125 = bank126 := by decide +kernel
theorem step20_127 : walk (span20 522240 2048) bank126 = bank127 := by decide +kernel

end NDCSGeneral.Q3.Further
