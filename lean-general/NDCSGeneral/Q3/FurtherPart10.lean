import NDCSGeneral.Q3.FurtherData10

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_80 : walk (span20 425984 2048) from10 = bank80 := by decide +kernel
theorem step20_81 : walk (span20 428032 2048) bank80 = bank81 := by decide +kernel
theorem step20_82 : walk (span20 430080 2048) bank81 = bank82 := by decide +kernel
theorem step20_83 : walk (span20 432128 2048) bank82 = bank83 := by decide +kernel
theorem step20_84 : walk (span20 434176 2048) bank83 = bank84 := by decide +kernel
theorem step20_85 : walk (span20 436224 2048) bank84 = bank85 := by decide +kernel
theorem step20_86 : walk (span20 438272 2048) bank85 = bank86 := by decide +kernel
theorem step20_87 : walk (span20 440320 2048) bank86 = bank87 := by decide +kernel

end NDCSGeneral.Q3.Further
