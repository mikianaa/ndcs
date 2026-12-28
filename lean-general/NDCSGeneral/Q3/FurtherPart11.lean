import NDCSGeneral.Q3.FurtherData11

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_88 : walk (span20 442368 2048) from11 = bank88 := by decide +kernel
theorem step20_89 : walk (span20 444416 2048) bank88 = bank89 := by decide +kernel
theorem step20_90 : walk (span20 446464 2048) bank89 = bank90 := by decide +kernel
theorem step20_91 : walk (span20 448512 2048) bank90 = bank91 := by decide +kernel
theorem step20_92 : walk (span20 450560 2048) bank91 = bank92 := by decide +kernel
theorem step20_93 : walk (span20 452608 2048) bank92 = bank93 := by decide +kernel
theorem step20_94 : walk (span20 454656 2048) bank93 = bank94 := by decide +kernel
theorem step20_95 : walk (span20 456704 2048) bank94 = bank95 := by decide +kernel

end NDCSGeneral.Q3.Further
