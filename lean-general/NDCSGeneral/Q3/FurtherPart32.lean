import NDCSGeneral.Q3.FurtherData32

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_256 : walk (span20 786432 2048) from32 = bank256 := by decide +kernel
theorem step20_257 : walk (span20 788480 2048) bank256 = bank257 := by decide +kernel
theorem step20_258 : walk (span20 790528 2048) bank257 = bank258 := by decide +kernel
theorem step20_259 : walk (span20 792576 2048) bank258 = bank259 := by decide +kernel
theorem step20_260 : walk (span20 794624 2048) bank259 = bank260 := by decide +kernel
theorem step20_261 : walk (span20 796672 2048) bank260 = bank261 := by decide +kernel
theorem step20_262 : walk (span20 798720 2048) bank261 = bank262 := by decide +kernel
theorem step20_263 : walk (span20 800768 2048) bank262 = bank263 := by decide +kernel

end NDCSGeneral.Q3.Further
