import NDCSGeneral.Q3.FurtherData34

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_272 : walk (span20 819200 2048) from34 = bank272 := by decide +kernel
theorem step20_273 : walk (span20 821248 2048) bank272 = bank273 := by decide +kernel
theorem step20_274 : walk (span20 823296 2048) bank273 = bank274 := by decide +kernel
theorem step20_275 : walk (span20 825344 2048) bank274 = bank275 := by decide +kernel
theorem step20_276 : walk (span20 827392 2048) bank275 = bank276 := by decide +kernel
theorem step20_277 : walk (span20 829440 2048) bank276 = bank277 := by decide +kernel
theorem step20_278 : walk (span20 831488 2048) bank277 = bank278 := by decide +kernel
theorem step20_279 : walk (span20 833536 2048) bank278 = bank279 := by decide +kernel

end NDCSGeneral.Q3.Further
