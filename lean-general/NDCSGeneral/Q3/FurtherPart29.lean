import NDCSGeneral.Q3.FurtherData29

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_232 : walk (span20 737280 2048) from29 = bank232 := by decide +kernel
theorem step20_233 : walk (span20 739328 2048) bank232 = bank233 := by decide +kernel
theorem step20_234 : walk (span20 741376 2048) bank233 = bank234 := by decide +kernel
theorem step20_235 : walk (span20 743424 2048) bank234 = bank235 := by decide +kernel
theorem step20_236 : walk (span20 745472 2048) bank235 = bank236 := by decide +kernel
theorem step20_237 : walk (span20 747520 2048) bank236 = bank237 := by decide +kernel
theorem step20_238 : walk (span20 749568 2048) bank237 = bank238 := by decide +kernel
theorem step20_239 : walk (span20 751616 2048) bank238 = bank239 := by decide +kernel

end NDCSGeneral.Q3.Further
