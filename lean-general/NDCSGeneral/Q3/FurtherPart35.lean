import NDCSGeneral.Q3.FurtherData35

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_280 : walk (span20 835584 2048) from35 = bank280 := by decide +kernel
theorem step20_281 : walk (span20 837632 2048) bank280 = bank281 := by decide +kernel
theorem step20_282 : walk (span20 839680 2048) bank281 = bank282 := by decide +kernel
theorem step20_283 : walk (span20 841728 2048) bank282 = bank283 := by decide +kernel
theorem step20_284 : walk (span20 843776 2048) bank283 = bank284 := by decide +kernel
theorem step20_285 : walk (span20 845824 2048) bank284 = bank285 := by decide +kernel
theorem step20_286 : walk (span20 847872 2048) bank285 = bank286 := by decide +kernel
theorem step20_287 : walk (span20 849920 2048) bank286 = bank287 := by decide +kernel

end NDCSGeneral.Q3.Further
