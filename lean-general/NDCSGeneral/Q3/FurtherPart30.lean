import NDCSGeneral.Q3.FurtherData30

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_240 : walk (span20 753664 2048) from30 = bank240 := by decide +kernel
theorem step20_241 : walk (span20 755712 2048) bank240 = bank241 := by decide +kernel
theorem step20_242 : walk (span20 757760 2048) bank241 = bank242 := by decide +kernel
theorem step20_243 : walk (span20 759808 2048) bank242 = bank243 := by decide +kernel
theorem step20_244 : walk (span20 761856 2048) bank243 = bank244 := by decide +kernel
theorem step20_245 : walk (span20 763904 2048) bank244 = bank245 := by decide +kernel
theorem step20_246 : walk (span20 765952 2048) bank245 = bank246 := by decide +kernel
theorem step20_247 : walk (span20 768000 2048) bank246 = bank247 := by decide +kernel

end NDCSGeneral.Q3.Further
