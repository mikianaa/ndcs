import NDCSGeneral.Q3.FurtherData33

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_264 : walk (span20 802816 2048) from33 = bank264 := by decide +kernel
theorem step20_265 : walk (span20 804864 2048) bank264 = bank265 := by decide +kernel
theorem step20_266 : walk (span20 806912 2048) bank265 = bank266 := by decide +kernel
theorem step20_267 : walk (span20 808960 2048) bank266 = bank267 := by decide +kernel
theorem step20_268 : walk (span20 811008 2048) bank267 = bank268 := by decide +kernel
theorem step20_269 : walk (span20 813056 2048) bank268 = bank269 := by decide +kernel
theorem step20_270 : walk (span20 815104 2048) bank269 = bank270 := by decide +kernel
theorem step20_271 : walk (span20 817152 2048) bank270 = bank271 := by decide +kernel

end NDCSGeneral.Q3.Further
