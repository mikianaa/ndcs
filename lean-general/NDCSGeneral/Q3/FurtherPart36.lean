import NDCSGeneral.Q3.FurtherData36

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_288 : walk (span20 851968 2048) from36 = bank288 := by decide +kernel
theorem step20_289 : walk (span20 854016 2048) bank288 = bank289 := by decide +kernel
theorem step20_290 : walk (span20 856064 2048) bank289 = bank290 := by decide +kernel
theorem step20_291 : walk (span20 858112 2048) bank290 = bank291 := by decide +kernel
theorem step20_292 : walk (span20 860160 2048) bank291 = bank292 := by decide +kernel
theorem step20_293 : walk (span20 862208 2048) bank292 = bank293 := by decide +kernel
theorem step20_294 : walk (span20 864256 2048) bank293 = bank294 := by decide +kernel
theorem step20_295 : walk (span20 866304 2048) bank294 = bank295 := by decide +kernel

end NDCSGeneral.Q3.Further
