import NDCSGeneral.Q3.FurtherData37

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_296 : walk (span20 868352 2048) from37 = bank296 := by decide +kernel
theorem step20_297 : walk (span20 870400 2048) bank296 = bank297 := by decide +kernel
theorem step20_298 : walk (span20 872448 2048) bank297 = bank298 := by decide +kernel
theorem step20_299 : walk (span20 874496 2048) bank298 = bank299 := by decide +kernel
theorem step20_300 : walk (span20 876544 2048) bank299 = bank300 := by decide +kernel
theorem step20_301 : walk (span20 878592 2048) bank300 = bank301 := by decide +kernel
theorem step20_302 : walk (span20 880640 2048) bank301 = bank302 := by decide +kernel
theorem step20_303 : walk (span20 882688 2048) bank302 = bank303 := by decide +kernel

end NDCSGeneral.Q3.Further
