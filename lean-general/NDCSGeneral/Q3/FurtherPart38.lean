import NDCSGeneral.Q3.FurtherData38

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_304 : walk (span20 884736 2048) from38 = bank304 := by decide +kernel
theorem step20_305 : walk (span20 886784 2048) bank304 = bank305 := by decide +kernel
theorem step20_306 : walk (span20 888832 2048) bank305 = bank306 := by decide +kernel
theorem step20_307 : walk (span20 890880 2048) bank306 = bank307 := by decide +kernel
theorem step20_308 : walk (span20 892928 2048) bank307 = bank308 := by decide +kernel
theorem step20_309 : walk (span20 894976 2048) bank308 = bank309 := by decide +kernel
theorem step20_310 : walk (span20 897024 2048) bank309 = bank310 := by decide +kernel
theorem step20_311 : walk (span20 899072 2048) bank310 = bank311 := by decide +kernel

end NDCSGeneral.Q3.Further
