import NDCSGeneral.Q3.FurtherData41

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_328 : walk (span20 933888 2048) from41 = bank328 := by decide +kernel
theorem step20_329 : walk (span20 935936 2048) bank328 = bank329 := by decide +kernel
theorem step20_330 : walk (span20 937984 2048) bank329 = bank330 := by decide +kernel
theorem step20_331 : walk (span20 940032 2048) bank330 = bank331 := by decide +kernel
theorem step20_332 : walk (span20 942080 2048) bank331 = bank332 := by decide +kernel
theorem step20_333 : walk (span20 944128 2048) bank332 = bank333 := by decide +kernel
theorem step20_334 : walk (span20 946176 2048) bank333 = bank334 := by decide +kernel
theorem step20_335 : walk (span20 948224 2048) bank334 = bank335 := by decide +kernel

end NDCSGeneral.Q3.Further
