import NDCSGeneral.Q3.FurtherData42

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_336 : walk (span20 950272 2048) from42 = bank336 := by decide +kernel
theorem step20_337 : walk (span20 952320 2048) bank336 = bank337 := by decide +kernel
theorem step20_338 : walk (span20 954368 2048) bank337 = bank338 := by decide +kernel
theorem step20_339 : walk (span20 956416 2048) bank338 = bank339 := by decide +kernel
theorem step20_340 : walk (span20 958464 2048) bank339 = bank340 := by decide +kernel
theorem step20_341 : walk (span20 960512 2048) bank340 = bank341 := by decide +kernel
theorem step20_342 : walk (span20 962560 2048) bank341 = bank342 := by decide +kernel
theorem step20_343 : walk (span20 964608 2048) bank342 = bank343 := by decide +kernel

end NDCSGeneral.Q3.Further
