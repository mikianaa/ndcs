import NDCSGeneral.Q3.FurtherData46

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_368 : walk (span20 1015808 2048) from46 = bank368 := by decide +kernel
theorem step20_369 : walk (span20 1017856 2048) bank368 = bank369 := by decide +kernel
theorem step20_370 : walk (span20 1019904 2048) bank369 = bank370 := by decide +kernel
theorem step20_371 : walk (span20 1021952 2048) bank370 = bank371 := by decide +kernel
theorem step20_372 : walk (span20 1024000 2048) bank371 = bank372 := by decide +kernel
theorem step20_373 : walk (span20 1026048 2048) bank372 = bank373 := by decide +kernel
theorem step20_374 : walk (span20 1028096 2048) bank373 = bank374 := by decide +kernel
theorem step20_375 : walk (span20 1030144 2048) bank374 = bank375 := by decide +kernel

end NDCSGeneral.Q3.Further
