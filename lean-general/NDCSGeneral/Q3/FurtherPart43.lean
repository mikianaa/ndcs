import NDCSGeneral.Q3.FurtherData43

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_344 : walk (span20 966656 2048) from43 = bank344 := by decide +kernel
theorem step20_345 : walk (span20 968704 2048) bank344 = bank345 := by decide +kernel
theorem step20_346 : walk (span20 970752 2048) bank345 = bank346 := by decide +kernel
theorem step20_347 : walk (span20 972800 2048) bank346 = bank347 := by decide +kernel
theorem step20_348 : walk (span20 974848 2048) bank347 = bank348 := by decide +kernel
theorem step20_349 : walk (span20 976896 2048) bank348 = bank349 := by decide +kernel
theorem step20_350 : walk (span20 978944 2048) bank349 = bank350 := by decide +kernel
theorem step20_351 : walk (span20 980992 2048) bank350 = bank351 := by decide +kernel

end NDCSGeneral.Q3.Further
