import NDCSGeneral.Q3.FurtherData39

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_312 : walk (span20 901120 2048) from39 = bank312 := by decide +kernel
theorem step20_313 : walk (span20 903168 2048) bank312 = bank313 := by decide +kernel
theorem step20_314 : walk (span20 905216 2048) bank313 = bank314 := by decide +kernel
theorem step20_315 : walk (span20 907264 2048) bank314 = bank315 := by decide +kernel
theorem step20_316 : walk (span20 909312 2048) bank315 = bank316 := by decide +kernel
theorem step20_317 : walk (span20 911360 2048) bank316 = bank317 := by decide +kernel
theorem step20_318 : walk (span20 913408 2048) bank317 = bank318 := by decide +kernel
theorem step20_319 : walk (span20 915456 2048) bank318 = bank319 := by decide +kernel

end NDCSGeneral.Q3.Further
