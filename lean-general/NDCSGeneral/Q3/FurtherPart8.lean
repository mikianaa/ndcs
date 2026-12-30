import NDCSGeneral.Q3.FurtherData8

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_64 : walk (span20 393216 2048) from8 = bank64 := by decide +kernel
theorem step20_65 : walk (span20 395264 2048) bank64 = bank65 := by decide +kernel
theorem step20_66 : walk (span20 397312 2048) bank65 = bank66 := by decide +kernel
theorem step20_67 : walk (span20 399360 2048) bank66 = bank67 := by decide +kernel
theorem step20_68 : walk (span20 401408 2048) bank67 = bank68 := by decide +kernel
theorem step20_69 : walk (span20 403456 2048) bank68 = bank69 := by decide +kernel
theorem step20_70 : walk (span20 405504 2048) bank69 = bank70 := by decide +kernel
theorem step20_71 : walk (span20 407552 2048) bank70 = bank71 := by decide +kernel

end NDCSGeneral.Q3.Further
