import NDCSGeneral.Q3.FurtherData7

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_56 : walk (span20 376832 2048) from7 = bank56 := by decide +kernel
theorem step20_57 : walk (span20 378880 2048) bank56 = bank57 := by decide +kernel
theorem step20_58 : walk (span20 380928 2048) bank57 = bank58 := by decide +kernel
theorem step20_59 : walk (span20 382976 2048) bank58 = bank59 := by decide +kernel
theorem step20_60 : walk (span20 385024 2048) bank59 = bank60 := by decide +kernel
theorem step20_61 : walk (span20 387072 2048) bank60 = bank61 := by decide +kernel
theorem step20_62 : walk (span20 389120 2048) bank61 = bank62 := by decide +kernel
theorem step20_63 : walk (span20 391168 2048) bank62 = bank63 := by decide +kernel

end NDCSGeneral.Q3.Further
