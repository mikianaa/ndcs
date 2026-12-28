import NDCSGeneral.Q3.FurtherData4

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_32 : walk (span20 327680 2048) from4 = bank32 := by decide +kernel
theorem step20_33 : walk (span20 329728 2048) bank32 = bank33 := by decide +kernel
theorem step20_34 : walk (span20 331776 2048) bank33 = bank34 := by decide +kernel
theorem step20_35 : walk (span20 333824 2048) bank34 = bank35 := by decide +kernel
theorem step20_36 : walk (span20 335872 2048) bank35 = bank36 := by decide +kernel
theorem step20_37 : walk (span20 337920 2048) bank36 = bank37 := by decide +kernel
theorem step20_38 : walk (span20 339968 2048) bank37 = bank38 := by decide +kernel
theorem step20_39 : walk (span20 342016 2048) bank38 = bank39 := by decide +kernel

end NDCSGeneral.Q3.Further
