import NDCSGeneral.Q3.FurtherData6

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_48 : walk (span20 360448 2048) from6 = bank48 := by decide +kernel
theorem step20_49 : walk (span20 362496 2048) bank48 = bank49 := by decide +kernel
theorem step20_50 : walk (span20 364544 2048) bank49 = bank50 := by decide +kernel
theorem step20_51 : walk (span20 366592 2048) bank50 = bank51 := by decide +kernel
theorem step20_52 : walk (span20 368640 2048) bank51 = bank52 := by decide +kernel
theorem step20_53 : walk (span20 370688 2048) bank52 = bank53 := by decide +kernel
theorem step20_54 : walk (span20 372736 2048) bank53 = bank54 := by decide +kernel
theorem step20_55 : walk (span20 374784 2048) bank54 = bank55 := by decide +kernel

end NDCSGeneral.Q3.Further
