import NDCSGeneral.Q3.FurtherData12

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_96 : walk (span20 458752 2048) from12 = bank96 := by decide +kernel
theorem step20_97 : walk (span20 460800 2048) bank96 = bank97 := by decide +kernel
theorem step20_98 : walk (span20 462848 2048) bank97 = bank98 := by decide +kernel
theorem step20_99 : walk (span20 464896 2048) bank98 = bank99 := by decide +kernel
theorem step20_100 : walk (span20 466944 2048) bank99 = bank100 := by decide +kernel
theorem step20_101 : walk (span20 468992 2048) bank100 = bank101 := by decide +kernel
theorem step20_102 : walk (span20 471040 2048) bank101 = bank102 := by decide +kernel
theorem step20_103 : walk (span20 473088 2048) bank102 = bank103 := by decide +kernel

end NDCSGeneral.Q3.Further
