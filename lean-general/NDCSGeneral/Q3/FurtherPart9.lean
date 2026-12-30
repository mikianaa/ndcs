import NDCSGeneral.Q3.FurtherData9

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_72 : walk (span20 409600 2048) from9 = bank72 := by decide +kernel
theorem step20_73 : walk (span20 411648 2048) bank72 = bank73 := by decide +kernel
theorem step20_74 : walk (span20 413696 2048) bank73 = bank74 := by decide +kernel
theorem step20_75 : walk (span20 415744 2048) bank74 = bank75 := by decide +kernel
theorem step20_76 : walk (span20 417792 2048) bank75 = bank76 := by decide +kernel
theorem step20_77 : walk (span20 419840 2048) bank76 = bank77 := by decide +kernel
theorem step20_78 : walk (span20 421888 2048) bank77 = bank78 := by decide +kernel
theorem step20_79 : walk (span20 423936 2048) bank78 = bank79 := by decide +kernel

end NDCSGeneral.Q3.Further
