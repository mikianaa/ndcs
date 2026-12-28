import NDCSGeneral.Q3.FurtherData13

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_104 : walk (span20 475136 2048) from13 = bank104 := by decide +kernel
theorem step20_105 : walk (span20 477184 2048) bank104 = bank105 := by decide +kernel
theorem step20_106 : walk (span20 479232 2048) bank105 = bank106 := by decide +kernel
theorem step20_107 : walk (span20 481280 2048) bank106 = bank107 := by decide +kernel
theorem step20_108 : walk (span20 483328 2048) bank107 = bank108 := by decide +kernel
theorem step20_109 : walk (span20 485376 2048) bank108 = bank109 := by decide +kernel
theorem step20_110 : walk (span20 487424 2048) bank109 = bank110 := by decide +kernel
theorem step20_111 : walk (span20 489472 2048) bank110 = bank111 := by decide +kernel

end NDCSGeneral.Q3.Further
