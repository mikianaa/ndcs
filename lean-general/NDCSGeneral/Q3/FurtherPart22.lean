import NDCSGeneral.Q3.FurtherData22

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_176 : walk (span20 622592 2048) from22 = bank176 := by decide +kernel
theorem step20_177 : walk (span20 624640 2048) bank176 = bank177 := by decide +kernel
theorem step20_178 : walk (span20 626688 2048) bank177 = bank178 := by decide +kernel
theorem step20_179 : walk (span20 628736 2048) bank178 = bank179 := by decide +kernel
theorem step20_180 : walk (span20 630784 2048) bank179 = bank180 := by decide +kernel
theorem step20_181 : walk (span20 632832 2048) bank180 = bank181 := by decide +kernel
theorem step20_182 : walk (span20 634880 2048) bank181 = bank182 := by decide +kernel
theorem step20_183 : walk (span20 636928 2048) bank182 = bank183 := by decide +kernel

end NDCSGeneral.Q3.Further
