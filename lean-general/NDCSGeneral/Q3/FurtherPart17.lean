import NDCSGeneral.Q3.FurtherData17

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_136 : walk (span20 540672 2048) from17 = bank136 := by decide +kernel
theorem step20_137 : walk (span20 542720 2048) bank136 = bank137 := by decide +kernel
theorem step20_138 : walk (span20 544768 2048) bank137 = bank138 := by decide +kernel
theorem step20_139 : walk (span20 546816 2048) bank138 = bank139 := by decide +kernel
theorem step20_140 : walk (span20 548864 2048) bank139 = bank140 := by decide +kernel
theorem step20_141 : walk (span20 550912 2048) bank140 = bank141 := by decide +kernel
theorem step20_142 : walk (span20 552960 2048) bank141 = bank142 := by decide +kernel
theorem step20_143 : walk (span20 555008 2048) bank142 = bank143 := by decide +kernel

end NDCSGeneral.Q3.Further
