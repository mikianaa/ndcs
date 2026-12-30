import NDCSGeneral.Q3.FurtherData16

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_128 : walk (span20 524288 2048) from16 = bank128 := by decide +kernel
theorem step20_129 : walk (span20 526336 2048) bank128 = bank129 := by decide +kernel
theorem step20_130 : walk (span20 528384 2048) bank129 = bank130 := by decide +kernel
theorem step20_131 : walk (span20 530432 2048) bank130 = bank131 := by decide +kernel
theorem step20_132 : walk (span20 532480 2048) bank131 = bank132 := by decide +kernel
theorem step20_133 : walk (span20 534528 2048) bank132 = bank133 := by decide +kernel
theorem step20_134 : walk (span20 536576 2048) bank133 = bank134 := by decide +kernel
theorem step20_135 : walk (span20 538624 2048) bank134 = bank135 := by decide +kernel

end NDCSGeneral.Q3.Further
