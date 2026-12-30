import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock0 : walk (segment 7 2041) reg0 = reg1 := by decide +kernel
theorem extraBlock1 : walk (segment 2048 2048) reg1 = reg2 := by decide +kernel
theorem extraBlock2 : walk (segment 4096 2048) reg2 = reg3 := by decide +kernel
theorem extraBlock3 : walk (segment 6144 2048) reg3 = reg4 := by decide +kernel
theorem extraBlock4 : walk (segment 8192 2048) reg4 = reg5 := by decide +kernel
theorem extraBlock5 : walk (segment 10240 2048) reg5 = reg6 := by decide +kernel
theorem extraBlock6 : walk (segment 12288 2048) reg6 = reg7 := by decide +kernel
theorem extraBlock7 : walk (segment 14336 2048) reg7 = reg8 := by decide +kernel

end NDCSGeneral.Q3.Grid
