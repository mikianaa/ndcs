import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock8 : walk (segment 16384 2048) reg8 = reg9 := by decide +kernel
theorem extraBlock9 : walk (segment 18432 2048) reg9 = reg10 := by decide +kernel
theorem extraBlock10 : walk (segment 20480 2048) reg10 = reg11 := by decide +kernel
theorem extraBlock11 : walk (segment 22528 2048) reg11 = reg12 := by decide +kernel
theorem extraBlock12 : walk (segment 24576 2048) reg12 = reg13 := by decide +kernel
theorem extraBlock13 : walk (segment 26624 2048) reg13 = reg14 := by decide +kernel
theorem extraBlock14 : walk (segment 28672 2048) reg14 = reg15 := by decide +kernel
theorem extraBlock15 : walk (segment 30720 2048) reg15 = reg16 := by decide +kernel

end NDCSGeneral.Q3.Grid
