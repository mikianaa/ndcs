import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock32 : walk (segment 65536 2048) reg32 = reg33 := by decide +kernel
theorem extraBlock33 : walk (segment 67584 2048) reg33 = reg34 := by decide +kernel
theorem extraBlock34 : walk (segment 69632 2048) reg34 = reg35 := by decide +kernel
theorem extraBlock35 : walk (segment 71680 2048) reg35 = reg36 := by decide +kernel
theorem extraBlock36 : walk (segment 73728 2048) reg36 = reg37 := by decide +kernel
theorem extraBlock37 : walk (segment 75776 2048) reg37 = reg38 := by decide +kernel
theorem extraBlock38 : walk (segment 77824 2048) reg38 = reg39 := by decide +kernel
theorem extraBlock39 : walk (segment 79872 2048) reg39 = reg40 := by decide +kernel

end NDCSGeneral.Q3.Grid
