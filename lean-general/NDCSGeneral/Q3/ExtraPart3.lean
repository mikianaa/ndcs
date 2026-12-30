import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock24 : walk (segment 49152 2048) reg24 = reg25 := by decide +kernel
theorem extraBlock25 : walk (segment 51200 2048) reg25 = reg26 := by decide +kernel
theorem extraBlock26 : walk (segment 53248 2048) reg26 = reg27 := by decide +kernel
theorem extraBlock27 : walk (segment 55296 2048) reg27 = reg28 := by decide +kernel
theorem extraBlock28 : walk (segment 57344 2048) reg28 = reg29 := by decide +kernel
theorem extraBlock29 : walk (segment 59392 2048) reg29 = reg30 := by decide +kernel
theorem extraBlock30 : walk (segment 61440 2048) reg30 = reg31 := by decide +kernel
theorem extraBlock31 : walk (segment 63488 2048) reg31 = reg32 := by decide +kernel

end NDCSGeneral.Q3.Grid
