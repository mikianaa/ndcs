import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock40 : walk (segment 81920 2048) reg40 = reg41 := by decide +kernel
theorem extraBlock41 : walk (segment 83968 2048) reg41 = reg42 := by decide +kernel
theorem extraBlock42 : walk (segment 86016 2048) reg42 = reg43 := by decide +kernel
theorem extraBlock43 : walk (segment 88064 2048) reg43 = reg44 := by decide +kernel
theorem extraBlock44 : walk (segment 90112 2048) reg44 = reg45 := by decide +kernel
theorem extraBlock45 : walk (segment 92160 2048) reg45 = reg46 := by decide +kernel
theorem extraBlock46 : walk (segment 94208 2048) reg46 = reg47 := by decide +kernel
theorem extraBlock47 : walk (segment 96256 2048) reg47 = reg48 := by decide +kernel

end NDCSGeneral.Q3.Grid
