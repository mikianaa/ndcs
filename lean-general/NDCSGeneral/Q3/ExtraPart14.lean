import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock112 : walk (segment 229376 2048) reg112 = reg113 := by decide +kernel
theorem extraBlock113 : walk (segment 231424 2048) reg113 = reg114 := by decide +kernel
theorem extraBlock114 : walk (segment 233472 2048) reg114 = reg115 := by decide +kernel
theorem extraBlock115 : walk (segment 235520 2048) reg115 = reg116 := by decide +kernel
theorem extraBlock116 : walk (segment 237568 2048) reg116 = reg117 := by decide +kernel
theorem extraBlock117 : walk (segment 239616 2048) reg117 = reg118 := by decide +kernel
theorem extraBlock118 : walk (segment 241664 2048) reg118 = reg119 := by decide +kernel
theorem extraBlock119 : walk (segment 243712 2048) reg119 = reg120 := by decide +kernel

end NDCSGeneral.Q3.Grid
