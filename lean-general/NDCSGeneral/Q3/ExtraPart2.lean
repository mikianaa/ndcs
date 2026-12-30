import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock16 : walk (segment 32768 2048) reg16 = reg17 := by decide +kernel
theorem extraBlock17 : walk (segment 34816 2048) reg17 = reg18 := by decide +kernel
theorem extraBlock18 : walk (segment 36864 2048) reg18 = reg19 := by decide +kernel
theorem extraBlock19 : walk (segment 38912 2048) reg19 = reg20 := by decide +kernel
theorem extraBlock20 : walk (segment 40960 2048) reg20 = reg21 := by decide +kernel
theorem extraBlock21 : walk (segment 43008 2048) reg21 = reg22 := by decide +kernel
theorem extraBlock22 : walk (segment 45056 2048) reg22 = reg23 := by decide +kernel
theorem extraBlock23 : walk (segment 47104 2048) reg23 = reg24 := by decide +kernel

end NDCSGeneral.Q3.Grid
