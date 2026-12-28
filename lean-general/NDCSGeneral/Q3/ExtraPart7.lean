import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock56 : walk (segment 114688 2048) reg56 = reg57 := by decide +kernel
theorem extraBlock57 : walk (segment 116736 2048) reg57 = reg58 := by decide +kernel
theorem extraBlock58 : walk (segment 118784 2048) reg58 = reg59 := by decide +kernel
theorem extraBlock59 : walk (segment 120832 2048) reg59 = reg60 := by decide +kernel
theorem extraBlock60 : walk (segment 122880 2048) reg60 = reg61 := by decide +kernel
theorem extraBlock61 : walk (segment 124928 2048) reg61 = reg62 := by decide +kernel
theorem extraBlock62 : walk (segment 126976 2048) reg62 = reg63 := by decide +kernel
theorem extraBlock63 : walk (segment 129024 2048) reg63 = reg64 := by decide +kernel

end NDCSGeneral.Q3.Grid
