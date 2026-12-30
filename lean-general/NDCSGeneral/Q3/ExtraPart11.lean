import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock88 : walk (segment 180224 2048) reg88 = reg89 := by decide +kernel
theorem extraBlock89 : walk (segment 182272 2048) reg89 = reg90 := by decide +kernel
theorem extraBlock90 : walk (segment 184320 2048) reg90 = reg91 := by decide +kernel
theorem extraBlock91 : walk (segment 186368 2048) reg91 = reg92 := by decide +kernel
theorem extraBlock92 : walk (segment 188416 2048) reg92 = reg93 := by decide +kernel
theorem extraBlock93 : walk (segment 190464 2048) reg93 = reg94 := by decide +kernel
theorem extraBlock94 : walk (segment 192512 2048) reg94 = reg95 := by decide +kernel
theorem extraBlock95 : walk (segment 194560 2048) reg95 = reg96 := by decide +kernel

end NDCSGeneral.Q3.Grid
