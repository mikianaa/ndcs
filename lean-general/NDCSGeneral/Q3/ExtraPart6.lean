import NDCSGeneral.Q3.ExtraData

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem extraBlock48 : walk (segment 98304 2048) reg48 = reg49 := by decide +kernel
theorem extraBlock49 : walk (segment 100352 2048) reg49 = reg50 := by decide +kernel
theorem extraBlock50 : walk (segment 102400 2048) reg50 = reg51 := by decide +kernel
theorem extraBlock51 : walk (segment 104448 2048) reg51 = reg52 := by decide +kernel
theorem extraBlock52 : walk (segment 106496 2048) reg52 = reg53 := by decide +kernel
theorem extraBlock53 : walk (segment 108544 2048) reg53 = reg54 := by decide +kernel
theorem extraBlock54 : walk (segment 110592 2048) reg54 = reg55 := by decide +kernel
theorem extraBlock55 : walk (segment 112640 2048) reg55 = reg56 := by decide +kernel

end NDCSGeneral.Q3.Grid
