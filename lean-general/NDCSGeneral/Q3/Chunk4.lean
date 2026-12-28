import NDCSGeneral.Q3.Checkpoints

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem chunk32 : verified 32 s32 s33 z32 z33 := by decide +kernel
theorem chunk33 : verified 33 s33 s34 z33 z34 := by decide +kernel
theorem chunk34 : verified 34 s34 s35 z34 z35 := by decide +kernel
theorem chunk35 : verified 35 s35 s36 z35 z36 := by decide +kernel
theorem chunk36 : verified 36 s36 s37 z36 z37 := by decide +kernel
theorem chunk37 : verified 37 s37 s38 z37 z38 := by decide +kernel
theorem chunk38 : verified 38 s38 s39 z38 z39 := by decide +kernel
theorem chunk39 : verified 39 s39 s40 z39 z40 := by decide +kernel

end NDCSGeneral.Q3.DP
