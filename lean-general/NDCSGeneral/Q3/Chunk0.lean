import NDCSGeneral.Q3.Checkpoints

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem chunk0 : verified 0 s0 s1 z0 z1 := by decide +kernel
theorem chunk1 : verified 1 s1 s2 z1 z2 := by decide +kernel
theorem chunk2 : verified 2 s2 s3 z2 z3 := by decide +kernel
theorem chunk3 : verified 3 s3 s4 z3 z4 := by decide +kernel
theorem chunk4 : verified 4 s4 s5 z4 z5 := by decide +kernel
theorem chunk5 : verified 5 s5 s6 z5 z6 := by decide +kernel
theorem chunk6 : verified 6 s6 s7 z6 z7 := by decide +kernel
theorem chunk7 : verified 7 s7 s8 z7 z8 := by decide +kernel

end NDCSGeneral.Q3.DP
