import NDCSGeneral.Q3.Checkpoints

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem chunk8 : verified 8 s8 s9 z8 z9 := by decide +kernel
theorem chunk9 : verified 9 s9 s10 z9 z10 := by decide +kernel
theorem chunk10 : verified 10 s10 s11 z10 z11 := by decide +kernel
theorem chunk11 : verified 11 s11 s12 z11 z12 := by decide +kernel
theorem chunk12 : verified 12 s12 s13 z12 z13 := by decide +kernel
theorem chunk13 : verified 13 s13 s14 z13 z14 := by decide +kernel
theorem chunk14 : verified 14 s14 s15 z14 z15 := by decide +kernel
theorem chunk15 : verified 15 s15 s16 z15 z16 := by decide +kernel

end NDCSGeneral.Q3.DP
