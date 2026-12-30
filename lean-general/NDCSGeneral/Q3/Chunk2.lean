import NDCSGeneral.Q3.Checkpoints

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem chunk16 : verified 16 s16 s17 z16 z17 := by decide +kernel
theorem chunk17 : verified 17 s17 s18 z17 z18 := by decide +kernel
theorem chunk18 : verified 18 s18 s19 z18 z19 := by decide +kernel
theorem chunk19 : verified 19 s19 s20 z19 z20 := by decide +kernel
theorem chunk20 : verified 20 s20 s21 z20 z21 := by decide +kernel
theorem chunk21 : verified 21 s21 s22 z21 z22 := by decide +kernel
theorem chunk22 : verified 22 s22 s23 z22 z23 := by decide +kernel
theorem chunk23 : verified 23 s23 s24 z23 z24 := by decide +kernel

end NDCSGeneral.Q3.DP
