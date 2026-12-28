import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band48 : series 48 8 = true := by decide +kernel
theorem band56 : series 56 8 = true := by decide +kernel
theorem band64 : series 64 8 = true := by decide +kernel
theorem band72 : series 72 8 = true := by decide +kernel
theorem band80 : series 80 8 = true := by decide +kernel
theorem band88 : series 88 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
