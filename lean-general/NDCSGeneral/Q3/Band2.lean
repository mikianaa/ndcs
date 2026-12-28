import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band96 : series 96 8 = true := by decide +kernel
theorem band104 : series 104 8 = true := by decide +kernel
theorem band112 : series 112 8 = true := by decide +kernel
theorem band120 : series 120 8 = true := by decide +kernel
theorem band128 : series 128 8 = true := by decide +kernel
theorem band136 : series 136 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
