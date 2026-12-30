import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band240 : series 240 8 = true := by decide +kernel
theorem band248 : series 248 8 = true := by decide +kernel
theorem band256 : series 256 8 = true := by decide +kernel
theorem band264 : series 264 8 = true := by decide +kernel
theorem band272 : series 272 8 = true := by decide +kernel
theorem band280 : series 280 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
