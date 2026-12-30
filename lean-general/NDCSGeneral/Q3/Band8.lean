import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band384 : series 384 8 = true := by decide +kernel
theorem band392 : series 392 8 = true := by decide +kernel
theorem band400 : series 400 8 = true := by decide +kernel
theorem band408 : series 408 8 = true := by decide +kernel
theorem band416 : series 416 8 = true := by decide +kernel
theorem band424 : series 424 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
