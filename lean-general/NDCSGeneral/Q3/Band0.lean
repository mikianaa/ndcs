import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band0 : series 0 8 = true := by decide +kernel
theorem band8 : series 8 8 = true := by decide +kernel
theorem band16 : series 16 8 = true := by decide +kernel
theorem band24 : series 24 8 = true := by decide +kernel
theorem band32 : series 32 8 = true := by decide +kernel
theorem band40 : series 40 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
