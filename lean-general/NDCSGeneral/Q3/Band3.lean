import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band144 : series 144 8 = true := by decide +kernel
theorem band152 : series 152 8 = true := by decide +kernel
theorem band160 : series 160 8 = true := by decide +kernel
theorem band168 : series 168 8 = true := by decide +kernel
theorem band176 : series 176 8 = true := by decide +kernel
theorem band184 : series 184 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
