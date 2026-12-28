import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band192 : series 192 8 = true := by decide +kernel
theorem band200 : series 200 8 = true := by decide +kernel
theorem band208 : series 208 8 = true := by decide +kernel
theorem band216 : series 216 8 = true := by decide +kernel
theorem band224 : series 224 8 = true := by decide +kernel
theorem band232 : series 232 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
