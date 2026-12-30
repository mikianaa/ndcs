import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band288 : series 288 8 = true := by decide +kernel
theorem band296 : series 296 8 = true := by decide +kernel
theorem band304 : series 304 8 = true := by decide +kernel
theorem band312 : series 312 8 = true := by decide +kernel
theorem band320 : series 320 8 = true := by decide +kernel
theorem band328 : series 328 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
