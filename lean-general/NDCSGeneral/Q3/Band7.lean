import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band336 : series 336 8 = true := by decide +kernel
theorem band344 : series 344 8 = true := by decide +kernel
theorem band352 : series 352 8 = true := by decide +kernel
theorem band360 : series 360 8 = true := by decide +kernel
theorem band368 : series 368 8 = true := by decide +kernel
theorem band376 : series 376 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
