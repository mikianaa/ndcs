import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem band432 : series 432 8 = true := by decide +kernel
theorem band440 : series 440 8 = true := by decide +kernel
theorem band448 : series 448 8 = true := by decide +kernel
theorem band456 : series 456 8 = true := by decide +kernel
theorem band464 : series 464 8 = true := by decide +kernel
theorem band472 : series 472 8 = true := by decide +kernel

end NDCSGeneral.Q3.DP
